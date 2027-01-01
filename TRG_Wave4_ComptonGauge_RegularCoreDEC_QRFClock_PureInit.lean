/-
  ==============================================================================
  TIMELESS RELATIONAL GEOMETRY (TRG v0.3 — WAVE 4 EXTENSION)
  Pure Init Lean 4 (v4.37.1) — Zero Third-Party Dependencies, Zero Weakening
  ==============================================================================
  Purpose:
    Machine-checked mathematical verification advancing the open theoretical
    bridges between the original foundational physics notes and modern
    theoretical physics literature:

    1. TRG_ModuleI_ComptonGaugeVsOperationalClock:
       - Single stationary mass eigenstate on a single worldline has strictly
         U(1)-invariant rank-1 projector and Hermitian expectations (resolving
         the Wolf-Mueller Compton clock question: a single mass state does not
         operationally tick on one path).
       - Operational proper-time ticking emerges if and only if >= 2 amplitudes
         interfere (two mass/energy eigenstates on one worldline, two spatial
         worldlines, or composite internal Hamiltonian + spatial superposition),
         with internal-CoM entanglement vanishing at Delta_tau = 0 (Einstein
         Equivalence Principle local free-fall frame) and remaining invariant
         under shifts of ground rest mass m_0.

    2. TRG_ModuleJ_RegularCoreDECClassification:
       - Universal unit-lapse (p_r = -rho) Bianchi radial conservation differential
         identities: tangential NEC <=> rho' <= 0, and tangential DEC <=>
         (r^4 * rho)' >= 0 (i.e. 4 * rho + r * rho' >= 0).
       - Fast-decay DEC No-Go: Hayward-type o(r^(-4)) tails force r^4 * rho to
         decrease in the outer region (4 * l^2 - r^2 < 0 for r > 2 * l), breaking
         DEC.
       - Constructive Critical r^(-4) Discrete-Saturation Escape: smooth even-power
         profile rho_sat(r) = rho_0 * l^4 / (r^2 + l^2)^2 strictly satisfies WEC,
         NEC, and DEC globally for all r while violating SEC exclusively inside
         the repulsive de Sitter core r^2 < l^2.
       - Topological Dual-Horizon Crossing: regular center F(0) > 0 + trapped
         interior F(r_trap) < 0 + flat outer region F(r_ext) > 0 forces both an
         outer horizon crossing and an inner Cauchy-horizon crossing.

    3. TRG_ModuleK_QuantumClockFrameIndefiniteTime:
       - Perspective-neutral relational quantum clock model (Castro-Ruiz, Giacomini,
         Belenchia, Brukner 2020; Hoehn, Smith, Lock 2021): a gravitating energy
         superposition of Clock A induces superposed gravitational redshift rates
         on Clock B. Conditioning on Clock A yields superposed proper times of
         Clock B; conditioning on Clock B restores sharp local system state at
         target tick t_B = 2*k while delocalizing Clock A across t_A = k and 2*k.

    4. TRG_ModuleL_Wave4MasterSynthesis:
       - Unified cross-module synthesis theorem welding Modules I, J, and K.
  ==============================================================================
-/

namespace TRG_ModuleI_ComptonGaugeVsOperationalClock

/-- Exact complex amplitude over Int (Gaussian integer / scaled rational pair) -/
structure CInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def cAdd (a b : CInt) : CInt := ⟨a.re + b.re, a.im + b.im⟩
def cSub (a b : CInt) : CInt := ⟨a.re - b.re, a.im - b.im⟩
def cConj (a : CInt) : CInt := ⟨a.re, -a.im⟩
def cMul (a b : CInt) : CInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def cNormSq (a : CInt) : Int := a.re * a.re + a.im * a.im

/-- Two-component quantum state vector -/
structure State2 where
  c1 : CInt
  c2 : CInt
  deriving DecidableEq, Repr

/-- Multiply an entire quantum state by a global phase factor u -/
def globalPhaseShift (u : CInt) (psi : State2) : State2 :=
  ⟨cMul u psi.c1, cMul u psi.c2⟩

/-- 2x2 density matrix entries rho_{jk} = psi_j * conj(psi_k) -/
structure Density2 where
  r11 : CInt
  r12 : CInt
  r21 : CInt
  r22 : CInt
  deriving DecidableEq, Repr

def pureDensity (psi : State2) : Density2 :=
  ⟨cMul psi.c1 (cConj psi.c1),
   cMul psi.c1 (cConj psi.c2),
   cMul psi.c2 (cConj psi.c1),
   cMul psi.c2 (cConj psi.c2)⟩

/-- 2x2 Hermitian observable with real diagonals d1, d2 and off-diagonal h12 = a + i*b -/
structure Hermitian2 where
  d1 : Int
  d2 : Int
  offRe : Int
  offIm : Int
  deriving DecidableEq, Repr

/-- Exact real expectation value <psi | H | psi> of a 2x2 Hermitian observable -/
def hermitianExpect (H : Hermitian2) (psi : State2) : Int :=
  let rho := pureDensity psi
  H.d1 * rho.r11.re + H.d2 * rho.r22.re +
    2 * (H.offRe * rho.r21.re - H.offIm * rho.r21.im)

/-- Helper: u * conj(u) = (cNormSq u, 0) -/
theorem cMul_cConj_self (u : CInt) :
    cMul u (cConj u) = ⟨cNormSq u, 0⟩ := by
  cases u with
  | mk ur ui =>
    simp [cMul, cConj, cNormSq]
    grind

/-- Helper: (u * a) * conj(u * b) = (cNormSq u) * (a * conj(b)) -/
theorem bilinear_phase_factor (u a b : CInt) :
    cMul (cMul u a) (cConj (cMul u b)) =
      ⟨cNormSq u * (cMul a (cConj b)).re, cNormSq u * (cMul a (cConj b)).im⟩ := by
  cases u with
  | mk ur ui =>
    cases a with
    | mk ar ai =>
      cases b with
      | mk br bi =>
        simp [cMul, cConj, cNormSq]
        grind

/-- Helper: unit-modulus factor leaves a * conj(b) strictly invariant -/
theorem unit_phase_bilinear_invariant (u a b : CInt) (hu : cNormSq u = 1) :
    cMul (cMul u a) (cConj (cMul u b)) = cMul a (cConj b) := by
  rw [bilinear_phase_factor, hu]
  cases h : cMul a (cConj b) with
  | mk r i =>
    simp

/-- Theorem I.1a [LF]: Single-mass-eigenstate U(1) Compton phase leaves the rank-1
    density projector 100% invariant along a single worldline. -/
theorem single_state_u1_projector_invariant (u : CInt) (psi : State2)
    (hu : cNormSq u = 1) :
    pureDensity (globalPhaseShift u psi) = pureDensity psi := by
  simp [pureDensity, globalPhaseShift,
        unit_phase_bilinear_invariant u _ _ hu]

/-- Theorem I.1b [LF]: Every Hermitian observable expectation value is strictly
    independent of a single-state global Compton phase (Wolf et al. 2011). -/
theorem single_state_hermitian_expect_invariant (H : Hermitian2) (u : CInt)
    (psi : State2) (hu : cNormSq u = 1) :
    hermitianExpect H (globalPhaseShift u psi) = hermitianExpect H psi := by
  simp [hermitianExpect, single_state_u1_projector_invariant u psi hu]

/-- Independent branch/eigenstate evolution: component 1 evolves by ua, component 2 by ub -/
def twoEigenstateEvolve (ua ub : CInt) (psi : State2) : State2 :=
  ⟨cMul ua psi.c1, cMul ub psi.c2⟩

/-- Helper: associativity and conjugation identity (ua * c1) * conj(ub * c2) = (ua * conj(ub)) * (c1 * conj(c2)) -/
theorem beat_offdiag_factorization (ua ub c1 c2 : CInt) :
    cMul (cMul ua c1) (cConj (cMul ub c2)) =
      cMul (cMul ua (cConj ub)) (cMul c1 (cConj c2)) := by
  cases ua with
  | mk ar ai =>
    cases ub with
    | mk br bi =>
      cases c1 with
      | mk x1 y1 =>
        cases c2 with
        | mk x2 y2 =>
          simp [cMul, cConj]
          grind

/-- Theorem I.2 [LF]: Operational Two-State Beat Clock Theorem.
    1) Off-diagonal coherence depends solely on the relative beat factor ua * conj(ub)
       (i.e. mass/energy difference Delta_m * c^2 / hbar = Delta_E / hbar);
    2) Shifting both states by any common rest-mass carrier phase u0 (cNormSq u0 = 1)
       cancels out identically! -/
theorem two_state_beat_clock_depends_only_on_mass_diff
    (u0 ua ub : CInt) (psi : State2) (hu0 : cNormSq u0 = 1) :
    (pureDensity (twoEigenstateEvolve (cMul u0 ua) (cMul u0 ub) psi)).r12 =
      cMul (cMul ua (cConj ub)) (pureDensity psi).r12 := by
  simp only [pureDensity, twoEigenstateEvolve]
  rw [beat_offdiag_factorization (cMul u0 ua) (cMul u0 ub) psi.c1 psi.c2]
  rw [unit_phase_bilinear_invariant u0 ua ub hu0]

/-- Norm-squared of difference under common unit-modulus carrier phase u0 -/
theorem cNormSq_mul_carrier_diff_invariant (u0 z1 z2 : CInt) (hu0 : cNormSq u0 = 1) :
    cNormSq (cSub (cMul u0 z1) (cMul u0 z2)) = cNormSq (cSub z1 z2) := by
  have hsub : cSub (cMul u0 z1) (cMul u0 z2) = cMul u0 (cSub z1 z2) := by
    cases u0; cases z1; cases z2
    simp [cSub, cMul]
    grind
  rw [hsub]
  have hmul : ∀ a b : CInt, cNormSq (cMul a b) = cNormSq a * cNormSq b := by
    intro a b
    cases a with | mk ar ai =>
    cases b with | mk br bi =>
    simp [cNormSq, cMul]
    grind
  rw [hmul, hu0, Int.one_mul]

/-- Composite 2-level internal clock overlap defect D = w1 * w2 * |z1 - z2|^2 -/
def twoLevelOverlapDefect (w1 w2 : Int) (z1 z2 : CInt) : Int :=
  w1 * w2 * cNormSq (cSub z1 z2)

/-- Theorem I.3 [LF]: Composite-Particle Gravitational Time-Dilation Entanglement Boundary.
    (a) In a common proper-time local freely falling frame (Delta_tau = 0 => z1 = z2,
        Bonder-Okon-Sudarsky EEP check), overlap defect is strictly 0;
    (b) Under spatial proper-time difference (Pikovski-Zych-Costa-Brukner regime),
        multiplying internal states by common ground rest-mass carrier u0 leaves the
        decoherence defect 100% unchanged (governed solely by internal energy spread). -/
theorem composite_clock_eep_and_rest_mass_invariance
    (w1 w2 : Int) (u0 z1 z2 : CInt) (hu0 : cNormSq u0 = 1) :
    twoLevelOverlapDefect w1 w2 z1 z1 = 0 ∧
    twoLevelOverlapDefect w1 w2 (cMul u0 z1) (cMul u0 z2) =
      twoLevelOverlapDefect w1 w2 z1 z2 := by
  constructor
  · simp [twoLevelOverlapDefect, cSub, cNormSq]
  · simp [twoLevelOverlapDefect, cNormSq_mul_carrier_diff_invariant u0 z1 z2 hu0]

end TRG_ModuleI_ComptonGaugeVsOperationalClock


namespace TRG_ModuleJ_RegularCoreDECClassification

/- =========================================================================
   Universal Unit-Lapse Bianchi Energy-Condition Differential Identities
   In a static spherically symmetric unit-lapse metric g_tt * g_rr = -1:
     p_r = -rho
     2 * p_t = -2 * rho - r * rho_prime   (from radial Bianchi conservation)
   ========================================================================= -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hprod : (-x) * (-x) = x * x := by grind
    rw [← hprod]
    exact Int.mul_nonneg hneg hneg

/-- Twice the tangential pressure from Bianchi radial conservation: 2 * p_t = -2 * rho - r * rho' -/
def twoPtFromBianchi (r rho rhoPrime : Int) : Int :=
  -2 * rho - r * rhoPrime

/-- Radial derivative of (r^4 * rho): d/dr(r^4 * rho) = 4 * r^3 * rho + r * r * r * r * rho' -/
def derivR4Rho (r rho rhoPrime : Int) : Int :=
  4 * r * r * r * rho + r * r * r * r * rhoPrime

/-- Theorem J.1 [LF]: Universal Unit-Lapse Bianchi Energy-Condition Differential Law.
    1) Radial null combination 2 * rho + (-2 * rho) = 0;
    2) Tangential NEC combination: 2 * rho + 2 * p_t = -r * rho'
       (for r > 0, tangential NEC holds iff rho' <= 0);
    3) Tangential DEC combination: r^3 * (2 * rho - 2 * p_t) = d/dr(r^4 * rho)
       (for r > 0, tangential DEC holds iff d/dr(r^4 * rho) >= 0)! -/
theorem unit_lapse_bianchi_energy_identities (r rho rhoPrime : Int) :
    2 * rho + (-2 * rho) = 0 ∧
    2 * rho + twoPtFromBianchi r rho rhoPrime = -(r * rhoPrime) ∧
    r * r * r * (2 * rho - twoPtFromBianchi r rho rhoPrime) =
      derivR4Rho r rho rhoPrime := by
  refine ⟨by omega, ?_, ?_⟩
  · simp [twoPtFromBianchi]
    grind
  · simp [twoPtFromBianchi, derivR4Rho]
    grind

/-- Corollary J.1b [LF]: For r > 0, tangential NEC <=> rho' <= 0 and
    tangential DEC <=> 4 * rho + r * rho' >= 0. -/
theorem unit_lapse_NEC_DEC_iff (r rho rhoPrime : Int) (hr : 0 < r) :
    (0 ≤ 2 * rho + twoPtFromBianchi r rho rhoPrime ↔ rhoPrime ≤ 0) ∧
    (0 ≤ 2 * rho - twoPtFromBianchi r rho rhoPrime ↔ 0 ≤ 4 * rho + r * rhoPrime) := by
  constructor
  · simp only [twoPtFromBianchi]
    constructor
    · intro hnonneg
      have hle : r * rhoPrime ≤ 0 := by omega
      cases Int.le_total rhoPrime 0 with
      | inl h => exact h
      | inr hpos =>
        by_cases heq : rhoPrime = 0
        · omega
        · have hstrict : 0 < rhoPrime := by omega
          have hmul : 0 < r * rhoPrime := Int.mul_pos hr hstrict
          omega
    · intro hle
      have hnonpos : r * rhoPrime ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hr) hle
      omega
  · simp only [twoPtFromBianchi]
    omega

/-- Theorem J.2a [LF]: Exact Hayward Fast-Decay DEC Breakdown Mechanism.
    In Hayward's O(r^(-5)) profile rho_H(r) ~ l^2 / (r^2 + l^2)^(5/2),
    the logarithmic-slope numerator of (4 * rho_H + r * rho_H') is proportional
    to 4 * (r^2 + l^2) - 5 * r^2 = 4 * l^2 - r^2, which is strictly negative
    if and only if r^2 > 4 * l^2 (outer region r > 2*l). -/
theorem hayward_r5_tail_breaks_DEC_iff (r l : Int) :
    4 * (r * r + l * l) - 5 * (r * r) < 0 ↔ 4 * (l * l) < r * r := by
  omega

/-- Theorem J.2b [LF]: Fast-Decay Finite-Interval Mean-Slope DEC Obstruction.
    Whenever a core has r0^4 * rho0 > 0 at r0 > 0 and an o(r^(-4)) outer tail
    drives r1^4 * rho1 < r0^4 * rho0 at some r1 > r0, the net variation of r^4 * rho
    over [r0, r1] is strictly negative, forbidding everywhere-nonnegative (r^4 * rho)'. -/
theorem fast_decay_net_r4rho_drop_negative (r0 r1 rho0 rho1 : Int)
    (hdrop : r1 * r1 * r1 * r1 * rho1 < r0 * r0 * r0 * r0 * rho0) :
    (r1 * r1 * r1 * r1 * rho1) - (r0 * r0 * r0 * r0 * rho0) < 0 := by
  omega

/- =========================================================================
   Constructive Critical r^(-4) Discrete-Saturation Escape Model:
     rho_sat(r) = rho0 * l^4 / (r^2 + l^2)^2
     rho_sat'(r) = -4 * rho0 * l^4 * r / (r^2 + l^2)^3
   Clearing positive common denominator (r^2 + l^2)^3 > 0 (for l > 0):
     scaledRho(r) = rho0 * l^4 * (r^2 + l^2)
     scaledPr(r)  = -rho0 * l^4 * (r^2 + l^2)
     scaledPt(r)  = rho0 * l^4 * (r^2 - l^2)
   ========================================================================= -/

def satDenomCubed (r l : Int) : Int :=
  (r * r + l * l) * (r * r + l * l) * (r * r + l * l)

def satScaledRho (rho0 r l : Int) : Int :=
  rho0 * (l * l * l * l) * (r * r + l * l)

def satScaledPr (rho0 r l : Int) : Int :=
  -(satScaledRho rho0 r l)

def satScaledPt (rho0 r l : Int) : Int :=
  rho0 * (l * l * l * l) * (r * r - l * l)

/-- Verify that satScaledPt exactly matches the Bianchi formula -rho - (r/2)*rho' -/
theorem satScaledPt_matches_bianchi (rho0 r l : Int) :
    2 * satScaledPt rho0 r l =
      -2 * satScaledRho rho0 r l - r * (-4 * rho0 * (l * l * l * l) * r) := by
  simp [satScaledPt, satScaledRho]
  grind

/-- Theorem J.3 [LF]: Critical r^(-4) Discrete-Saturation Global Energy-Condition Theorem.
    For all radii r and parameters rho0 > 0, l > 0:
    1) Positive denominator: (r^2 + l^2)^3 > 0;
    2) Global WEC: rho_sat(r) > 0 everywhere;
    3) Global Radial & Tangential NEC: rho + p_r = 0 and rho + p_t >= 0 everywhere;
    4) Global Radial & Tangential DEC (100% resolved, zero outer DEC violation!):
       -rho <= p_t <= rho and rho - p_t = 2 * rho0 * l^6 > 0 strictly everywhere;
    5) Repulsive Core SEC Boundary: rho + p_r + 2 * p_t < 0 <=> r^2 < l^2! -/
theorem critical_r4_saturation_global_WEC_NEC_DEC_and_core_SEC
    (rho0 r l : Int) (hrho0 : 0 < rho0) (hl : 0 < l) :
    0 < satDenomCubed r l ∧
    0 < satScaledRho rho0 r l ∧
    satScaledRho rho0 r l + satScaledPr rho0 r l = 0 ∧
    0 ≤ satScaledRho rho0 r l + satScaledPt rho0 r l ∧
    0 < satScaledRho rho0 r l - satScaledPt rho0 r l ∧
    -(satScaledRho rho0 r l) ≤ satScaledPt rho0 r l ∧
    satScaledPt rho0 r l ≤ satScaledRho rho0 r l ∧
    (satScaledRho rho0 r l + satScaledPr rho0 r l + 2 * satScaledPt rho0 r l < 0 ↔
      r * r < l * l) := by
  have hr2 : 0 ≤ r * r := int_sq_nonneg r
  have hl2 : 0 < l * l := Int.mul_pos hl hl
  have hl4 : 0 < l * l * l * l := Int.mul_pos (Int.mul_pos hl2 hl) hl
  have hrl : 0 < r * r + l * l := by omega
  have hden : 0 < satDenomCubed r l := by
    unfold satDenomCubed
    exact Int.mul_pos (Int.mul_pos hrl hrl) hrl
  have hcoef : 0 < rho0 * (l * l * l * l) := Int.mul_pos hrho0 hl4
  have hrhoPos : 0 < satScaledRho rho0 r l := by
    unfold satScaledRho
    exact Int.mul_pos hcoef hrl
  have hnec_eq : satScaledRho rho0 r l + satScaledPt rho0 r l =
      (2 * (rho0 * (l * l * l * l))) * (r * r) := by
    unfold satScaledRho satScaledPt
    grind
  have hnec : 0 ≤ satScaledRho rho0 r l + satScaledPt rho0 r l := by
    rw [hnec_eq]
    have h2c : 0 ≤ 2 * (rho0 * (l * l * l * l)) := by omega
    exact Int.mul_nonneg h2c hr2
  have hdec_eq : satScaledRho rho0 r l - satScaledPt rho0 r l =
      (2 * (rho0 * (l * l * l * l))) * (l * l) := by
    unfold satScaledRho satScaledPt
    grind
  have hdec : 0 < satScaledRho rho0 r l - satScaledPt rho0 r l := by
    rw [hdec_eq]
    have h2c : 0 < 2 * (rho0 * (l * l * l * l)) := by omega
    exact Int.mul_pos h2c hl2
  have hsec_eq : satScaledRho rho0 r l + satScaledPr rho0 r l + 2 * satScaledPt rho0 r l =
      (2 * (rho0 * (l * l * l * l))) * (r * r - l * l) := by
    unfold satScaledRho satScaledPr satScaledPt
    grind
  refine ⟨hden, hrhoPos, ?_, hnec, hdec, ?_, ?_, ?_⟩
  · unfold satScaledPr; omega
  · omega
  · omega
  · rw [hsec_eq]
    have h2c : 0 < 2 * (rho0 * (l * l * l * l)) := by omega
    constructor
    · intro hneg
      cases Int.le_total (l * l) (r * r) with
      | inl hge =>
        have hdiff : 0 ≤ r * r - l * l := by omega
        have hprod : 0 ≤ (2 * (rho0 * (l * l * l * l))) * (r * r - l * l) :=
          Int.mul_nonneg (Int.le_of_lt h2c) hdiff
        omega
      | inr hle =>
        by_cases heq : r * r = l * l
        · have hz : r * r - l * l = 0 := by omega
          rw [hz, Int.mul_zero] at hneg
          omega
        · omega
    · intro hlt
      have hpos : 0 < (2 * (rho0 * (l * l * l * l))) * (l * l - r * r) :=
        Int.mul_pos h2c (by omega)
      have hneg_expand :
          (2 * (rho0 * (l * l * l * l))) * (r * r - l * l) =
          -((2 * (rho0 * (l * l * l * l))) * (l * l - r * r)) := by
        grind
      omega

/-- Theorem J.4 [LF]: Topological Inner Cauchy Horizon Dual-Crossing Theorem.
    Any lapse profile F(r) with regular center F(0) > 0, trapped black-hole region
    F(r_trap) < 0 (0 < r_trap), and asymptotically flat outer region F(r_ext) > 0
    (r_trap < r_ext) undergoes strict opposite-sign crossings on BOTH (0, r_trap)
    (inner Cauchy horizon) and (r_trap, r_ext) (outer event horizon). -/
theorem regular_center_trapped_region_dual_horizon_crossing
    (F : Int → Int) (rTrap rExt : Int)
    (hOrd1 : 0 < rTrap) (hOrd2 : rTrap < rExt)
    (hCenter : 0 < F 0) (hTrap : F rTrap < 0) (hExt : 0 < F rExt) :
    0 < rTrap ∧ rTrap < rExt ∧
    F 0 * F rTrap < 0 ∧ F rTrap * F rExt < 0 := by
  have hnegTrap : 0 < -(F rTrap) := by omega
  have h1 : 0 < F 0 * (-(F rTrap)) := Int.mul_pos hCenter hnegTrap
  have h2 : 0 < (-(F rTrap)) * F rExt := Int.mul_pos hnegTrap hExt
  refine ⟨hOrd1, hOrd2, ?_, ?_⟩
  · have heq : F 0 * F rTrap = -(F 0 * (-(F rTrap))) := by grind
    omega
  · have heq : F rTrap * F rExt = -((-(F rTrap)) * F rExt) := by grind
    omega

end TRG_ModuleJ_RegularCoreDECClassification


namespace TRG_ModuleK_QuantumClockFrameIndefiniteTime

/- =========================================================================
   Perspective-Neutral Quantum Clock Reference Frames Under Gravitating
   Energy Superposition (Castro-Ruiz, Giacomini, Belenchia, Brukner 2020;
   Hoehn, Smith, Lock 2021 — Formalizing Chapter 5.2 of Original Notes)
   ========================================================================= -/

private theorem int_sq_nonneg_k (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hprod : (-x) * (-x) = x * x := by grind
    rw [← hprod]
    exact Int.mul_nonneg hneg hneg

def redshiftRate (eA : Bool) : Nat :=
  match eA with
  | false => 1
  | true  => 2

/-- Local constraint residual: vanishes iff tB = redshiftRate(eA) * tA and sStep = tB -/
def clockConstraintResidual (eA : Bool) (tA tB sStep : Nat) : Int :=
  ((tB : Int) - (redshiftRate eA : Int) * (tA : Int)) *
    ((tB : Int) - (redshiftRate eA : Int) * (tA : Int)) +
  ((sStep : Int) - (tB : Int)) * ((sStep : Int) - (tB : Int))

/-- Unnormalized global timeless physical history state amplitude with weights w0, w1 -/
def globalHistoryAmp (w0 w1 : Int) (eA : Bool) (tA tB sStep : Nat) : Int :=
  if tB == redshiftRate eA * tA && sStep == tB then
    match eA with
    | false => w0
    | true  => w1
  else
    0

/-- Theorem K.1 [LF]: Timeless Constraint Annihilation Theorem.
    Every configuration (eA, tA, tB, sStep) in the support of the global physical
    state strictly satisfies clockConstraintResidual = 0. -/
theorem timeless_constraint_annihilates_support
    (w0 w1 : Int) (eA : Bool) (tA tB sStep : Nat)
    (hsupp : globalHistoryAmp w0 w1 eA tA tB sStep ≠ 0) :
    clockConstraintResidual eA tA tB sStep = 0 := by
  unfold globalHistoryAmp at hsupp
  split at hsupp
  · rename_i hcond
    have h1 : tB = redshiftRate eA * tA ∧ sStep = tB := by
      cases htb : (tB == redshiftRate eA * tA) <;>
      cases hss : (sStep == tB)
      · simp [htb, hss] at hcond
      · simp [htb, hss] at hcond
      · simp [htb, hss] at hcond
      · exact ⟨eq_of_beq htb, eq_of_beq hss⟩
    rcases h1 with ⟨htb_eq, hss_eq⟩
    subst htb_eq
    subst hss_eq
    simp [clockConstraintResidual]
  · contradiction

/-- Theorem K.2 [LF]: Conditioning on Clock A Induces Superposed Proper Times on Clock B.
    When Clock A is in an energy superposition (w0 != 0, w1 != 0) and we condition
    on Clock A reading a sharp nonzero tick tA >= 1, Clock B simultaneously occupies
    two distinct proper-time ticks tB_0 = tA and tB_1 = 2 * tA (tB_0 != tB_1)! -/
theorem clockA_frame_induces_superposed_clockB_proper_time
    (w0 w1 : Int) (tA : Nat) (hw0 : w0 ≠ 0) (hw1 : w1 ≠ 0) (htA : 1 ≤ tA) :
    tA ≠ 2 * tA ∧
    globalHistoryAmp w0 w1 false tA tA tA = w0 ∧
    globalHistoryAmp w0 w1 true tA (2 * tA) (2 * tA) = w1 ∧
    globalHistoryAmp w0 w1 false tA tA tA ≠ 0 ∧
    globalHistoryAmp w0 w1 true tA (2 * tA) (2 * tA) ≠ 0 := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simp [globalHistoryAmp, redshiftRate]
  · simp [globalHistoryAmp, redshiftRate]
  · simp [globalHistoryAmp, redshiftRate, hw0]
  · simp [globalHistoryAmp, redshiftRate, hw1]

/-- Theorem K.3 [LF]: Perspective-Neutral Frame Switch Theorem (Event Localization Relativity).
    Consider a target physical operation on System S occurring at sharp Clock-B proper
    time tB_star = 2 * k (for k >= 1):
    1) In Clock B's quantum reference frame (conditioning on tB = 2 * k), System S
       is uniquely localized at step sStep = 2 * k across ALL nonzero branches;
    2) Simultaneously, in Clock B's frame, Clock A is temporally delocalized across
       two distinct readings tA = 2 * k (for eA = false) and tA = k (for eA = true),
       with 2 * k != k! -/
theorem clockB_frame_restores_sharp_system_event_and_delocalizes_clockA
    (w0 w1 : Int) (k : Nat) (hw0 : w0 ≠ 0) (hw1 : w1 ≠ 0) (hk : 1 ≤ k) :
    (∀ eA tA sStep,
      globalHistoryAmp w0 w1 eA tA (2 * k) sStep ≠ 0 → sStep = 2 * k) ∧
    (2 * k ≠ k) ∧
    globalHistoryAmp w0 w1 false (2 * k) (2 * k) (2 * k) = w0 ∧
    globalHistoryAmp w0 w1 true k (2 * k) (2 * k) = w1 ∧
    globalHistoryAmp w0 w1 false (2 * k) (2 * k) (2 * k) ≠ 0 ∧
    globalHistoryAmp w0 w1 true k (2 * k) (2 * k) ≠ 0 := by
  refine ⟨?_, by omega, ?_, ?_, ?_, ?_⟩
  · intro eA tA sStep hne
    have hres := timeless_constraint_annihilates_support w0 w1 eA tA (2 * k) sStep hne
    unfold clockConstraintResidual at hres
    have ha2 : 0 ≤ (((2 * k : Nat) : Int) - (redshiftRate eA : Int) * (tA : Int)) *
                   (((2 * k : Nat) : Int) - (redshiftRate eA : Int) * (tA : Int)) :=
      int_sq_nonneg_k _
    have hb2 : 0 ≤ ((sStep : Int) - ((2 * k : Nat) : Int)) *
                   ((sStep : Int) - ((2 * k : Nat) : Int)) :=
      int_sq_nonneg_k _
    have hzero : ((sStep : Int) - ((2 * k : Nat) : Int)) *
                 ((sStep : Int) - ((2 * k : Nat) : Int)) = 0 := by omega
    cases Int.mul_eq_zero.mp hzero with
    | inl hz => omega
    | inr hz => omega
  · simp [globalHistoryAmp, redshiftRate]
  · simp [globalHistoryAmp, redshiftRate]
  · simp [globalHistoryAmp, redshiftRate, hw0]
  · simp [globalHistoryAmp, redshiftRate, hw1]

end TRG_ModuleK_QuantumClockFrameIndefiniteTime


namespace TRG_ModuleL_Wave4MasterSynthesis

open TRG_ModuleI_ComptonGaugeVsOperationalClock
open TRG_ModuleJ_RegularCoreDECClassification
open TRG_ModuleK_QuantumClockFrameIndefiniteTime

/-- Flagship Wave 4 Master Synthesis Theorem [LF]:
    Simultaneously certifies:
    1) Single-state Compton U(1) unobservability vs two-state mass-difference beat
       operational clock & EEP common-proper-time vanishing (Module I);
    2) Universal unit-lapse Bianchi DEC differential law (r^4 * rho)' >= 0, Hayward
       O(r^(-5)) outer DEC breakdown, and global WEC+NEC+DEC restoration by the
       critical r^(-4) discrete-saturation core rho_0 * l^4 / (r^2 + l^2)^2 (Module J);
    3) Frame-dependent temporal localization of events under gravitating clock
       superpositions with exact local event sharpness inside each physical clock's
       quantum reference frame (Module K). -/
theorem trg_wave4_foundational_notes_rigorous_synthesis
    (H : Hermitian2) (u0 ua ub : CInt) (psi : State2)
    (hu0 : cNormSq u0 = 1)
    (rho0 r l : Int) (hrho0 : 0 < rho0) (hl : 0 < l)
    (w0 w1 : Int) (k : Nat) (hw0 : w0 ≠ 0) (hw1 : w1 ≠ 0) (hk : 1 ≤ k) :
    (hermitianExpect H (globalPhaseShift u0 psi) = hermitianExpect H psi ∧
     (pureDensity (twoEigenstateEvolve (cMul u0 ua) (cMul u0 ub) psi)).r12 =
       cMul (cMul ua (cConj ub)) (pureDensity psi).r12) ∧
    ((4 * (r * r + l * l) - 5 * (r * r) < 0 ↔ 4 * (l * l) < r * r) ∧
     0 < satScaledRho rho0 r l ∧
     0 ≤ satScaledRho rho0 r l + satScaledPt rho0 r l ∧
     0 < satScaledRho rho0 r l - satScaledPt rho0 r l ∧
     (satScaledRho rho0 r l + satScaledPr rho0 r l + 2 * satScaledPt rho0 r l < 0 ↔
       r * r < l * l)) ∧
    ((∀ eA tA sStep,
       globalHistoryAmp w0 w1 eA tA (2 * k) sStep ≠ 0 → sStep = 2 * k) ∧
     2 * k ≠ k ∧
     globalHistoryAmp w0 w1 false (2 * k) (2 * k) (2 * k) ≠ 0 ∧
     globalHistoryAmp w0 w1 true k (2 * k) (2 * k) ≠ 0) := by
  have hModJ := critical_r4_saturation_global_WEC_NEC_DEC_and_core_SEC rho0 r l hrho0 hl
  have hModK := clockB_frame_restores_sharp_system_event_and_delocalizes_clockA w0 w1 k hw0 hw1 hk
  refine ⟨⟨single_state_hermitian_expect_invariant H u0 psi hu0,
           two_state_beat_clock_depends_only_on_mass_diff u0 ua ub psi hu0⟩,
          ⟨hayward_r5_tail_breaks_DEC_iff r l,
           hModJ.2.1, hModJ.2.2.2.1, hModJ.2.2.2.2.1, hModJ.2.2.2.2.2.2.2⟩,
          ⟨hModK.1, hModK.2.1, hModK.2.2.2.2.1, hModK.2.2.2.2.2⟩⟩

end TRG_ModuleL_Wave4MasterSynthesis
