# Timeless Relational Geometry (TRG) — Pure-`Init` Lean 4 (`v4.37.1`) Formalization & Experimental Falsification Suite (`Modules A–T`)

**无时间关系几何（TRG）：局域关系时钟、离散复相位时空涌现、引力—量子自洽反馈与实验裁决可观测量的零依赖纯内核 Lean 4 形式化体系（Modules A–T）**

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.1_Pure_Init-blue)](#reproducible-verification)
[![Imports](https://img.shields.io/badge/External_Imports-0_(Zero_Mathlib)-brightgreen)](#reproducible-verification)
[![Custom Axioms](https://img.shields.io/badge/Custom_Axioms_&_Sorry-0-brightgreen)](#reproducible-verification)
[![TRG Mainline Theorems](https://img.shields.io/badge/TRG_Modules_A--T-13%2C373_Lines_%7C_805_Theorems-purple)](#architecture-of-the-trg-physics-mainline-modules-at)
[![License](https://img.shields.io/badge/License-Non--Commercial_(CC_BY--NC_4.0_%2B_PolyForm_NC_1.0.0)-darkred)](#non-commercial-dual-license)

## Epistemic Discipline & Scope (认识论纪律与命题对齐准则)

Machine-checked formalization in Lean 4 guarantees **100% deductive mathematical validity from explicit definitions and stated hypotheses**—it never substitutes for empirical confirmation in nature. Following rigorous formalization-fidelity auditing standards (cf. Bastounis, Circelli & Hansen, `arXiv:2610.08144`), every claim in this repository is strictly partitioned into four epistemic tiers and audited for **1-to-1 semantic fidelity** between natural-language propositions and Lean 4 theorem statements (see [`04_Foundational_Notes_Rigorous_Physics_Formulation.md`](04_Foundational_Notes_Rigorous_Physics_Formulation.md) and [`05_TRG_Wave5_Proposition_Lean_Fidelity_Ledger.md`](05_TRG_Wave5_Proposition_Lean_Fidelity_Ledger.md)):

- **`[LF]` (Lean 4 Formalized Theorem)**: Machine-verified in bare `Lean v4.37.1` (`Init` prelude only, `0` external imports, `0` `axiom`/`sorry`/`admit`/`native_decide`/`unsafe`/`partial`/`noncomputable`, compiled under `-DwarningAsError=true -j 1`, and audited via `#print axioms`).
- **`[Lit/Exp]` (Established Physics Literature & Experimental Bounds)**: Peer-reviewed theorems and observational constraints from general relativity, quantum field theory in curved spacetime, quantum foundations, multi-messenger astrophysics (`GRB 090510`, `GW170817`, EHT), and precision interferometry.
- **`[PH]` (Explicit Physical Modeling Hypothesis)**: Falsifiable physical postulates bridging discrete relational mathematics to candidate spacetime and matter phenomenology.
- **`[O]` (Open Continuum & Experimental Frontier)**: Unresolved continuum field-theoretic limits (e.g., full 3+1D non-perturbative diffeomorphism renormalization, nonlinear PDE Cauchy-horizon backreaction) and laboratory/astrophysical measurements required to adjudicate competing physical corridors.

## Architecture of the TRG Physics Mainline (`Modules A–T`)

Across the two primary TRG physics libraries (**Wave 3: `Modules A–H`** and **Wave 5 Unified Closure: `Modules I–T`**), the mainline formalization comprises **`20` namespaces, `13,373` lines of pure-`Init` Lean 4 code, and `805` kernel-verified theorems** (`704` public theorems + `101` private lemmas):

### Part I — Wave 3 Core Foundations (`Modules A–H`: `7,478` lines, `480` theorems)
File: [`TRG_EmergentSpacetime_RelationalClock_SelfConsistentGravity_PureInit.lean`](TRG_EmergentSpacetime_RelationalClock_SelfConsistentGravity_PureInit.lean)

| Module | Namespace | Core Verified Mathematical Results (`[LF]`) |
| :--- | :--- | :--- |
| **Module A** | `TRG_ModuleA_RelationalClock` | Perspective-neutral relational derivative $\mathcal{D}_T(C,A)=\{A,C\}/\{T,C\}$; strict invariance under non-vanishing lapse rescaling $C \mapsto N\cdot C$ on $C=0$; bounded-energy clock turning-point obstruction ($\{q_1,C\}=0$ at $p_1=0$) and local clock-atlas chain rule. |
| **Module B** | `TRG_ModuleB_ProperTimeInterferometry` | Two-path proper-time phase accumulation $\Delta\phi = -mc^2\Delta\tau/\hbar$ in spatial interferometers vs. null-worldline ($d\tau=0$) proper-time invariance. |
| **Module C** | `TRG_ModuleC_TimeDilationEntanglement` | Composite clock in gravitational height superposition: unitary internal–CoM entanglement reduces spatial interference visibility without non-unitary wavefunction collapse. |
| **Module D** | `TRG_ModuleD_GravityQuantumTrilemma` | Gravity–quantum coupling trilemma: (A) deterministic branch-nonlinear feedback violates relativistic no-signaling on Bell states ($\Delta\langle\sigma_x\rangle = 24/25 \neq 0$); (B) deterministic expectation-value semiclassical gravity suffers ghost-branch cancellation; (C) controlled quantum-geometry entanglement preserves 100% no-signaling and 100% single-branch autonomy. |
| **Module E** | `TRG_ModuleE_DiscreteRelationalLaplacian` | Symmetric bond-weighted graph Laplacian $(\Delta_J f)(x) = \sum_y J_{xy}(f(x)-f(y))$, self-consistent bond-stiffness response, and weak-field Newtonian–Poisson reduction. |
| **Module F** | `TRG_ModuleF_RegularCoreGeometry` | De Sitter-like core saturation removes central curvature divergence while recovering exterior Schwarzschild asymptotics; exact audit uncovering Hayward exterior tangential DEC violation for $r > 2\ell$. |
| **Module G** | `TRG_ModuleG_SpacetimeEmergence` | Hermann Weyl lattice tile no-go ($d_{\mathrm{graph}}^2 / d_{\mathrm{Euclid}}^2 \equiv 2$, permanent 100% classical anisotropy at all scales $N \ge 1$) vs. quantum complex-phase principal symbol $\omega_{\mathrm{principal}}(\mathbf{k}) = g^{ij}_{\mathrm{emerg}} k_i k_j$ restoring continuous $SO(d)$ rotational invariance up to $O((k\ell)^4)$. |
| **Module H** | `TRG_ModuleH_EndToEndSynthesis` | End-to-end cross-module synthesis of `Modules A–G`. |

### Part II — Wave 4 & Wave 5 Mathematical Gap Closure & Experimental Referee Suite (`Modules I–T`: `5,895` lines, `325` theorems)
File: [`TRG_Wave5_CompleteMathAndExperimentalClosure_ModulesItoT_PureInit.lean`](TRG_Wave5_CompleteMathAndExperimentalClosure_ModulesItoT_PureInit.lean) *(integrates Wave 4 `Modules I–L` in full alongside Wave 5 `Modules M–T`; standalone Wave 4 snapshot also preserved in [`TRG_Wave4_ComptonGauge_RegularCoreDEC_QRFClock_PureInit.lean`](TRG_Wave4_ComptonGauge_RegularCoreDEC_QRFClock_PureInit.lean))*

| Module | Namespace | Public Thms | Core Verified Mathematical & Experimental-Referee Results (`[LF]`) |
| :--- | :--- | :---: | :--- |
| **Module I** | `TRG_ModuleI_ComptonGaugeVsOperationalClock` | `12` | Resolves the Wolf–Müller Compton-clock debate: a single mass state on a single worldline carries only an unobservable global $U(1)$ gauge phase; an operational single-worldline clock emerges iff $\ge 2$ mass/internal-energy eigenstates interfere at $\Omega_{ab} = (m_a-m_b)c^2/\hbar = \Delta E_{\mathrm{int}}/\hbar$ (carrier $m_0$ cancels); internal–CoM overlap defect vanishes at $\Delta\tau=0$ (Einstein Equivalence Principle). |
| **Module J** | `TRG_ModuleJ_RegularCoreDECClassification` | `12` | Unit-lapse ($p_r=-\rho$) Bianchi differential laws $2(\rho+p_t)=-r\rho'$ and $2r^3(\rho-p_t)=(r^4\rho)'$; proof that any fast-decay $o(r^{-4})$ regular core inevitably breaks DEC; explicit critical $r^{-4}$ saturation profile $\rho_{\mathrm{sat}}(r)=\rho_0\ell^4/(r^2+\ell^2)^2$ satisfying **WEC + NEC + DEC globally on $[0,\infty)$**, violating SEC iff $r < \ell$, plus dual-horizon crossing theorem ($r_-, r_+$). |
| **Module K** | `TRG_ModuleK_QuantumClockFrameIndefiniteTime` | `8` | Quantum clock reference frames under gravitating energy superposition ($\hat{C}|\Psi\rangle=0$): conditioning on sharp Clock $A$ induces superposed proper times ($t_A$ vs. $2t_A$) on Clock $B$, whereas switching to Clock $B$'s frame at $t_B=2k$ restores sharp local system evolution step $2k$ while delocalizing Clock $A$. |
| **Module L** | `TRG_ModuleL_Wave4MasterSynthesis` | `2` | Unified master synthesis of `Modules I–K`. |
| **Module M** | `TRG_ModuleM_DiscreteVariationalAction` | `43` | **Gap 1 Closure**: First-principles discrete relational action $S_{\mathrm{TRG}}[J,\psi]$ with exact cubic Taylor decomposition; variational stress-energy $T_{xy}[\psi]=-\frac{1}{4}(\psi_x-\psi_y)^2$; Euler–Lagrange `iff` theorems for curved-graph Poisson $(\Delta_J\psi)_x=\rho_x$ and bond equation $K_{\mathrm{EH}}(J_{xy}-J_0)=T_{xy}[\psi]$; Noether shift invariance & $\sum_x\rho_x=0$ integrability lock; diagonal Hessian positivity; 3D 6-neighbor star reduction to $\Delta_{\mathrm{3D}}\Phi = \rho/(2K_{\mathrm{EH}}J_0)$. |
| **Module N** | `TRG_ModuleN_CauchyHorizonStability` | `54` | **Gap 2 Closure**: Simple-root inner horizon ($\kappa_->0$) forces unbounded exponential blueshift $E_n=(1+\kappa_-\Delta v)^n E_0$; odd-multiplicity ($m\ge 3$) requirement for sign-crossing degenerate inner horizons; explicit rational regular-core solution $F_{\mathrm{deg}}(r)=\frac{(r-1)^3(r-2)}{r^4+r^3+10r^2-7r+2}$ with $F(0)=1, F'(0)=0$, $\kappa_-=0$ at $r_-=1$ (unit blueshift factor), $\kappa_+=1/104>0$ at $r_+=2$, global WEC ($\rho>0$), and transparent audit of far-field tangential DEC violation at $r=10$. |
| **Module O** | `TRG_ModuleO_CausalDiamondEntropy` | `41` | **Gap 3 Closure**: Exact $1+3$D discrete causal-diamond combinatorics ($3V_4(N)=2N^4+4N^3+10N^2+8N+3$ bulk events vs. $A_{\mathrm{corner}}(N)=4N^2+2$ 2D corner vertices); null evolution + radial Gauss-flux 2-sided bijection onto corner states ($\dim\mathcal{H}_{\mathrm{phys}} = d^{A_{\mathrm{corner}}(N)} > 0$); Bekenstein–Hawking $S=A/(4\ell_P^2)$ match at $\Delta A=4\ell_P^2 s_{\mathrm{bit}}$; neutral zero-charge sector $\frac{4^M}{2M+1}\le\binom{2M}{M}<4^M$ yielding logarithmic entropy deficit $0 < \Delta_{\log} \le \lfloor\log_2(2M)\rfloor+1$. |
| **Module P** | `TRG_ModuleP_MultiClockConstraintAlgebra` | `36` | **Gap 4 Closure**: Quantum central Schwinger-term anomaly $[C_1,C_2]=\alpha I_n$ ($\alpha\neq 0$) collapses physical kernel $\ker C_1\cap\ker C_2=\{0\}$ (with trace obstruction $\operatorname{Tr}[C_1,C_2]=0$ and 2D traceless collapse witness); first-class closure $[C_1,C_2]=F_1 C_1+F_2 C_2$ preserves $\ker C_2$ under $(I+\varepsilon C_1)$ with nontrivial 4D two-region state $\psi_{\mathrm{phys}}=(1,1,1,1)$; many-fingered slicing path independence $\iff [U_1,U_2]=0$. |
| **Module Q** | `TRG_ModuleQ_GravityQuantumExperimentalReferee` | `31` | **Experimental Referee I (BMV vs. Oppenheim)**: All classical/stochastic LOCC gravity mixtures satisfy partial-transpose positivity $\langle w|\rho_{\mathrm{LOCC}}^{T_B}|w\rangle \ge 0$; Architecture C BMV states achieve strict negativity $<0$ at **every** nontrivial rational unit-circle phase $c^2+s^2=1, (c,s)\neq(1,0)$ (100% falsifying LOCC classical gravity if observed); Oppenheim jump Cauchy–Schwarz & decoherence–diffusion bound $4D_p\lambda_{\mathrm{dec}} \ge (\Delta F)^2$. |
| **Module R** | `TRG_ModuleR_AstrophysicalAndClockObservables` | `32` | **Experimental Referee II (Astrophysics & Quantum Clocks)**: Lattice bond-inversion parity cancels linear LIV ($c_3=0$) and suppresses quadratic LIV below `GRB 090510` Fermi-LAT bounds by $\frac{3}{2}\times 10^{-17} < 10^{-16}$ at $E/E_{\mathrm{Planck}}=10^{-17}$; `GW170817` locks $\|\alpha_{\mathrm{GW}}-\alpha_{\mathrm{EM}}\|/\alpha_{\mathrm{EM}}\le 6\times 10^{-15}$; single-state atom interferometer blindness to $\beta_{\mathrm{int}}$ vs. two-level clock interferometer isolation of $\alpha_{\mathrm{UGR}}=\beta_{\mathrm{int}}-\beta_0$. |
| **Module S** | `TRG_ModuleS_BlackHoleObservablesAndFidelity` | `23` | **Experimental Referee III (Photon Sphere & EHT Shadow)**: Schwarzschild $r_{\mathrm{ph}}=\frac{3}{2}r_s$, $V_{\mathrm{null}}''(\frac{3}{2}r_s)=-\frac{32}{81 r_s^4}<0$, $b_c^2=\frac{27}{4}r_s^2$; exact first-order shifts for TRG $r^{-4}$ core ($\delta r_{\mathrm{ph}}=-\frac{4}{3}q r_s$, $\delta b_c^2=-9q r_s^2+O(q^2)$) vs. Hayward $r^{-5}$ core ($\delta r_{\mathrm{ph}}=-\frac{10}{9}\varepsilon r_s$, $\delta b_c^2=-6\varepsilon r_s^2+O(\varepsilon^2)$); Planck-scale EHT compatibility ($0<q\le 10^{-38} \implies <2\times 10^{-38}<1\%$ shadow shrinkage) vs. macroscopic falsification ($\ge 1/15\approx 6.67\%$ for $q\in[1/20,1/4]$). |
| **Module T** | `TRG_ModuleT_Wave5GrandMasterSynthesis` | `2` | Grand master closure theorems uniting pure-mathematical gap closures (`Modules M–P`) and experimental referee observables (`Modules Q–S`). |

## Repository File Inventory & Checksums

### 1. Pure-Physics TRG Mainline Formalizations & Academic Documentation
| File | Description | Metrics / SHA-256 |
| :--- | :--- | :--- |
| [`TRG_EmergentSpacetime_RelationalClock_SelfConsistentGravity_PureInit.lean`](TRG_EmergentSpacetime_RelationalClock_SelfConsistentGravity_PureInit.lean) | **Wave 3 Pure-`Init` Lean 4 Library (`Modules A–H`)** | `7,478` lines, `480` thms (`422` pub)<br>SHA-256: `262a4e88518be17f80332046c9ba1bc7147a3ff4040d7b8136dc9cb2d389a3d5` |
| [`TRG_Wave5_CompleteMathAndExperimentalClosure_ModulesItoT_PureInit.lean`](TRG_Wave5_CompleteMathAndExperimentalClosure_ModulesItoT_PureInit.lean) | **Wave 4 + Wave 5 Unified Pure-`Init` Lean 4 Master Library (`Modules I–T`)** | `5,895` lines, `325` thms (`282` pub)<br>SHA-256: `6de4f49103471d89e562623f6d5f33645561660ab977c9dbc240decf181347c9` |
| [`TRG_Wave4_ComptonGauge_RegularCoreDEC_QRFClock_PureInit.lean`](TRG_Wave4_ComptonGauge_RegularCoreDEC_QRFClock_PureInit.lean) | Standalone Wave 4 snapshot (`Modules I–L`, superseded/included in `TRG_Wave5` above) | `594` lines, `34` pub thms<br>SHA-256: `8811e2c6b525c854d36ffee52ca31e3c76498a7020ad9e1bb4debff37ce8b0eb` |
| [`05_TRG_Wave5_Proposition_Lean_Fidelity_Ledger.md`](05_TRG_Wave5_Proposition_Lean_Fidelity_Ledger.md) | **Wave 5 Proposition-to-Lean 1:1 Semantic Fidelity Audit & Experimental Falsification Ledger (`Modules I–T`)** | `20,070` bytes<br>SHA-256: `2fcc82fa5d378e433da68dea77a8720aa139dbca5b48b223af36863e96a7741a` |
| [`04_Foundational_Notes_Rigorous_Physics_Formulation.md`](04_Foundational_Notes_Rigorous_Physics_Formulation.md) | **Modern Theoretical Physics Formulation (`v0.3`)**: Translates foundational intuition into standard GR/QFT/QRF terminology with `[LF]`/`[Lit]`/`[PH]`/`[O]` boundaries | `26,857` bytes<br>SHA-256: `794f057731122560756d9a1c719860c60fedbedde92aa53247697b58ddbc9d6f` |
| [`TRG_Emergent_Spacetime_Illustrated_Monograph_v2_EN.pdf`](TRG_Emergent_Spacetime_Illustrated_Monograph_v2_EN.pdf) | **2nd Edition Illustrated Monograph (English Edition, `Modules A–T`)**: 11-page technical monograph with 6 vector figures & 4 fidelity/frontier tables | `11` pages, `697,728` bytes<br>SHA-256: `6a68a65b6138e98718069cc9b9adc4ca46ccbad5953ea518ac95981c75ab4806` |
| [`TRG_Emergent_Spacetime_Illustrated_Monograph_v2.pdf`](TRG_Emergent_Spacetime_Illustrated_Monograph_v2.pdf) | **2nd Edition Illustrated Monograph (Chinese Edition, `Modules A–T`)**: 11-page typeset monograph covering all 20 modules & experimental referees | `11` pages, `1,177,587` bytes<br>SHA-256: `f50ff54fd585d1bc7e0f703f94e30d1f30caa007779d5640a6f74c6ee1739107` |
| [`TRG_Emergent_Spacetime_Illustrated_Monograph.pdf`](TRG_Emergent_Spacetime_Illustrated_Monograph.pdf) | 1st Edition 8-page illustrated monograph covering Wave 3 (`Modules A–H`) | `8` pages, `985,547` bytes<br>SHA-256: `3d27376f09021f970896c3755254992a35feca58677b712bd53934ef9243a575` |
| [`03_TRG_Emergent_Spacetime_Literature_Audit.md`](03_TRG_Emergent_Spacetime_Literature_Audit.md) | Literature cross-audit against Page–Wootters, Höhn–Smith–Lock, Weyl anisotropy, Gisin–Polchinski, `GRB 090510`, and `GW170817` | `11,783` bytes |
| [`02_TRG_Next_Derivation_v0.1.md`](02_TRG_Next_Derivation_v0.1.md) | Initial Wave 3 mathematical derivation blueprint (`v0.1`) | `28,059` bytes |
| [`01_Foundational_Physics_Notes.md`](01_Foundational_Physics_Notes.md) | Original foundational intuition notes (preserved verbatim for historical provenance; superseded in formal terminology by `04_*.md`) | `8,616` bytes |
| [`lean-toolchain`](lean-toolchain) | Toolchain pin (`leanprover/lean4:v4.37.1`) | `leanprover/lean4:v4.37.1` |

### 2. Historical Cross-Disciplinary Foundation Archive (Decoupled from Physics Mainline)
- [`TimelessRigidUniverse_GRQM_CollatzS35_HodgeRigidity_Wave2Master_PureInit.lean`](TimelessRigidUniverse_GRQM_CollatzS35_HodgeRigidity_Wave2Master_PureInit.lean) (`18,750` lines, `1,041` theorems across `16` namespaces): Early Wave 2 pure-`Init` exploratory archive recording cross-disciplinary discrete-coupling analogies alongside pure number-theoretic and algebraic-geometric sub-modules. Per strict domain decoupling (`04_*.md`, Section 7), all physical and mathematical claims of the **TRG Physics Mainline** rely exclusively on the standalone, domain-pure libraries (`TRG_EmergentSpacetime_..._PureInit.lean` and `TRG_Wave5_..._PureInit.lean`).

## Reproducible Verification

Every `.lean` file in this repository depends **only** on Lean 4's built-in `Init` prelude (`0` `import` statements, `0` Mathlib or external packages, `0` custom axioms). Install `leanprover/lean4:v4.37.1` via `elan` and run directly:

```bash
# Verify Wave 3 (Modules A–H: 7,478 lines, 480 theorems)
lean -DwarningAsError=true -j 1 TRG_EmergentSpacetime_RelationalClock_SelfConsistentGravity_PureInit.lean

# Verify Wave 4 + Wave 5 Unified Master Library (Modules I–T: 5,895 lines, 325 theorems)
lean -DwarningAsError=true -j 1 TRG_Wave5_CompleteMathAndExperimentalClosure_ModulesItoT_PureInit.lean
```

Both commands exit with code `0` (`0` errors, `0` warnings). Every public theorem uses at most Lean's built-in standard kernel axioms `{propext, Classical.choice, Quot.sound}`.

## Non-Commercial Dual License

This repository is publicly archived strictly for **academic research, educational study, and non-commercial formal verification** under dual non-commercial licenses (see [`LICENSE`](LICENSE)):
- **Prose Documentation, Derivations, Figures & PDF Monograph (`*.md`, `*.pdf`)**: [Creative Commons Attribution-NonCommercial 4.0 International (CC BY-NC 4.0)](https://creativecommons.org/licenses/by-nc/4.0/legalcode).
- **Lean 4 Formal Verification Source Code (`*.lean`)**: [PolyForm Noncommercial License 1.0.0](https://polyformproject.org/licenses/noncommercial/1.0.0/).

Commercial use, commercial redistribution, or incorporation into commercial products or paid services requires prior written authorization from the author (`qingxuan-dev`).
