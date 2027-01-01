# 无时间关系动力学、离散相位涌现几何与引力—量子自洽反馈：原始物理笔记的现代理论物理规范重构（v0.3）

**文档定位：** 本文档将《物理学底层逻辑重构笔记》（`01_Foundational_Physics_Notes.md`）中的五组核心物理直觉，逐章翻译为无歧义、可证伪、与现代理论物理文献严格对齐的规范学术表述，并整合第一至第四波（Modules A–L）纯 `Init` Lean 4（`v4.37.1`）形式化数学验证结果。

**认识论纪律：** 数学形式化证明（`[LF]`）仅保证**在显式定义与前提下数学推论 100% 无误**，绝不自动等同于已被实验证实的物理自然律。全文严格区分：
- **`[LF]`（Lean 4 已形式化验证）**：已在纯 `Init` Lean 4（`v4.37.1`，零第三方依赖、零自定义公理）中通过 `-DwarningAsError=true` 与 `#print axioms` 核验的数学定理；
- **`[Lit/Exp]`（主流物理文献与实验边界）**：现代广义相对论、量子场论、量子基础与天体物理观测已确立的定理或实验约束；
- **`[PH]`（显式物理建模假说）**：模型为连接数学结构与真实宇宙所引入的物理假设；
- **`[O]`（开放物理缺口）**：尚未从微观第一性作用量推出或尚待未来实验裁决的开放问题。

## 一、 全局约束无时间性与局域关系时钟（对应原笔记第一章第 1 节）

### 1.1 原始笔记直觉与易引发误解的表述
- **原始核心直觉**：时间不是独立于物质之外流淌的背景实体；宇宙总态满足全局静止约束，局域时间是“一个物理子系统相对于另一个内部时钟子系统状态变化”的度量参数；“穿越回过去”不是回到某个实体房间。
- **需修正的口号化风险**：直接宣称“过去在物理上不存在，因此闭合类时线（CTC）在逻辑上绝对不可能”，容易被相对论学者指出：经典爱因斯坦场方程本身在局部允许 Gödel 度规、Kerr 黑洞内视界区等含闭合类时线的数学解。排除时间倒流需要显式的**全局双曲拓扑/无环因果偏序公设**或**半经典真空极化反作用机制**。

### 1.2 现代理论物理的标准规范表述
在正则量子引力与受约束哈密顿系统中，微分同胚不变性要求总哈密顿约束湮灭物理态（$\hat{C}_{\mathrm{tot}}|\Psi\rangle = 0$，即“时间问题 / Problem of Time”）。可观测的动力学演化并非相对于外置背景参数 $t$ 发生，而是通过**视角中立的关系量子动力学（Perspective-Neutral Relational Quantum Dynamics）**涌现：选定非退化的内部物理时钟可观测量 $T$（经典区域满足 $\{T, C\} \neq 0$，量子区域采用协变时钟 POVM 与量子坐标映射），其余自由度 $A$ 相对于 $T$ 的关系演化完全由约束曲面上的规范不变条件关联唯一确定。当真实物理时钟存在能量有界性或折返点（$\{T, C\} = 0$）时，单一全局时钟失效，必须通过满足链式法则的**局域关系时钟图册（Local Relational Clock Atlas）**拼接演化。单向因果性由微观相互作用偏序的无环性（全局双曲性 / 时序保护机制）予以保证 `[PH]`。

### 1.3 数学核验 `[LF]`、主流文献 `[Lit]` 与开放边界 `[O]`
- **已核验数学定理 `[LF]`**：
  - `TRG_ModuleA_RelationalClock.relationalDeriv_reparam_invariant`：在约束流形 $C=0$ 上，关系导数 $\mathcal{D}_T(C, A) = \{A,C\}/\{T,C\}$ 对任意非零直移函数重标度 $C \mapsto N\cdot C$ 严格规范不变。
  - `TRG_ModuleA_RelationalClock.global_clock_turning_point_obstruction` & `relationalDeriv_chain_rule`：闭合谐振相空间在折返点 $p_1 = 0$ 处必然触发坐标钟退化 $\{q_1, C\} = 0$，但在重叠非退化域内双时钟切换严格满足链式过渡律。
- **主流文献对齐 `[Lit]`**：
  - D. N. Page & W. K. Wootters, *Evolution without evolution*, [Phys. Rev. D 27, 2885 (1983)](https://link.aps.org/doi/10.1103/PhysRevD.27.2885)。
  - P. A. Höhn, A. R. H. Smith & M. P. E. Lock, *The Trinity of Relational Quantum Dynamics*, [Phys. Rev. D 104, 066001 (2021) / arXiv:1912.00033](https://arxiv.org/abs/1912.00033)（严格证明 Dirac 关系可观测量、Page-Wootters 条件态与对称性约化海森堡绘景三者幺正等价，并解决非理想时钟与 Kuchař 传播子质疑）。
  - S. W. Hawking, *Chronology protection conjecture*, Phys. Rev. D 46, 603 (1992)（半经典发散阻止紧致生成 Cauchy 视界与时间机器形成）。
- **开放物理边界 `[O]`**：3+1 维完整广义相对论包含无穷多点态哈密顿约束 $\mathcal{H}(x)=0$ 与空间微分同胚约束 $\mathcal{H}_i(x)=0$（多指时间问题），从有限自由度关系时钟推广至场论级协变局域时钟图册仍属量子引力前沿开放课题。

## 二、 时空几何高刚度标度与非时序平均零能量条件（对应原笔记第一章第 2 节）

### 2.1 原始笔记直觉与易引发误解的表述
- **原始核心直觉**：时空度规具有极高的有效作用量耦合刚度（系数 $\frac{c^4}{8\pi G} \approx 4.82 \times 10^{42}\text{ N}$），绝非可随意揉捏的“橡皮泥”；依赖压缩空间实现超光速曲率驱动或可穿越虫洞在量子场论层面面临正能量量级壁垒与负能量量子涨落封锁。
- **需修正的口号化风险**：不宜将 $\frac{c^4}{8\pi G}$ 直接称为“空间的胡克弹性定律”（因为广义相对论没有预设背景参考流形来定义经典固体力学位移应变张量），而应准确表述为**爱因斯坦—希尔伯特作用量耦合刚度系数（Sakharov 诱导引力度规刚度）**与线性化引力波应变能量标度。

### 2.2 现代理论物理的标准规范表述
在爱因斯坦—希尔伯特作用量 $S_{\mathrm{EH}} = \frac{c^4}{16\pi G}\int R\sqrt{-g}\,d^4x$ 中，耦合前置因子 $K_{\mathrm{EH}} = \frac{c^4}{8\pi G}$ 给出了单位无量纲度规扰动应变 $h$ 在特征尺度 $L$ 上所需的特征能量标度 $E_{\mathrm{strain}} \sim K_{\mathrm{EH}} h^2 L$ `[D]`/`[LF]`。更深层地，宏观超光速曲率泡（如 Alcubierre 度规）与连接渐近平坦区域的可穿越虫洞均要求在类光测地线上发生散焦，从而违背零能量条件（NEC）。尽管量子场论（如 Casimir 效应）允许局域点态负能量密度，但弯曲时空量子场论中的**量子能量不等式（QEIs）**与**自洽非时序平均零能量条件（Self-Consistent Achronal ANEC）**对沿完整非时序类光测地线的积分 $\int_\gamma T_{\mu\nu} k^\mu k^\nu d\lambda \ge 0$ 施加了严格下界，从而在半经典自洽引力框架下排除了宏观可穿越虫洞与因果违背捷径。

### 2.3 数学核验 `[LF]`、主流文献 `[Lit]` 与开放边界 `[O]`
- **主流文献对齐 `[Lit]`**：
  - A. D. Sakharov, *Vacuum quantum fluctuations in curved space and the theory of gravitation*, Sov. Phys. Dokl. 12, 1040 (1968)（提出时空“度规弹性 metric elasticity of space”源于量子真空涨落）。
  - M. J. Pfenning & L. H. Ford, *The unphysical nature of "Warp Drive"*, Class. Quant. Grav. 14, 1743 (1997)（利用量子不等式证明曲率泡壁厚受普朗克尺度限制，所需负能量超过可观测宇宙总质能）。
  - N. Graham & K. D. Olum, *Achronal averaged null energy condition*, [Phys. Rev. D 76, 064001 (2007) / arXiv:0705.3193](https://arxiv.org/abs/0705.3193)（证明自洽非时序 ANEC 足以排除连接不同渐近平坦区的虫洞与闭合类时线）。

## 三、 局域微因果律上限与类空量子纠缠的运动学非局域关联（对应原笔记第二章）

### 3.1 原始笔记直觉与易引发误解的表述
- **原始核心直觉**：光速 $c$ 是空间中传递能量与可控因果信号的绝对上限；量子纠缠之所以违背经典局域实在论却不违背光速上限，是因为没有任何物理载体在空间中跑腿传信，而是不可分割的联合量子态的非信号关联。
- **需修正的口号化风险**：应避免使用“全局量子态在**当下（同一瞬间）**直接确立”这类依赖特定同时面的措辞——在狭义与广义相对论中，类空分离事件的先后次序依赖参考系切片。

### 3.2 现代理论物理的标准规范表述
相对论量子理论同时满足两条严格相容的公理：（1）**微因果律（Microcausality）**：任意两个类空分离区域的可观测量算符严格对易 $[\hat{\mathcal{O}}_A(x), \hat{\mathcal{O}}_B(y)] = 0$（当 $(x-y)^2 > 0$）；（2）**无信令定理（No-Signaling Theorem）**：对纠缠联合态 $\rho_{AB}$，远端 $A$ 施加任何迹保持完全正定局域量子操作（CPTP 映射）或选择任意测量基底，$B$ 端的约化密度算符 $\rho_B = \operatorname{Tr}_A(\rho_{AB})$ 严格保持不变。Bell 不等式破缺反映的是**联合态在希尔伯特张量积空间中的不可因子化运动学关联**，而非穿越三维空间的动力学信号传播，因此不需要优选时间切片，亦不存在参考系间的因果悖论。

## 四、 离散复相位稳相筛选 vs 非平衡旋度流不可势场化（对应原笔记第三章）

### 4.1 原始笔记直觉与易引发误解的表述
- **原始核心直觉**：（1）把任意远离平衡态的离散跃迁过程强行包装成平滑全局标量势函数或“适者生存”式事后归因，掩盖了真实的微观转移算子；（2）宏观平滑连续几何不是底层天然画布，而是微观离散路径通过费曼复数相位 $e^{iS/\hbar}$ 相消干涉筛选出的低频包络。
- **需修正的口号化风险**：在物理学界，“量子达尔文主义（Quantum Darwinism，Zurek 2003）”是一个特指“环境光子冗余拷贝系统指针态信息”的正向幺正退相干机制，并非生物学式的反向因果同义反复。因此批判对象应精确界定为**“目的论式的演化同义反复（Teleological Tautology）与破缺细致平衡系统的纯梯度标量势强行分解”**，以免与 Zurek 的环境退相干理论发生术语撞车。

### 4.2 现代理论物理的标准规范表述与数学定理 `[LF]`
1. **非平衡随机/离散网络的旋度概率流阻断**：当离散马尔可夫网络或非平衡动力学破缺细致平衡（稳态净概率流 $J_{\mathrm{ss}} \neq 0$）时，转移生成元必然分解为对称梯度势项与反对称无散**旋度通量项（Curl Flux）**，在数学上严格不存在单一全局标量势函数（J. Wang, L. Xu & E. Wang, *PNAS* **105**, 12271 (2008)）。
2. **Weyl 离散网格各向异性禁令与量子色散包络恢复 `[LF]`**：
   - 在无背景离散相互作用网格（如 $\mathbb{Z}^2$）上，经典最短路径度量（曼哈顿距离）在对角线 $(N,N)$ 处给出 $d_{\mathrm{graph}}^2 / d_{\mathrm{Euclid}}^2 = 4N^2 / (2N^2) \equiv 2$，对一切宏观尺度 $N \ge 1$ 恒有 **$100\%$ 各向异性误差**（Hermann Weyl 瓷砖反例，`TRG_ModuleG_SpacetimeEmergence.weyl_tile_anisotropy_no_go` `[LF]`）。
   - 反之，量子复相位振幅在对称图拉普拉斯算子 $(\Delta_J f)(x) = \sum_y J_{xy}(f(x)-f(y))$ 下的长波色散主项 $\omega_{\mathrm{principal}}(\mathbf{k}) = \sum_a J_a (\mathbf{k}\cdot \mathbf{v}_a)^2 = g^{ij}_{\mathrm{emerg}} k_i k_j$ **严格恢复连续 $SO(d)$ 旋转对称性与 $O(\ell^2)$ 宏观涌现逆度规**，晶格各向异性与洛伦兹破缺被压制至四阶残差 $O((k\ell)^4)$，自动避开 `GRB 090510` 对一阶奇次色散 $O(E/E_{\mathrm{Planck}})$ 的超普朗克观测封锁（`TRG_ModuleG_SpacetimeEmergence.symmetric_bond_cancels_first_order_error` & `quantum_dispersion_principal_rot_invariant` `[LF]`；Abdo et al., [Nature 462, 331 (2009)](https://pubmed.ncbi.nlm.nih.gov/19865083/)）。

## 五、 粒子拓扑守恒荷、操作性内禀时钟判据与非线性自耦合（对应原笔记第四章 & 第四波 Module I 新突破）

### 5.1 原始笔记直觉与关键物理辨析
- **原始核心直觉**：（1）$E=mc^2$ 只是总质能运动学账面折算，真实物质粒子受电荷、自旋、重子数/轻子数等离散量子数锁定，不能无条件化为纯辐射；（2）光子 $d\tau=0$，而不同质量物质粒子对应不同康普顿频率 $\omega_C = mc^2/\hbar$；（3）物质聚合通过完整能量动量张量 $T_{\mu\nu}$ 与自引力发生非线性反馈。
- **本轮必须澄清的核心物理陷阱（Wolf–Müller 康普顿钟之争）**：2010–2011 年《Nature》曾爆发著名的原子干涉仪“康普顿钟”论战（Müller, Peters & Chu vs. Wolf, Blanchet, Bordé, Reynaud, Salomon & Cohen-Tannoudji）。**单条世界线上的单一静止质量本征态 $|m\rangle$ 并不是一个可观测地以 $\omega_C = mc^2/\hbar$ 滴答走时的物理时钟！** 因为整体复相位 $e^{-imc^2\tau/\hbar}$ 只是全局 $U(1)$ 规范相位，在一切厄米可观测量双线性型 $\langle\psi|\hat{O}|\psi\rangle$ 中恒等抵消（“一只手拍不响，必须至少两个态拍频才能构成时钟”）。

### 5.2 第四波 Module I 严格形式化核验 `[LF]`：内禀相位成为可观测物理时钟的三大精确条件
我们在 `TRG_Wave4_ComptonGauge_RegularCoreDEC_QRFClock_PureInit.lean`（`TRG_ModuleI_ComptonGaugeVsOperationalClock`）中完整证明：
1. **单态单路径全局 $U(1)$ 规范不可观测性定理（`single_state_u1_projector_invariant` & `single_state_hermitian_expect_invariant` `[LF]`）**：对单一质量态沿单条世界线的全局单位模相位旋转 $|\psi\rangle \mapsto u|\psi\rangle$（$|u|^2=1$），纯态密度算符 $|\psi\rangle\langle\psi|$ 与任意厄米算符期望值 **100% 严格不变**。因此不能宣称“孤立单电子自身在单条轨迹上提供了可读取的康普顿节拍器”。
2. **单路径双质量/双能级拍频操作时钟定理（`two_state_beat_clock_depends_only_on_mass_diff` `[LF]`）**：在单条世界线上，当且仅当粒子处于**至少两个不同质量或内禀能级本征态的相干叠加**（例如原笔记第 4.2 节明确提到的**中微子质量本征态混合** $|\nu_\alpha\rangle = \sum_k U_{\alpha k}|m_k\rangle$，或复合原子/分子内禀能级 $m_{\mathrm{eff}} = m_0 + \hat{H}_{\mathrm{int}}/c^2$）时，非对角相干项严格以规范不变的**质量差/内能差拍频** $\Omega_{ab} = \frac{(m_a - m_b)c^2}{\hbar} = \frac{\Delta E_{\mathrm{int}}}{\hbar}$ 随固有时 $\tau$ 振荡，且共同基底静质量载波相位 $u_0$ 完全精确抵消！至于**单一质量本征态**的完整康普顿频率 $\omega_C = mc^2/\hbar$，则仅在**空间双路径干涉**（$\Delta\tau = \tau_1 - \tau_2 \neq 0$）或场论粒子数叠加态中才转化为可观测相对相位。
3. **引力时间膨胀纠缠的等效原理边界（`composite_clock_eep_and_rest_mass_invariance` `[LF]`）**：对于复合粒子质心处于不同引力势高度的空间叠加态（Pikovski, Zych, Costa & Brukner, [Nature Physics 11, 668 (2015) / arXiv:1311.1095](https://arxiv.org/abs/1311.1095)），内禀自由度与质心路径因固有时差 $\Delta\tau \neq 0$ 发生幺正纠缠，导致质心约化态干涉条纹可见度以特征时间 $\tau_C = \hbar/\Delta E_{\mathrm{int}}$ 衰减（仅取决于**内禀能量展宽 $\Delta E_{\mathrm{int}}$**，与总基底静质量 $m_0$ 严格无关 `[LF]`）。同时，在共同固有时的局域自由落体参考系中（$\Delta\tau = 0$），退相干缺陷恒等于 $0$ `[LF]`，完全契合爱因斯坦等效原理及 Bonder, Okon & Sudarsky（*Nature Physics* **12**, 2 (2016)）的物理澄清——这是**子系统幺正纠缠导致的约化态混合，绝非不可逆波函数真实坍缩**。

| 物理场景 | 世界线数目 | 质量/内能本征态数目 | 可观测规范不变相位 / 效应 | 数学与文献状态 |
| :--- | :---: | :---: | :--- | :--- |
| 单一基本粒子定态自由传播 | $1$ | $1$ | $0$（全局 $U(1)$ 相位不可观测，不构成时钟） | `Module I.1` `[LF]`；[Wolf et al. (2011)](https://arxiv.org/html/1102.2587v4) |
| 单一质量空间双臂物质波干涉 | $\ge 2$ | $1$ | $-\frac{mc^2}{\hbar}(\tau_1 - \tau_2) \pmod{2\pi}$ | `Module B` `[LF]`；COW / 原子干涉实验 |
| 单路径风味/内禀能级叠加（中微子、原子钟） | $1$ | $\ge 2$ | $-\frac{(m_a - m_b)c^2}{\hbar}\tau = -\frac{\Delta E_{\mathrm{int}}}{\hbar}\tau$ | `Module I.2` `[LF]`；[PRX Quantum 2, 040333 (2021)](https://link.aps.org/doi/10.1103/PRXQuantum.2.040333) |
| 复合粒子空间高度叠加 + 内禀热/能级展宽 | $\ge 2$ | $\ge 2$ | 质心约化纯度亏损 $\propto 1 - |\langle\chi_2|\chi_1\rangle|^2$（$\tau_C = \hbar/\Delta E_{\mathrm{int}}$） | `Modules C & I.3` `[LF]`；[Pikovski et al. (2015)](https://arxiv.org/abs/1311.1095) |

## 六、 广义相对论与量子力学的接口冲突、量子时钟参考系与正则核心 DEC 破局（对应原笔记第五章 & 第四波 Modules J–K 新突破）

### 6.1 质量叠加态下的“无单一背景时间”精确数学化：量子时钟参考系（Module K `[LF]`）
- **原笔记第五章核心论断**：量子力学依赖统一背景时间对齐相位，广义相对论依赖单一光滑经典度规；一旦引力源本身处于量子叠加态，局部度规与时间流速本身陷入不定叠加态，拆掉了统一外置节拍器。
- **主流前沿精确对应 `[Lit]`**：这正是 Lucien Hardy 的**不定因果结构（Indefinite Causal Structure）**（[arXiv:quant-ph/0701019](https://arxiv.org/abs/quant-ph/0701019)）以及维也纳学派 Esteban Castro-Ruiz, Flaminia Giacomini, Alessio Belenchia & Časlav Brukner 在《Nature Communications》发表的**引力体系量子时钟参考系理论**（*Quantum clocks and the temporal localisability of events in the presence of gravitating quantum systems*, [Nat. Commun. 11, 2672 (2020) / arXiv:1908.10165](https://arxiv.org/abs/1908.10165)）。
- **第四波 Module K 严格形式化核验 `[LF]`**：
  - 在 `TRG_ModuleK_QuantumClockFrameIndefiniteTime` 中，我们构建了无需任何外置背景时间的全局物理约束态 $\hat{C}|\Psi\rangle = 0$（`timeless_constraint_annihilates_support`），其中时钟 $A$ 的两个能量本征态对时钟 $B$ 产生不同的引力红移倍率：
  - 当以时钟 $A$ 的尖锐读数 $t_A \ge 1$ 为参考系时，时钟 $B$ 的固有时同时处于 $t_B = t_A$ 与 $t_B = 2t_A$ 的相干量子叠加（`clockA_frame_induces_superposed_clockB_proper_time` `[LF]`）；
  - 反之，对发生在时钟 $B$ 尖锐固有时 $t_B^* = 2k$ 的局域系统事件，切换到**时钟 $B$ 的量子参考系**后，受控系统 $S$ 严格恢复单一确定的局域演化步数 $s = 2k$，而时钟 $A$ 的读数反过来在 $t_A = 2k$ 与 $t_A = k$ 之间发生时间非局域化（`clockB_frame_restores_sharp_system_event_and_delocalizes_clockA` `[LF]`）。这证明：**即便全局经典度规与绝对时间彻底失效，相对于每一个物理量子时钟的局域量子演化依然严格协变且自洽。**

### 6.2 引力—量子耦合的实验排除线与两条唯一存活走廊
结合第三波 Module D 三架构定理 `[LF]` 与当代实验观测 `[Lit/Exp]`：
1. **已排除路线**：
   - 无坍缩确定性期望值半经典引力 $G_{\mu\nu} = \frac{8\pi G}{c^4}\langle\psi|\hat{T}_{\mu\nu}|\psi\rangle$（架构 B 确定性版）：被 Page & Geilker（*PRL* **47**, 979 (1981)）实验证伪，且存在鬼分支引力抵消 `[LF]`；
   - 纯态分支确定性非线性反馈（架构 A）：被 Gisin（1990）/ Polchinski（*PRL* **66**, 397 (1991)）及我们的 `Module D` Bell 态信令定理（$\Delta\langle\sigma_x\rangle = 24/25 \neq 0$ `[LF]`）证明违背相对论无信令原则；
   - 无参数版 Diósi–Penrose 引力自发坍缩模型：已被 Gran Sasso 地下锗探测器辐射实验直接排除（S. Donadi et al., *Underground test of gravity-related wave function collapse*, [Nature Physics 17, 74 (2021) / arXiv:2111.13490](https://arxiv.org/abs/2111.13490)）。
2. **两条仍在竞争的合法理论走廊 `[O]`**：
   - **走廊 I（架构 C：受控量子几何叠加）**：几何自由度本身参与受约束量子纠缠，同时保持 100% 无信令与 100% 单分支自治（`archC_strict_no_signaling` & `archC_branch_autonomous_0` `[LF]`），待桌面引力纠缠实验（Bose–Marletto–Vedral, *PRL* **119**, 240401/240402 (2017)）检验；
   - **走廊 II（Oppenheim 后量子随机经典引力）**：保留经典度规，但在度规与量子物质间引入满足完全正定迹保持（CPTP）的**基本随机耦合与引力扩散噪声**，利用随机性逃逸无信令禁令（J. Oppenheim, *A Postquantum Theory of Classical Gravity?*, [Phys. Rev. X 13, 041040 (2023)](https://link.aps.org/doi/10.1103/PhysRevX.13.041040)），待引力诱导退相干率与反常扩散实验联立裁决。

### 6.3 第四波 Module J 全新数学突破：彻底查明 Hayward 正则黑洞外部 DEC 破缺根源并构造全局 WEC+NEC+DEC 解
在第三波 `Module F` 中，我们发现著名的 Hayward 正则核心度规虽然消除了中心奇点并全域满足 WEC 与 NEC，却在外部区域 $r > 2\ell$ 违背了**主导能量条件（DEC，出现 $p_t > \rho$ 的超光速有效切向应力）**。本轮我们结合 Hideki Maeda 对正则黑洞能量条件的系统分类研究（[JHEP 11 (2022) 108 / arXiv:2107.04791](https://arxiv.org/abs/2107.04791)），在 `TRG_ModuleJ_RegularCoreDECClassification` 中推导出**单位直移球对称正则几何的普遍能量条件微分判据**并给出了精确修复解：

1. **普遍单位直移 Bianchi 能量条件微分恒等式（`unit_lapse_bianchi_energy_identities` & `unit_lapse_NEC_DEC_iff` `[LF]`）**：
   对任意满足 $g_{tt}g_{rr} = -1$（即 $F(r) = 1 - \frac{2Gm(r)}{c^2 r}$，径向状态方程恒为 $p_r = -\rho$）的静态球对称正则度规，径向 Bianchi 守恒 $\nabla_\mu G^\mu{}_r = 0$ 唯一锁定切向压强 $p_t(r) = -\rho(r) - \frac{r}{2}\rho'(r)$，从而对一切 $r > 0$ 严格成立：
   $$\rho(r) + p_t(r) = -\frac{r}{2}\rho'(r) \ge 0 \iff \rho'(r) \le 0 \quad (\text{切向 NEC}),$$
   $$\rho(r) - p_t(r) = \frac{1}{2r^3}\frac{d}{dr}\Big(r^4\rho(r)\Big) \ge 0 \iff \frac{d}{dr}\Big(r^4\rho(r)\Big) \ge 0 \quad (\text{切向 DEC}).$$
2. **快衰减尾巴必破 DEC 的禁令定理（`hayward_r5_tail_breaks_DEC_iff` & `fast_decay_net_r4rho_drop_negative` `[LF]`）**：
   若中心具有非零有限饱和密度 $\rho(0) > 0$，且远场密度以**快于 $r^{-4}$** 的速率衰减（$\lim_{r\to\infty} r^4\rho(r) = 0$，例如 Hayward 与 Bardeen 度规的 $\rho \propto r^{-5}$，或指数衰减的 Dymnikova 度规），则非负函数 $r^4\rho(r)$ 从 $r=0$ 处的 $0$ 先升至正值再降回 $0$，在外部必然存在导数严格为负的区域 $(r^4\rho)' < 0$，从而**在数学上不可避免地违背 DEC**（对 Hayward 恰好给出 $4(r^2+\ell^2)-5r^2 = 4\ell^2 - r^2 < 0 \iff r > 2\ell$ `[LF]`）。
3. **临界 $r^{-4}$ 离散饱和密度全局 WEC + NEC + DEC 构造解（`critical_r4_saturation_global_WEC_NEC_DEC_and_core_SEC` `[LF]`）**：
   取中心偶次幂 $C^\infty$ 光滑饱和密度分布：
   $$\rho_{\mathrm{sat}}(r) = \frac{\rho_0 \ell^4}{(r^2 + \ell^2)^2}, \qquad \rho_0 = \frac{c^4 r_s}{2\pi^2 G \ell^3} \quad \left(\text{总 ADM 质量严格收敛于 } M = \frac{c^2 r_s}{2G}\right),$$
   对应封闭解析度规函数：
   $$F_{\mathrm{sat}}(r) = 1 - \frac{2 r_s}{\pi r}\left[\arctan\!\left(\frac{r}{\ell}\right) - \frac{\ell r}{r^2 + \ell^2}\right] = \begin{cases} 1 - \dfrac{4 r_s}{3\pi\ell^3}r^2 + \dfrac{8 r_s}{5\pi\ell^5}r^4 + O(r^6), & r \to 0, \\[8pt] 1 - \dfrac{r_s}{r} + \dfrac{4\ell r_s}{\pi r^2} + O(r^{-4}), & r \to \infty. \end{cases}$$
   我们已在 Lean 4 中无条件证明该有效源在**全域 $r \in [0,\infty)$ 上**：
   - **全域满足 WEC**：$\rho_{\mathrm{sat}}(r) > 0$；
   - **全域满足 NEC**：$\rho_{\mathrm{sat}}(r) + p_r(r) = 0$，且 $\rho_{\mathrm{sat}}(r) + p_t(r) = \frac{2\rho_0\ell^4 r^2}{(r^2+\ell^2)^3} \ge 0$；
   - **全域严格满足 DEC（彻底消除外部超光速切向应力！）**：$\rho_{\mathrm{sat}}(r) - p_t(r) = \frac{2\rho_0\ell^6}{(r^2+\ell^2)^3} > 0$，且 $|p_t(r)| \le \rho_{\mathrm{sat}}(r)$ 处处成立；
   - **精确局域于核心内部的 SEC 破缺**：$\rho_{\mathrm{sat}}(r) + p_r(r) + 2p_t(r) = \frac{2\rho_0\ell^4(r^2-\ell^2)}{(r^2+\ell^2)^3} < 0 \iff r < \ell$（仅在离散饱和核 $r < \ell$ 内提供类 de Sitter 排斥防坍缩，中心 Kretschmann 曲率有限 $\mathcal{K}(0) = \frac{128 r_s^2}{3\pi^2 \ell^6} < \infty$）。
4. **诚实保留的下一层物理检验边界 `[O]`**：
   - 若要求外部没有 $O(\ell r_s / r^2)$ 渐近幂律尾（尽管当 $\ell \sim \ell_{\mathrm{Planck}}$ 时对恒星级黑洞 $\ell/r_s \sim 10^{-38}$ 远低于一切观测上限），则必须放弃退化的单函数假定 $g_{tt}g_{rr} = -1$，引入独立的红移势函数使过渡层 $\rho + p_r > 0$；
   - 此外，由 `regular_center_trapped_region_dual_horizon_crossing` `[LF]` 可知，任何满足 $F(0)>0$、内部存在陷俘区 $F(r_{\mathrm{trap}})<0$ 且外部渐近平坦 $F(r_{\mathrm{ext}})>0$ 的连续静态度规，必然同时穿过**外事件视界 $r_+$ 与内 Cauchy 视界 $r_-$**。内 Cauchy 视界在动态微扰下是否遭受质量暴胀不稳定性（Mass-Inflation Instability，见 Carballo-Rubio, Di Filippo, Liberati, Pacilio & Visser, *JHEP* **05** (2021) 132 及 *Phys. Rev. D* (2026)），仍是所有正则黑洞模型尚未最终闭合的动力学核心考题 `[O]`。

## 七、 关于跨学科数学直觉边界的学术表达建议（对应原笔记第六章）

原笔记第六章提出将“离散状态耦合与复相位相消”的思考方式迁移用于纯数学难题（如考拉兹猜想与霍奇猜想）的形式化探索。在对外学术发布与论文撰写中，建议严格遵循**领域解耦原则**：
1. **方法论启发可以坦诚保留，证明链条必须物理与纯数彻底分仓**：物理学中的费曼路径求和或统计力学配分函数，历史上确实多次启发过数论与代数几何工具（如 Witten 的超对称量子力学启发 Morse 理论、镜像对称启发计数几何）；但纯数学定理的有效性仅取决于零公理内核逻辑，而物理假说的真伪仅取决于可证伪实验与观测。
2. **标准学术修辞准则**：用**“受约束关系动力学”“平稳相位长波色散包络”“单位直移各向异性流体有效状态方程”“假设与证伪边界”**替代一切绝对化断语（如“拆穿”“死穴”“彻底焊死”），即可让物理学同行直接聚焦于其中真正严密、有价值的数学结构与物理问题本身。
