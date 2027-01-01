# TRG 第五波纯数学缺口闭合与实验裁决可观测量形式化总账本：命题—Lean 4 语义 1:1 对齐审计报告（Modules I–T）

## 一、 总库编译与零公理内核审计摘要

- **形式化总库文件名**：`TRG_Wave5_CompleteMathAndExperimentalClosure_ModulesItoT_PureInit.lean`
- **代码规模与哈希指纹**：`5,895` 行，`258,317` 字节，SHA-256 `6de4f49103471d89e562623f6d5f33645561660ab977c9dbc240decf181347c9`
- **命名空间覆盖**：`12` 个命名空间（`Modules I–T`，衔接第三波 `Modules A–H` 的 `7,478` 行、`480` 定理，累计构成 `20` 个命名空间、`13,373` 行、`805` 条纯内核定理的完整 TRG 形式化体系）
- **定理统计与公理终审**：共 `325` 条定理（`282` 条公开定理 + `43` 条私有引理）；11 项禁词（`import`、`axiom`、`sorry`、`admit`、`native_decide`、`unsafe`、`implemented_by`、`extern`、`partial`、`set_option`、`noncomputable`）全文件大小写不敏感子串扫描 **`0` 命中**；官方 `Lean v4.37.1` 单线程 `-DwarningAsError=true -j 1` 从第 1 行单遍编译 `42.49s` 零错零警告通过；**`282/282` 条公开定理 100% 通过多行 `#print axioms` 核查**（其中 `4` 条完全零公理，其余仅依赖 Lean 标准内核公理 `{propext, Classical.choice, Quot.sound}`，`0` 自定义公理）。
- **反“自然语言—代码脱节”纪律（针对 `arXiv:2610.08144` 审计标准）**：每一条物理/数学命题在下方均列出对应的精确 Lean 定理标识符、无删减的形式化数学命题含义，以及数学证明终止处与真实物理实验/连续统场论之间的诚实边界。

## 二、 四大纯数学缺口攻坚与闭合对账表（Modules M–P）

### 2.1 缺口一：无背景离散关系变分作用量导出引力—物质场方程（`TRG_ModuleM_DiscreteVariationalAction`，`43` 公开定理）

在有限对称关系图 $(V, E)$ 上定义总耦合作用量 $S_{\mathrm{TRG}}[J, \psi] = \frac{K_{\mathrm{EH}}}{2}\sum_{x,y}(J_{xy}-J_0)^2 + \frac{1}{4}\sum_{x,y}J_{xy}(\psi_x-\psi_y)^2 - \sum_x \rho_x \psi_x$：

| 自然语言数学/物理命题 | 精确 Lean 4 定理名称 | 代码实际证明的精确形式化陈述（1:1 语义一致） | 诚实保留的连续统/物理边界 |
| :--- | :--- | :--- | :--- |
| 离散作用量三次精确泰勒变分解 | `actionTRG_taylor_decomposition` | 对任意对称耦合矩阵 $J$ 与任意微扰 $(\delta J, \delta\psi)$，$S_{\mathrm{TRG}}(J+\varepsilon\delta J,\psi+\varepsilon\delta\psi) - S_{\mathrm{TRG}}(J,\psi) = \varepsilon\,\delta S_1 + \varepsilon^2\,\delta S_2 + \varepsilon^3\,\delta S_3$ 恒等成立（无截断余项） | 离散标量键模型；尚未包含旋量、规范场与高阶 Regge 亏角曲率平方项 |
| 变分应力—能量张量严格定义 | `stressEnergy_eq_neg_bond_response_matter` | $S_{\mathrm{matter}}(J+\varepsilon\delta J,\psi) - S_{\mathrm{matter}}(J,\psi) = -\varepsilon\sum_{x,y} T_{xy}[\psi]\,\delta J_{xy}$，其中 $T_{xy}[\psi] = -\frac{1}{4}(\psi_x-\psi_y)^2$ | 由变分导数直接导出，替代了此前手写输入的应力源 |
| 弯曲图物质场 Euler-Lagrange 充要律 | `matter_variation_zero_iff_poisson` | $(\forall \delta\psi,\ \delta S_1(0,\delta\psi)=0) \iff (\forall x,\ (\Delta_J\psi)_x = \rho_x)$ | 离散有限图上的无时间椭圆/泊松型关系场方程 |
| 离散引力键响应 Euler-Lagrange 充要律 | `bond_variation_zero_iff_einstein_bond` | 对称 $J$ 下，$(\forall \text{对称 }\delta J,\ \delta S_1(\delta J,0)=0) \iff (\forall x,y,\ K_{\mathrm{EH}}(J_{xy}-J_0) = T_{xy}[\psi])$ | 键弹性自洽响应；非微扰四维黎曼张量动力学仍待连续极限建立 |
| Noether 平移对称与全局 Bianchi 可积锁 | `actionKin_shift_invariant`、`laplacian_global_conservation`、`poisson_implies_source_conservation` | $S_{\mathrm{kin}}(J,\psi+c\mathbf{1}) = S_{\mathrm{kin}}(J,\psi)$；对称 $J$ 下恒有 $\sum_x (\Delta_J\psi)_x = 0$，故 $(\Delta_J\psi)_x = \rho_x \implies \sum_x \rho_x = 0$ | 闭合有限图上的精确离散散度守恒恒等式 |
| 引力与物质对角 Hessian 严格正定稳定性 | `grav_hessian_pos_of_nonzero`、`matter_hessian_pos_of_active_diff` | 当 $K_{\mathrm{EH}} > 0$ 且存在 $\delta J_{xy}\neq 0$ 时 $\delta^2 S_{\mathrm{grav}} > 0$；当 $J_{xy}>0$ 且 $\delta\psi_x\neq\delta\psi_y$ 时 $\delta^2 S_{\mathrm{matter}} > 0$ | 对角块严格正定；混合交叉项 $(\delta J,\delta\psi)$ 的不定鞍点谱未在此展开 |
| 三维六邻域星型弱场牛顿—泊松约化 | `weakField_3d_star_poisson_reduction`、`weakField_3d_star_einstein_poisson` | 在 $J = J_0(1-2\Phi)$ 弱场标量模下，耦合拉普拉斯精确约化为 $-2J_0\Delta_{\mathrm{3D}}\Phi$，导出 $\Delta_{\mathrm{3D}}\Phi = \frac{\rho}{2 K_{\mathrm{EH}} J_0}$ | 有效引力常数 $\propto (K_{\mathrm{EH}}J_0)^{-1}$ 的具体数值需由实验标定 $G$ |

### 2.2 缺口二：正则黑洞内 Cauchy 视界蓝移失稳与简并内视界（$\kappa_-=0$）稳定化定理（`TRG_ModuleN_CauchyHorizonStability`，`54` 公开定理）

**内核形式化捕获的关键代数洞见**：若内视界 $r_-$ 取**偶次重根** $(r-r_-)^2$，则度规函数 $F(r)$ 在 $r_-$ 两侧保持同号，无法在不引入额外视界的前提下从核心 $F>0$ 穿入黑洞陷俘区 $F<0$。因此要在保持中心正则 $F(0)=1, F'(0)=0$、单外事件视界 $F(r_+)=0$（$\kappa_+>0$）的同时令内视界表面引力严格归零（$\kappa_- = 0$），内视界重数**必须为 $\ge 3$ 的奇数阶（如三次重根 $(r-r_-)^3$）**！

| 自然语言数学/物理命题 | 精确 Lean 4 定理名称 | 代码实际证明的精确形式化陈述（1:1 语义一致） | 诚实保留的连续统/物理边界 |
| :--- | :--- | :--- | :--- |
| 单根内视界正表面引力与指数蓝移无界发散 | `theorem_N1_simple_root_blueshift_blowup` | 对 $F(r)=(r-r_-)(r-r_+)Q(r)$（$r_-<r_+, Q(r_\pm)>0$），严格有 $\kappa_- = -\frac{1}{2}F'(r_-) > 0$；离散蓝移递推 $E_{n+1}=(1+\kappa_-\Delta v)E_n$ 满足 $\forall M\in\mathbb{Q},\ \exists n\in\mathbb{N},\ E_n > M$ | 解释了非简并正则黑洞为何遭受线性质量暴胀触发 |
| 三次简并内视界（$\kappa_-=0$）正则核心显式有理解 | `theorem_N2_degenerate_regular_core_witness` | 构造 $F_{\mathrm{deg}}(r) = \frac{(r-1)^3(r-2)}{r^4+r^3+10r^2-7r+2}$：全域分母 $\ge \frac{31}{40}>0$；中心正则 $F(0)=1,F'(0)=0,F''(0)=-1$；渐近平坦 $\lim_{r\to\infty}F(r)=1$；在 $[0,1)$ 与 $(2,\infty)$ 上 $F>0$，在 $(1,2)$ 上 $F<0$；内视界 $F(1)=F'(1)=F''(1)=0$（$\kappa_-=0$，指数蓝移因子恒为 $1$），外视界 $F(2)=0, F'(2)=\frac{1}{52}>0$（$\kappa_+=\frac{1}{104}>0$） | 消除了指数级蓝移放大，但幂律尾微扰的完整非线性爱因斯坦反作用仍属开放 PDE 问题 |
| 简并内视界解的全局 WEC 与远场 DEC 诚实审计 | `theorem_N3_energy_condition_audit` | 有效密度 $8\pi\rho(r) = q_\rho(r)/D_{\mathrm{deg}}(r)^2$ 分子 $q_\rho(r)\ge 6>0$，故**全域 $r\ge 0$ 严格满足 WEC（$\rho>0$）** 且径向 NEC 饱和；切向 DEC 在内视界 $r=1$ 与外视界 $r=2$ 处均严格成立，但在远场 $r=10$ 处严格破缺（$8\pi(\rho-p_t)(10) < 0$） | 毫不隐瞒简并内视界与远场切向 DEC 之间的张力，为非单位直移度规 $g_{tt}g_{rr}\neq -1$ 提供精确改进路标 |

### 2.3 缺口三：有限因果菱形体边全息约化与黑洞面积熵及对数修正律（`TRG_ModuleO_CausalDiamondEntropy`，`41` 公开定理）

正面接轨 Chandrasekaran（`arXiv:2611.34924`，2026 年 11—12 月）的因果菱形有限维希尔伯特空间思想：

| 自然语言数学/物理命题 | 精确 Lean 4 定理名称 | 代码实际证明的精确形式化陈述（1:1 语义一致） | 诚实保留的连续统/物理边界 |
| :--- | :--- | :--- | :--- |
| $1+3$ 维离散因果菱形体事件数 $O(N^4)$ 与二维角边界 $4N^2+2$ 精确闭式 | `octaShell_eq_cornerArea`、`spatialBall_closed_form`、`diamondVolume_closed_form`、`volume_to_area_quadratic_lower_bound` | 证明二维八面体角壳层顶点数 $A_{\mathrm{corner}}(N)=4N^2+2$（$N\ge 1$），三维腰球 $3B_3(N)=4N^3+6N^2+8N+3$，四维菱形体事件数 $3V_4(N)=2N^4+4N^3+10N^2+8N+3$，且 $6V_4(N) > N^2 A_{\mathrm{corner}}(N)$ | 离散 $\ell^1$ 晶格几何计数与连续球面积相差 $O(1)$ 几何因子 |
| 零方向关系演化约束 + 径向高斯律的体—角边界双射定理 | `physical_state_corner_bijection`、`bitEntropy_eq_cornerArea`、`area_law_strictly_below_volume_laws` | 证明受约束物理态空间 `PhysState` 与角边界无约束自由度 `Fin A -> Fin d` 存在严格双向互逆双射；物理希尔伯特空间有限维 $\dim = d^{A_{\mathrm{corner}}(N)} > 0$（零公理定理），比特熵严格等于角面积 $A_{\mathrm{corner}}(N) \ll V_4(N)$ | 假设体内部满足确定性可逆零步演化与代数高斯通量锁；非可逆体辐射散射通道未纳入 |
| Bekenstein–Hawking $1/4$ 系数匹配与全局零荷扇区对数熵亏损双侧界 | `bekenstein_hawking_quarter_match`、`central_bino_two_sided_bounds`、`neutral_sector_log_deficit_bounds` | 基元角面积 $\Delta A = 4\ell_P^2 s_{\mathrm{bit}}$ 时 $S_{\mathrm{BH}} = A/(4\ell_P^2)$ 精确匹配；施加全局零荷守恒（$2M$ 自旋总和为 $0$）后，扇区维数 $\binom{2M}{M}$ 对一切 $M\ge 1$ 严格满足 $\frac{4^M}{2M+1} \le \binom{2M}{M} < 4^M$，导出 $\log_2\dim = 2M - \Delta_{\log}$ 且 $0 < \Delta_{\log} \le \lfloor\log_2(2M)\rfloor + 1$ | 证明了 $U(1)$ 零荷守恒必然产生 $-\Theta(\log A)$ 对数熵亏损；连续引力子自旋-2 边缘模的精确对数系数（如 Sen 系数）需连续场论一圈行列式计算 |

### 2.4 缺口四：多指局域约束狄拉克闭合、量子反常坍缩与多时钟切片路径无关定理（`TRG_ModuleP_MultiClockConstraintAlgebra`，`36` 公开定理）

| 自然语言数学/物理命题 | 精确 Lean 4 定理名称 | 代码实际证明的精确形式化陈述（1:1 语义一致） | 诚实保留的连续统/物理边界 |
| :--- | :--- | :--- | :--- |
| 量子中心反常（Schwinger 项）物理态空间坍缩禁令 | `theoremP1_anomaly_collapse_state_eigenvalue`、`theoremP1_anomaly_collapse_scalar_commutator`、`theoremP1_finite_dim_scalar_schwinger_trace_obstruction` | 任意维数 $n$ 下，若 $[C_1,C_2]\psi = \alpha\psi$（或 $[C_1,C_2]=\alpha I_n$）且 $\alpha\neq 0$，则联合核 $\ker C_1 \cap \ker C_2 = \{0\}$（无任何非零物理无时间态）；同时由迹恒等式 $\operatorname{Tr}[C_1,C_2]=0$ 证得有限维矩阵不存在非零全局标量中心项，并给出二维无迹反常坍缩实例 | 无穷维无界算符与分布 $\delta'(x-y)$ 反常需在连续统 Fock 空间重整化中单独检验 |
| 第一类狄拉克约束闭合与非平凡双区域无时间态存在性 | `theoremP2_first_class_gauge_step_preserves_ker2`、`theoremP2_witness_4d_nontrivial_physical_state` | 若 $[C_1,C_2] = F_1 C_1 + F_2 C_2$，则无穷小规范步 $(I+\varepsilon C_1)$ 在联合核上严格保持 $\ker C_2$；并构造显式四维双区域对易约束 $C_{\mathrm{left}}, C_{\mathrm{right}} \neq 0$ 的非零无时间物理态 $\psi_{\mathrm{phys}}=(1,1,1,1)\neq 0$ | 广义相对论连续 ADM 超曲面形变代数含度规依赖结构函数，超越常数/矩阵理想有限维模型 |
| 多指时间切片演化路径无关充要条件与曲率同伦缺陷 | `theoremP3_holonomy_eq_commutator`、`theoremP3_path_independence_iff_commute`、`theoremP3_witness_noncommuting_holonomy_defect` | 严格证得“先推区域 1 时钟再推区域 2 时钟”与“先推区域 2 再推区域 1”之差恒等于对易子 $[U_1,U_2]\psi_0$；对一切初态切片路径无关 $\iff [U_1,U_2]=0$，并在非对易见证上算出精确同伦缺陷分量 $=2\neq 0$ | 精确刻画了离散多指关系时钟的可积性条件 |

## 三、 三大实验裁决域的精确数学可观测量与证伪判据对账表（Modules Q–S）

### 3.1 实验域一：量子几何（BMV 引力纠缠实验）vs 后量子随机经典引力（Oppenheim 扩散—退相干不等式）（`TRG_ModuleQ_GravityQuantumExperimentalReferee`，`31` 公开定理）

| 自然语言实验判别命题 | 精确 Lean 4 定理名称 | 代码实际证明的精确形式化陈述（1:1 语义一致） | 必须由物理实验输入的数据 |
| :--- | :--- | :--- | :--- |
| 一切经典引力 / LOCC 随机混合通道的 PPT 非负定理 | `quadExpect4_subTransposeB_locc_nonneg` | 对任意非负权重经典随机混合系综 $\rho_{\mathrm{LOCC}} = \sum_k p_k (|\alpha_k\rangle\langle\alpha_k|\otimes|\beta_k\rangle\langle\beta_k|)$ 及任意四维复有理测试态 $|w\rangle$，其 B 子系统转置二次型期望值恒满足 $\langle w|\rho_{\mathrm{LOCC}}^{T_B}|w\rangle \ge 0$ | 无需实验输入（纯数学普适禁令） |
| 架构 C 量子引力相位门在整个非平凡有理单位圆上普遍破坏 PPT 并产生纠缠 | `bmv_universal_ppt_violation`、`bmv_falsifies_all_locc_classical_gravity` | 对一切满足 $c^2+s^2=1$ 且 $(c,s)\neq(1,0)$ 的非零引力演化相位 $e^{i\phi}=c+is$，均存在显式见证态 $|w\rangle$ 使 $\langle w|\rho_{\mathrm{BMV}}(c,s)^{T_B}|w\rangle < 0$；故实验室一旦测得该负值，数学上 **100% 证伪一切经典/随机度规引力模型** | 桌面双微粒物质波引力纠缠（BMV）实验测得的双量子比特层析密度矩阵 $\rho_{\mathrm{exp}}$ |
| Oppenheim 随机经典引力基本退相干—动量扩散乘积下界与双向实验夹杀推论 | `oppenheim_decoherence_diffusion_tradeoff`、`oppenheim_jump_cauchy_schwarz`、`oppenheim_experimental_squeeze_rules_out_classical_gravity` | 严格证得一般跳跃通道 Cauchy–Schwarz 界及 $4 D_p \lambda_{\mathrm{dec}} \ge (\Delta F)^2$；若物质波干涉实验测得退相干上限 $\lambda_{\mathrm{dec}}\le\lambda_{\max}$，且精密力学测得反常动量扩散加热上限 $D_p\le D_{\max}$ 满足 $4 D_{\max}\lambda_{\max} < (\Delta F)^2$，则推导为 `False`（随机经典引力被实验淘汰） | 物质波相干时间上限 $\lambda_{\max}$ 与精密加速度计/光力学扩散噪声上限 $D_{\max}$ |

### 3.2 实验域二：离散色散天体飞行时间延迟（`GRB 090510` / `GW170817`）与双能级量子钟红移普适性检验（`TRG_ModuleR_AstrophysicalAndClockObservables`，`32` 公开定理）

| 自然语言实验判别命题 | 精确 Lean 4 定理名称 | 代码实际证明的精确形式化陈述（1:1 语义一致） | 必须由物理实验输入的数据 |
| :--- | :--- | :--- | :--- |
| 离散键空间反演对称性消去一阶奇次色散并使二次色散通过 `GRB 090510` 检验 | `r1_parity_cancels_c3`、`r1_grb090510_linear_violates_fermi`、`r1_grb090510_quadratic_survival_ratio`、`r1_grb090510_quadratic_beats_fermi_bound` | 反向配对对称晶格严格满足 $c_3 = 0$；在 $E/E_{\mathrm{Planck}}=10^{-17}$ 处，$O(1)$ 线性色散（$n=1$）违背 Fermi-LAT 下界 $1.2 E_{\mathrm{Planck}}$，而 TRG 偶次色散（$n=2$）飞行时间延迟比线性模型小 $\frac{3}{2}\times 10^{-17} < 10^{-16}$，严格低于观测上限 | 未来更高能伽马暴光子到达时间差对二阶能标 $E_{\mathrm{QG},2}$（及离散步长 $\ell$）的实测约束 |
| `GW170817` 引力波—电磁波双度规耦合锁 | `r2_gw170817_coupling_bound`、`r2_universal_metric_cone_lock_iff` | 观测界 $-3\times 10^{-15}\le \Delta c/c \le 7\times 10^{-16}$ 迫使 $|\alpha_{\mathrm{GW}}-\alpha_{\mathrm{EM}}|/\alpha_{\mathrm{EM}} \le 6\times 10^{-15}$；对一切微观键权重配置恒有度规光锥一致 $\iff \alpha_{\mathrm{GW}}=\alpha_{\mathrm{EM}}$ | 多信使引力波与伽马暴联合到达时间测量 |
| 单态原子干涉仪对内能红移反常的盲区 vs 双能级量子钟对 $\alpha_{\mathrm{UGR}}$ 的唯一提取 | `r3_ai_blind_to_beta_int`、`r3_clock_beat_phase_closed_form`、`r3_ugr_residual_zero_iff` | 证明基态单能级原子干涉仪相位差对内禀激发态引力反常系数 $\beta_{\mathrm{int}}$ 的变化率恒等于 $0$；而双能级量子钟拍频与自由落体加速度联立残差恒为 $-\frac{\Delta E_{\mathrm{int}}}{\hbar}(\beta_{\mathrm{int}}-\beta_0)\frac{g\Delta h}{c^2}T$，其为零 $\iff \beta_{\mathrm{int}}=\beta_0$ | 高精度光晶格原子钟与长基线量子时钟干涉仪对 $\alpha_{\mathrm{UGR}}=\beta_{\mathrm{int}}-\beta_0$ 的实测值 |

### 3.3 实验域三：强引力场黑洞光子球与事件视界望远镜（EHT）阴影偏移定律（`TRG_ModuleS_BlackHoleObservablesAndFidelity`，`23` 公开定理）

**内核形式化捕获的三处手算系数精确修正**：在编写 `Module S` 形式化证明时，Lean 4 内核严格纠偏了三处常见手算近似误差，确保代码与精确代数恒等式 100% 一致：
1. 经典 Schwarzschild 类光有效势在光子球 $r_{\mathrm{ph}}=\frac{3}{2}r_s$ 处的二阶导数精确值为 **$-\frac{32}{81 r_s^4} < 0$**（而非粗略手算的 $-8/(81 r_s^4)$）；
2. TRG 全局满足 DEC 的临界 $r^{-4}$ 饱和核（渐近修正 $+\frac{q r_s^2}{r^2}$，$q = \frac{4\ell}{\pi r_s}$）的一阶光子球偏移精确值为 **$-\frac{4}{3} q r_s$**（代入 $2r^2-3r_s r+4q r_s^2$ 后线性项彻底清零，仅余纯二次项 $\frac{32}{9}q^2 r_s^2$），而其对应的 **EHT 阴影临界碰撞参数平方偏移精确主项为 $-9 q r_s^2 + O(q^2)$**；
3. Hayward 违背外部 DEC 的 $r^{-5}$ 正则核（渐近修正 $+\frac{\varepsilon r_s^3}{r^3}$）的一阶光子球偏移精确值为 **$-\frac{10}{9}\varepsilon r_s$**（代入三次方程后线性项清零），对应的 **EHT 阴影临界碰撞参数平方偏移精确主项为 $-6\varepsilon r_s^2 + O(\varepsilon^2)$**（而非手算近似的 $-4\varepsilon r_s^2$）。

| 自然语言实验判别命题 | 精确 Lean 4 定理名称 | 代码实际证明的精确形式化陈述（1:1 语义一致） | 必须由天文观测输入的数据 |
| :--- | :--- | :--- | :--- |
| 经典 Schwarzschild 光子球唯一性、不稳定性与 $27/4$ 阴影半径平方定律 | `s1_schwarzschild_photon_sphere_unique`、`s1_schwarzschild_unstable_max`、`s1_schwarzschild_shadow_radius_sq` | $r>0,r_s>0$ 下 $r F'(r)-2F(r)=0 \iff r=\frac{3}{2}r_s$，$V_{\mathrm{null}}''(\frac{3}{2}r_s) = -\frac{32}{81 r_s^4} < 0$，且 $b_c^2(\frac{3}{2}r_s) = \frac{27}{4}r_s^2$ | 经典广义相对论基准值 |
| TRG 满足 DEC 的 $r^{-4}$ 饱和核光子球收缩与 $-9 q r_s^2$ 阴影偏移恒等式 | `s2_trg_photon_sphere_trapping`、`s2_trg_r1_exact_residual`、`s2_trg_shadow_shift_exact` | $0<q<\frac{1}{4}$ 时光子球严格陷俘于 $(r_s, \frac{3}{2}r_s)$ 内；在 $r_1 = (\frac{3}{2}-\frac{4}{3}q)r_s$ 处残差为纯二阶 $\frac{32}{9}q^2 r_s^2$，且 $b_c^2(r_1) - \frac{27}{4}r_s^2 = -9 q r_s^2 + \frac{4q^2 r_s^2(256q^2+144q-243)}{9(64q^2-60q+27)}$ | 区分 $O(\ell/r_s)$ 阶阴影收缩与经典黑洞 |
| Hayward $r^{-5}$ 核的一阶光子球收缩与 $-6\varepsilon r_s^2$ 阴影偏移恒等式 | `s2_hay_r1_exact_residual`、`s2_hay_shadow_shift_exact` | 在 $r_1 = (\frac{3}{2}-\frac{10}{9}\varepsilon)r_s$ 处三次多项式残差为纯二阶 $\frac{200}{729}\varepsilon^2 r_s^3(27-10\varepsilon)$，且 $b_c^2(r_1)-\frac{27}{4}r_s^2 = -6\varepsilon r_s^2 + O(\varepsilon^2)$ 精确有理余项恒等成立 | 区分 $O(\ell^2/r_s^2)$ 阶与 $O(\ell/r_s)$ 阶物态方程 |
| 普朗克尺度核心与现有 EHT 观测相容性及宏观饱和尺度证伪阈值 | `s3_eht_planck_compatibility_exact_root`、`s3_eht_macroscopic_falsification_r1` | 对精确根 $P_{\mathrm{TRG}}(r_{\mathrm{ph}})=0$，当 $0 < q \le 10^{-38}$ 时阴影相对收缩率严格满足 $0 < \frac{\Delta b_c^2}{27 r_s^2 / 4} < 2\times 10^{-38} < 10^{-2}$（完全兼容当前 EHT 观测）；若宏观假说取 $\frac{1}{20}\le q \le \frac{1}{4}$，则相对阴影收缩率非微扰严格 $\ge \frac{1}{15} \approx 6.67\%$ | EHT / ngEHT 视界尺度甚长基线干涉测量与 LISA 极端质量比旋进观测 |
