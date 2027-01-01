# Timeless Relational Geometry (TRG) & Emergent Spacetime Formalization

> **公开学术研究归档 · 严禁任何商业用途（Non-Commercial License: `CC BY-NC 4.0` + `PolyForm Noncommercial 1.0.0`）**

围绕基础理论物理建模问题——**“宇宙的宏观时空几何，是否是微观离散物质状态及其相互作用关系的整体涌现结果？”**——建立的探索性理论物理推导手稿、图文专著 PDF、国际前沿文献与实验证伪边界对照报告，以及 **纯 `Init` Lean 4（`v4.37.1`）零第三方依赖形式化验证代码库**。

## 仓库核心文件导航

| 文件名 | 内容与用途说明 | 规模与校验摘要 |
| :--- | :--- | :--- |
| `TRG_Emergent_Spacetime_Illustrated_Monograph.pdf` | **图文并茂学术专著 PDF（推荐首先阅读）**：含概念插图、TRG 六模块自洽反馈闭环矢量图、4 组高分辨率定量物理图谱、核心公式与国际主流文献/实验证伪对照表 | 8 页 PDF (`985 KB`)；SHA-256: `3d27376f09021f97...` |
| `01_Foundational_Physics_Notes.md` | 《物理学底层逻辑重构笔记：去时间化宇宙、空间刚性铁律与双理论耦合病灶诊断》原始构想手稿 | 原始研究笔记 |
| `02_TRG_Next_Derivation_v0.1.md` | 《TRG 下一轮推导：关系时间、物质相位与引力自洽反馈》（v0.1 数学建模规范与四级状态标签 `[LF]`/`[D]`/`[PH]`/`[O]`） | 研究推导稿 v0.1 |
| `03_TRG_Emergent_Spacetime_Literature_Audit.md` | 《TRG 宏观时空离散涌现推理与前沿物理文献证伪审计报告》（涵盖 Page-Wootters、Sakharov、Pfenning-Ford、Marolf 2015 PRL、Page-Geilker 1981、Zych-Brukner 2011、Oppenheim 2023 PRX、`GRB 090510`、`GW170817` 等） | 综合推导与文献审计报告 |
| `TRG_EmergentSpacetime_RelationalClock_SelfConsistentGravity_PureInit.lean` | **第三波 TRG 专库（Modules A–H）**：关系导数规范不变性、局域时钟图册、光子无静止系、商群 `R/(2πZ)` 康普顿相位充要律、量子时钟谱重叠与 `τ_C = ħ/ΔE` 界、架构 A/B/C 信令与鬼分支三分律、Bianchi 时钟反作用守恒、不动点分岔、无背景离散图涌现逆度规、Weyl 各向异性与量子色散恢复、Hayward 正则核心曲率与能量条件裁决 | `7,478` 行 (`480` 条定理，43/43 公理清零)；SHA-256: `262a4e88518be17f...` |
| `TimelessRigidUniverse_GRQM_CollatzS35_HodgeRigidity_Wave2Master_PureInit.lean` | **第一、二波累积 16 轨纯 `Init` 基础总库**：多时钟汇率、1+3D 洛伦兹因果刚性、Natário 曲率泡与量子能量不等式反噬、三体 CHSH 单配性与非平衡熵产、内禀时钟-主动引力守恒对偶、离散 Regge Gauss-Bonnet 等 | `18,750` 行 (`1,041` 条定理，60/60 公理清零)；SHA-256: `beec9a5076254178...` |
| `lean-toolchain` | Lean 4 编译器版本声明（`leanprover/lean4:v4.37.1`） | 纯 `Init` 零外部库依赖 |
| `LICENSE` | **非商业公开许可协议**：文档与 PDF 采用 `CC BY-NC 4.0`，代码采用 `PolyForm Noncommercial 1.0.0`，禁止一切商业用途 | 非商业授权文件 |

## 本地一键复现编译

仓库内全部 `.lean` 文件均为纯 `Init` 自包含文件（全文 `0` 处 `import`、`0` 处 `axiom`、`0` 处 `sorry`、`0` 处 `admit`、`0` 处 `native_decide`、`0` 处 `noncomputable`），安装 `Lean v4.37.1` 后直接运行：

```bash
lean -DwarningAsError=true TRG_EmergentSpacetime_RelationalClock_SelfConsistentGravity_PureInit.lean
lean -DwarningAsError=true TimelessRigidUniverse_GRQM_CollatzS35_HodgeRigidity_Wave2Master_PureInit.lean
```

## 研究性质与非商业用途限制

1. **四级认识论纪律**：本项目严格区分形式化数学定理 **`[LF]`**、解析推导 **`[D]`**、显式物理假设 **`[PH]`** 与开放物理缺口 **`[O]`**，属于探索性理论建模与逻辑自洽性核验，不将未经实验检验的物理假设等同于既定经验定律。
2. **禁止商业用途（Non-Commercial Only）**：本仓库公开仅供个人学习、非商业学术交流与独立形式化复现；未经作者书面许可，严禁用于任何商业产品、付费服务或营利性分发（详见 `LICENSE`）。
