# One-compartment concentration solves the constant-input equation

Let $D$ and $Q$ be arbitrary sets of drugs and cell types. Fix a log-Gompertz model with volume $V>0$, growth rate $\Lambda>0$, elimination rates $\xi_j>0$ and real thresholds $c_j$ for $j\in D$, and potencies $\eta_{j,q}>0$ and resistance rates $\rho_{j,q}\ge 0$ for $(j,q)\in D\times Q$.

For any drug $d\in D$ and any $R,T\in\mathbb R$, let $C$ be the [one-compartment concentration](../../../../../pharmacokinetics/one-compartment-linear-pharmacokinetics/concentration.md) with clearance $\xi_d V$, volume $V$, constant input rate $R$ and zero initial amount:

$$C(t)=\frac{1}{V}\int_0^t e^{-\xi_d(t-s)}R\,ds\qquad(t\in\mathbb R).$$

Then $C(0)=0$ and, at every $t\in[0,T]$, $C$ has derivative within $[0,T]$ equal to

$$-\xi_d C(t)+\frac{R}{V}.$$

The initial condition holds even for $T<0$, when the interval is empty. At $T=0$ the derivative condition on the singleton imposes no restriction. Neither index set need be finite; if $D$ is empty there is no drug to check.

## Sources

The constant-input solution property is derived here for the following model.

- Temitayo Ajayi, Seyedmohammadhossein Hosseinian, Andrew J. Schaefer, Clifton D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", INFORMS Journal on Computing 36 (2024), 434–455, <https://doi.org/10.1287/ijoc.2022.0207>. Published version of arXiv:2111.02000, cited next; locators there refer to the arXiv version.
- Temitayo Ajayi, Seyedmohammadhossein Hosseinian, Andrew J. Schaefer, Clifton D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", arXiv (2021). Section 2 (cell population dynamics, pharmacokinetics, pharmacodynamics) and the theorems of Section 3.3 (Analytical Results). <https://doi.org/10.48550/arXiv.2111.02000>
