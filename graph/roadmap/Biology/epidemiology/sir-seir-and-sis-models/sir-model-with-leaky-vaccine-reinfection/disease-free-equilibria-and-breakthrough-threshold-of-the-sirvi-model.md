# Disease-free equilibria and breakthrough threshold of the SIRVI model

**Model.** With population fractions $S, I, V, R \ge 0$, $S + I + V + R = 1$, transmission rate $\beta > 0$, vaccination rate $\nu > 0$, breakthrough (reinfection of vaccinated) rate $\alpha \ge 0$ and recovery rate $\gamma > 0$,

$$\dot S = -\beta SI - \nu S,\qquad \dot I = \beta SI + \alpha VI - \gamma I,\qquad \dot V = \nu S - \alpha VI,\qquad \dot R = \gamma I.$$

For initial fractions $S_0,I_0,V_0,R_0$, Turkyilmazoglu (2022, §2, Eq. (3)) (not read; unverified) gives $\mathcal R_0 = (\beta S_0 + \alpha V_0)/\gamma$, expressed here as the one-compartment [basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) with new-infection rate $\beta S_0 + \alpha V_0$ and transfer rate $\gamma$.

**Results attributed to Turkyilmazoglu (2022), in vector-field form.**

1. (Equilibria.) Turkyilmazoglu (§3, Theorems 1–3 and Eqs. (4)–(9)) (not read; unverified) identifies the equilibria for $\beta, \nu, \gamma > 0$ as exactly the segment $S = I = 0$, $V + R = 1$, $0 \le V, R \le 1$.
2. (Linearization.) Turkyilmazoglu (§3, Theorems 1–3 and Eqs. (4)–(9)) (not read; unverified) gives the eigenvalues of the full Jacobian at each such point as $0, 0, -\nu, \alpha V - \gamma$, counted with multiplicity. The stated linearization maps a perturbation with infected component $\delta I$ to one with infected component $(\alpha V - \gamma)\delta I$. The claimed rate $\alpha V - \gamma$ is negative for $\alpha = 0$ and, for $\alpha > 0$, negative exactly when $V < \gamma/\alpha$ and positive exactly when $V > \gamma/\alpha$.
3. (Initial growth.) Turkyilmazoglu (§4, Eqs. (10)–(11) and Corollary) (not read; unverified) gives the following threshold: at $(1-\eta,\eta,0,0)$ with $0 < \eta \le 1$, $\mathcal R_0 = \beta(1-\eta)/\gamma$ and $\dot I(0) > 0$ iff $\mathcal R_0 > 1$. The formulation here includes $\dot I(0) = 0$ at $\eta = 0$.
4. (Lyapunov estimate.) For $L = \tfrac12(S+I)^2$, Turkyilmazoglu (§3, Theorems 1–3 and Eqs. (4)–(9)) (not read; unverified) gives the derivative along the vector field as $\dot L = (-\nu S + \alpha VI - \gamma I)(S+I)$, nonpositive wherever $\alpha V \le \gamma$.

Turkyilmazoglu's rescaling (2022, §4, Eqs. (10)–(11)) (not read; unverified) replaces $\beta, \nu, \alpha, \gamma$ by $1, \nu/\beta, \alpha/\beta, \gamma/\beta$ in the field for dimensionless time $\tau = \beta t$.

## Sources

- M. Turkyilmazoglu, [*An extended epidemic model with vaccination: Weak-immune SIRVI*](https://doi.org/10.1016/j.physa.2022.127429), Physica A (2022), PMCID PMC9033298, Section 2, Eqs. (1)–(3); Section 3, Theorems 1–3, Eqs. (4)–(9); Section 4, Eqs. (10)–(11) and Corollary (not read; unverified).
