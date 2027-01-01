# Gerber band strategies are optimal in the compound Poisson dividend problem

In de Finetti's problem of maximizing expected discounted dividends paid before ruin from a compound Poisson surplus, an optimal strategy exists and is of band type; for exponential claims it is a single barrier.

**Setting.** The uncontrolled surplus is the classical $U_t=u+ct-\sum_{i=1}^{N_t}X_i$ with $\lambda>0$ and claim distribution $F$ on $(0,\infty)$. A dividend strategy is a nondecreasing adapted left-continuous process $D$ with $D_0=0$, giving controlled surplus $X_t=U_t-D_t$ and ruin time $\tau=\inf\{t:X_t<0\}$; dividends may not cause ruin. For discount rate $\delta>0$ the value is

$$
V(x)=\sup_D E_x\Big[\int_0^\tau e^{-\delta t}\,dD_t\Big].
$$

A band strategy is stationary: the half-line splits into a set where no dividends are paid, a set where dividends are paid at rate $c$ so the surplus stays constant between claims, and a set from which a lump sum brings the surplus down to the nearest point of the second set below; the last set contains $(b^*,\infty)$ for some $b^*\ge 0$.

**Theorem (Gerber 1969; Azcue and Muler 2005).** Consider the equation

$$
\min\Big\{-\Big(cv'(x)+\lambda\int_0^x v(x-y)\,dF(y)-(\lambda+\delta)v(x)\Big),\ v'(x)-1\Big\}=0,\qquad x>0.
$$

A supersolution here is a nonnegative, nondecreasing, locally Lipschitz function $v$ on $[0,\infty)$ of at most linear growth for which the left side is $\ge0$ in the viscosity sense on $(0,\infty)$; it counts as $0$ below zero, after ruin, and no value is prescribed at $x=0$. The value function $V$ is the smallest supersolution and satisfies the equation in the viscosity sense,

an optimal strategy exists, and it can be taken of band type. If $F$ is exponential, a barrier strategy at a level $b^*\ge 0$ is optimal.

## Expansion

- Show $V$ is increasing, locally Lipschitz, satisfies $V(x)-V(y)\ge x-y$ for $x\ge y$, and solves the HJB equation in the viscosity sense via the dynamic programming principle.
- Prove a verification theorem: any supersolution in the class above dominates the value of every admissible strategy, so $V$ is the smallest one.
- Build the band strategy from the sets where each branch of the HJB equation is active and verify it attains $V$; for exponential claims, solve the ODE explicitly and show a single barrier suffices.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. U. Gerber, Entscheidungskriterien für den zusammengesetzten Poisson-Prozess, Mitteilungen der Vereinigung Schweizerischer Versicherungsmathematiker 69 (1969)
- Rigorous viscosity treatment, with reinsurance as an additional control: [P. Azcue, N. Muler, Optimal Reinsurance and Dividend Distribution Policies in the Cramér–Lundberg Model, Mathematical Finance 15 (2005) 261–308](https://doi.org/10.1111/j.0960-1627.2005.00220.x)
