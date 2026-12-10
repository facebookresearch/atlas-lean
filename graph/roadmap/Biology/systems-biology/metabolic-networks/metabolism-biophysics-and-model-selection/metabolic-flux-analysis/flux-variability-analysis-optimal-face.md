# Flux variability analysis and optimal FBA face

Given a feasible bounded flux balance analysis (FBA) problem with optimal objective value $z^*$, flux variability analysis (FVA) defines the near-optimal set $\mathcal{F}^*(\gamma)$ at optimality fraction $\gamma \in (0, 1]$ and records each reaction's minimum and maximum attainable flux over $\mathcal{F}^*(\gamma)$.

**Definition.** Let $S \in \mathbb{R}^{m \times r}$, lower and upper flux bounds $\ell, u \in \mathbb{R}^r$ with $\ell \le u$, and objective vector $c \in \mathbb{R}^r$ define a nonempty compact FBA feasible polytope $P = \{v \in \mathbb{R}^r : S v = 0,\ \ell \le v \le u\}$ with optimal value $z^* = \max_{v \in P} c^\top v$.

1. For any optimality fraction $\gamma \in (0, 1]$ (with $z^* \ge 0$; or $\gamma = 1$ for arbitrary $z^* \in \mathbb{R}$), the **$\gamma$-optimal FBA set** (which is the optimal face of $P$ when $\gamma = 1$) is

$$\mathcal{F}^*(\gamma) = \{v \in P : c^\top v \ge \gamma z^*\}.$$

*Remark:* As the intersection of the nonempty compact polytope $P$ with the closed half-space $c^\top v \ge \gamma z^*$ containing an optimizer, $\mathcal{F}^*(\gamma)$ is a nonempty compact convex polytope.

2. For each reaction index $j \in \{1, \dots, r\}$, the **flux variability analysis (FVA) endpoints** are

$$v_j^{\min}(\gamma) = \min_{v \in \mathcal{F}^*(\gamma)} v_j, \qquad v_j^{\max}(\gamma) = \max_{v \in \mathcal{F}^*(\gamma)} v_j,$$

and the reaction's **flux variability span** is $\Delta v_j(\gamma) = v_j^{\max}(\gamma) - v_j^{\min}(\gamma) \ge 0$. A reaction with $v_j^{\min}(1) = v_j^{\max}(1) = 0$ has **zero flux in every optimum**.

## Depends on

- [Flux balance analysis as a linear program](../flux-balance-analysis/flux-balance-analysis-as-a-linear-program.md)
- [Feasible fluxes of flux balance analysis](../../../stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/fba-feasible.md)
- [Optimal value of flux balance analysis](../../../stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/fba-value.md)
- [Feasible flux balance problem attains its optimum](../../../stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/exists-fba-value-eq.md)

## Proof depends on

None.

## Sources

- R. Mahadevan and C. H. Schilling, "The effects of alternate optimal solutions in constraint-based genome-scale metabolic models", *Metabolic Engineering* 5(4) (2003), 264–276, Sec. 2.1, Eqs. (3)–(4). <https://doi.org/10.1016/j.ymben.2003.09.002>
- J. D. Orth, I. Thiele, and B. Ø. Palsson, "What is flux balance analysis?", *Nature Biotechnology* 28(3) (2010), 245–248. <https://doi.org/10.1038/nbt.1614>
