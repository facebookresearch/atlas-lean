# Closed-form flux-maximizing solver at a 1-to-m diverging junction

At a junction with one incoming and $m \ge 2$ outgoing roads and distribution coefficients $\alpha_j \in (0, 1)$, the flux-maximizing solution carries the incoming flux $\min(D(\rho_0), \min_j S(\rho_j)/\alpha_j)$; when this is below the demand of a free-flow incoming road, a shock moves back up that road.

Let $J$ be a junction with one incoming road $I_0$ and $m \ge 2$ outgoing roads $I_1, \dots, I_m$, all carrying one flux $f$ that is smooth and strictly concave on $[0, 1]$ with $f'' \le -c < 0$, $f(0) = f(1) = 0$ and maximum point $\sigma$; let $D$, $S$, $\tau$ and $T_{\mathrm{in}}$ be as for demand and supply. Let $\alpha_1, \dots, \alpha_m \in (0, 1)$ with $\sum_{j=1}^m \alpha_j = 1$. Condition (C) holds, and for every Riemann datum $(\rho_0, \rho_1, \dots, \rho_m) \in [0, 1]^{m+1}$ the admissible centered solution at $J$ has incoming flux and outgoing fluxes

$$
q_0 = f(\hat{\rho}_0) = \min\!\left(D(\rho_0),\; \min_{1 \le j \le m} \frac{S(\rho_j)}{\alpha_j}\right), \qquad f(\hat{\rho}_j) = \alpha_j\, q_0 \quad (1 \le j \le m).
$$

If moreover $\rho_0 \le \sigma$ and $q_0 < D(\rho_0)$, then $\hat{\rho}_0$ is the unique point of $(\tau(\rho_0), 1]$ with $f(\hat{\rho}_0) = q_0$, and on the incoming road the solution is the shock from $\rho_0$ to $\hat{\rho}_0$ with speed $(q_0 - f(\rho_0))/(\hat{\rho}_0 - \rho_0) < 0$.

## Depends on

- [Coclite–Garavello–Piccoli flux-maximizing Riemann solver at a junction](garavello-piccoli-flux-maximization-solver.md)
- [Demand and supply functions for a concave fundamental diagram](demand-and-supply-functions-for-concave-flux.md)

## Proof depends on

- [Coclite–Garavello–Piccoli flux-maximizing Riemann solver at a junction](garavello-piccoli-flux-maximization-solver.md)
- [Demand and supply functions for a concave fundamental diagram](demand-and-supply-functions-for-concave-flux.md)

## Sources

- [G. M. Coclite, M. Garavello, and B. Piccoli, Traffic flow on a road network, *SIAM J. Math. Anal.* 36 (2005), 1862–1886](https://doi.org/10.1137/S0036141004402683), Theorem 3.1 with $n = 1$, eqs. (3.10) and (3.12), and its proof (numbering of the authors' copy).
