# Demand and supply functions for a concave fundamental diagram

For a strictly concave flux on $[0, 1]$ with maximum at $\sigma$, the demand $D$ is the nondecreasing part and the supply $S$ the nonincreasing part of $f$; the Godunov flux at an interface is $\min(D(\rho_L), S(\rho_R))$, and $D$ and $S$ bound the fluxes that boundary traces can carry.

Following the normalization of the sources, let $f : [0, 1] \to \mathbb{R}$ be smooth and strictly concave with $f'' \le -c < 0$ for some $c > 0$ and $f(0) = f(1) = 0$, and let $\sigma \in (0, 1)$ be its maximum point. Let $\tau : [0, 1] \to [0, 1]$ be the map with $f(\tau(\rho)) = f(\rho)$ for every $\rho$ and $\tau(\rho) \ne \rho$ for $\rho \ne \sigma$ (so $\tau(\sigma) = \sigma$). The **demand** and **supply** functions are

$$
D(\rho) = \begin{cases} f(\rho), & \rho \le \sigma, \\ f(\sigma), & \rho > \sigma, \end{cases}
\qquad
S(\rho) = \begin{cases} f(\sigma), & \rho < \sigma, \\ f(\rho), & \rho \ge \sigma. \end{cases}
$$

$D$ is nondecreasing and $S$ is nonincreasing. Moreover:

1. (**Godunov flux.**) For $\rho_L, \rho_R \in [0, 1]$, the entropy solution of the Riemann problem with left state $\rho_L$ and right state $\rho_R$ has flux $f(\rho(0, t)) = \min(D(\rho_L), S(\rho_R))$ at $x = 0$ for every $t > 0$; that is, Godunov's interface flux is $F^G(\rho_L, \rho_R) = \min(D(\rho_L), S(\rho_R))$.
2. (**Admissible traces.**) For $\rho_0 \in [0, 1]$ let

    $$
    T_{\mathrm{in}}(\rho_0) = \begin{cases} \{\rho_0\} \cup (\tau(\rho_0), 1], & \rho_0 \le \sigma, \\ [\sigma, 1], & \rho_0 \ge \sigma, \end{cases}
    \qquad
    T_{\mathrm{out}}(\rho_0) = \begin{cases} [0, \sigma], & \rho_0 \le \sigma, \\ \{\rho_0\} \cup [0, \tau(\rho_0)), & \rho_0 \ge \sigma. \end{cases}
    $$

    For every $\gamma \in [0, D(\rho_0)]$ there is a unique $\hat{\rho} \in T_{\mathrm{in}}(\rho_0)$ with $f(\hat{\rho}) = \gamma$, and for every $\gamma \in [0, S(\rho_0)]$ there is a unique $\hat{\rho} \in T_{\mathrm{out}}(\rho_0)$ with $f(\hat{\rho}) = \gamma$. These are the boundary values joined to $\rho_0$ on an incoming (respectively outgoing) road by waves of negative (respectively positive) speed, the zero-speed jump between $\rho_0$ and $\tau(\rho_0)$ excluded.

## Depends on

- [Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram](../macroscopic-traffic-flow-pdes/lwr-traffic-flow-conservation-law.md)
- [Godunov's finite-volume method and numerical flux](../../../numerical-analysis/conservative-finite-volume-schemes/godunov-numerical-flux.md)
- [Variational min-max formula and monotonicity of Godunov's numerical flux](../../../numerical-analysis/conservative-finite-volume-schemes/godunov-flux-variational-formula-and-monotonicity.md)

## Proof depends on

- [Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram](../macroscopic-traffic-flow-pdes/lwr-traffic-flow-conservation-law.md)
- [Godunov's finite-volume method and numerical flux](../../../numerical-analysis/conservative-finite-volume-schemes/godunov-numerical-flux.md)
- [Variational min-max formula and monotonicity of Godunov's numerical flux](../../../numerical-analysis/conservative-finite-volume-schemes/godunov-flux-variational-formula-and-monotonicity.md)

## Sources

- [M. Herty, J.-P. Lebacque, and S. Moutari, A novel model for intersections of vehicular traffic flow, *Netw. Heterog. Media* 4 (2009), 813–826](https://doi.org/10.3934/nhm.2009.4.813), Section 2, eqs. (6) and (10)–(12), Remark 2 and the identity $f(\rho(0, t)) = \min\{d(\rho_l), s(\rho_r)\}$.
- [G. M. Coclite, M. Garavello, and B. Piccoli, Traffic flow on a road network, *SIAM J. Math. Anal.* 36 (2005), 1862–1886](https://doi.org/10.1137/S0036141004402683), Section 2 (assumption (F)), Definition 3.1, and Theorem 3.1 with eqs. (3.10)–(3.11) and its proof (numbering of the authors' copy).
