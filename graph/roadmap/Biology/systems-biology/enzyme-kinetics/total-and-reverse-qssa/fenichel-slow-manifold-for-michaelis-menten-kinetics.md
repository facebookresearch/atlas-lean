# Fenichel slow manifold for Michaelis–Menten kinetics

Because the critical manifold $v = u / (u + \kappa)$ of the nondimensionalized Michaelis–Menten system is uniformly normally hyperbolic on every compact interval $[0, U_{\max}]$, Fenichel's geometric singular perturbation theorem yields a $C^r$-smooth locally invariant slow manifold $v = h_\varepsilon(u)$ whose reduced flow matches the Michaelis–Menten rate law to $O(\varepsilon)$.

**Setting.** In the nondimensionalized Michaelis–Menten slow–fast system $\dot{u} = -u + (u + \kappa - \lambda) v$, $\varepsilon \dot{v} = u - (u + \kappa) v$ with $\kappa = K_M / s_0 > 0$, $\lambda = K_c / s_0 \in (0, \kappa]$, and small parameter $\varepsilon = e_0 / s_0 > 0$, the critical manifold on $[0, U_{\max}]$ is

$$M_0 = \bigl\{(u, v) : u \in [0, U_{\max}],\ v = h_0(u) := u / (u + \kappa)\bigr\}.$$

**Theorem (Fenichel slow manifold persistence).** Fix $U_{\max} > 0$ and any integer $r \ge 1$. Along $M_0$, the fast Jacobian derivative $\partial_v [u - (u + \kappa) v] = -(u + \kappa) \le -\kappa < 0$ is uniformly bounded away from zero, so $M_0$ is compact and normally hyperbolic attracting. Hence there exists $\varepsilon_0 > 0$ such that for every $\varepsilon \in (0, \varepsilon_0)$:

1. There exists a $C^r$-smooth locally invariant slow manifold $M_\varepsilon = \{(u, h_\varepsilon(u)) : u \in [0, U_{\max}]\}$ within Hausdorff distance $O(\varepsilon)$ of $M_0$, with asymptotic expansion

$$h_\varepsilon(u) = \frac{u}{u + \kappa} + \varepsilon\, \frac{\lambda\, \kappa\, u}{(u + \kappa)^4} + O(\varepsilon^2).$$

2. Trajectories starting in a uniform neighborhood of $M_0$ contract exponentially toward $M_\varepsilon$ at transverse rate at least $\kappa / \varepsilon$ (up to $O(1)$), and the restriction of the vector field to $M_\varepsilon$ agrees with the reduced Michaelis–Menten ODE $\dot{u} = -\lambda u / (u + \kappa)$ up to $O(\varepsilon)$.

## Depends on

- [Rigorous QSSA](../michaelis-menten-kinetics-and-the-quasi-steady-s/abs-sub-reduced-le.md)
- [Tikhonov and Anosov theorems for quasi-steady-state reduction](../speed-coefficient-model-reduction/tikhonov-and-anosov-theorems-for-quasi-steady-state-reduction.md)

## Proof depends on

- [Rigorous QSSA](../michaelis-menten-kinetics-and-the-quasi-steady-s/abs-sub-reduced-le.md)
- [Tikhonov and Anosov theorems for quasi-steady-state reduction](../speed-coefficient-model-reduction/tikhonov-and-anosov-theorems-for-quasi-steady-state-reduction.md)

## Expansion

Decompose into three self-contained sub-results:

1. General planar Fenichel persistence theorem for compact normally hyperbolic attracting critical manifolds of $C^{r+1}$ slow–fast ODEs $\dot{u} = f(u, v, \varepsilon)$, $\varepsilon \dot{v} = g(u, v, \varepsilon)$ with $\partial_v g(u, h_0(u), 0) \le -c_0 < 0$.
2. Verification of uniform normal hyperbolicity $-(u + \kappa) \le -\kappa < 0$ on $[0, U_{\max}]$ and invariance-equation calculation $h_1(u) = \lambda \kappa u / (u + \kappa)^4$.
3. Exponential transverse contraction along fast fibers and $O(\varepsilon)$ comparison between the restricted slow flow and the standard QSSA reduced ODE.

## Sources

- N. Fenichel, "Geometric singular perturbation theory for ordinary differential equations", *Journal of Differential Equations* 31(1) (1979), 53–98, Theorem 9.1. <https://doi.org/10.1016/0022-0396(79)90152-9>
- A. Goeke and S. Walcher, "A constructive approach to quasi-steady state reductions", *Journal of Mathematical Chemistry* 52(10) (2014), 2596–2626, Secs. 2–3. <https://doi.org/10.1007/s10910-014-0402-5>
