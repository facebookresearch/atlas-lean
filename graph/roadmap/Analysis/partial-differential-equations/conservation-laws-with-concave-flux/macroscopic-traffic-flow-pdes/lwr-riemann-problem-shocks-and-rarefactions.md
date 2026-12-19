# Riemann solution for the concave LWR conservation law

For the LWR law with a strictly concave flux on $[0, 1]$ vanishing at $0$ and $1$, every Riemann datum $(\rho_L, \rho_R)$ has a unique entropy solution: a shock when $\rho_L \le \rho_R$ and a centered rarefaction wave when $\rho_L > \rho_R$.

Let $f \in C^2([0, 1])$ be strictly concave with a single maximum at $\sigma \in (0, 1)$ and $f(0) = f(1) = 0$ (densities normalized so that the maximal density is $1$). Let $\rho_L, \rho_R \in [0, 1]$ and consider the Riemann problem

$$
\partial_t \rho + \partial_x f(\rho) = 0, \qquad \rho(x, 0) = \begin{cases} \rho_L, & x < 0, \\ \rho_R, & x \ge 0. \end{cases}
$$

Its unique entropy solution is the following.

1. (**Shock.**) If $\rho_L < \rho_R$, then with $s = (f(\rho_R) - f(\rho_L))/(\rho_R - \rho_L)$,

    $$
    \rho(x, t) = \begin{cases} \rho_L, & x < s\, t, \\ \rho_R, & x > s\, t, \end{cases} \qquad t \ge 0;
    $$

    if $\rho_L = \rho_R$, the solution is the constant $\rho_L$.
2. (**Rarefaction wave.**) If $\rho_L > \rho_R$, then

    $$
    \rho(x, t) = \begin{cases} \rho_L, & x \le f'(\rho_L)\, t, \\ (f')^{-1}(x / t), & f'(\rho_L)\, t \le x \le f'(\rho_R)\, t, \\ \rho_R, & x > f'(\rho_R)\, t, \end{cases} \qquad t > 0.
    $$

## Depends on

- [Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram](lwr-traffic-flow-conservation-law.md)
- [Rankine–Hugoniot jump condition across a smooth shock curve](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/rankine-hugoniot-jump-condition.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md)

## Proof depends on

- [Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram](lwr-traffic-flow-conservation-law.md)
- [Rankine–Hugoniot jump condition across a smooth shock curve](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/rankine-hugoniot-jump-condition.md)
- [Lax entropy condition for scalar conservation laws](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/lax-entropy-condition-for-scalar-shocks.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md)
- [Strict Lax ordering of the shock speed](../../../../Physics/not-yet-classified/part-08/shock-ordering/shock-speed-strict-between-of-strict-con.md)

## Sources

- [M. Herty, J.-P. Lebacque, and S. Moutari, A novel model for intersections of vehicular traffic flow, *Netw. Heterog. Media* 4 (2009), 813–826](https://doi.org/10.3934/nhm.2009.4.813), Section 2, Assumption 2.1 and eqs. (7)–(9).
