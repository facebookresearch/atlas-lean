# Coupled PDE–ODE LWR traffic model with a moving bottleneck constraint

A slow vehicle in Greenshields traffic acts as a moving bottleneck: the LWR law is coupled with the vehicle's ODE through a flux constraint at its position, and wave-front tracking yields a global solution for every initial density of bounded variation.

Normalize the maximal density and the maximal speed to $1$, so that the flux is $f(\rho) = \rho(1 - \rho)$ on $[0, 1]$. Let $\alpha \in (0, 1)$ be the reduction rate of the road capacity at the slow vehicle and $V_b \in (0, 1)$ its maximal speed; the vehicle moves with speed

$$
\omega(\rho) = \begin{cases} V_b, & \rho \le \rho^* := 1 - V_b, \\ 1 - \rho, & \text{otherwise.} \end{cases}
$$

Let $f_\alpha(\rho) = \alpha f(\rho / \alpha) = \rho(1 - \rho/\alpha)$ on $[0, \alpha]$, let $\rho_\alpha = \alpha(1 - V_b)/2 \in (0, \alpha/2)$ be the point with $f_\alpha'(\rho_\alpha) = V_b$, and set $F_\alpha = f_\alpha(\rho_\alpha) - V_b\, \rho_\alpha$. The **moving-bottleneck model** is

$$
\partial_t \rho + \partial_x\bigl(\rho(1 - \rho)\bigr) = 0, \qquad \rho(0, x) = \rho_0(x), \qquad \rho(t, y(t)) \le \alpha, \qquad \dot{y}(t) = \omega\bigl(\rho(t, y(t)^+)\bigr), \qquad y(0) = y_0.
$$

A **solution** is a pair $(\rho, y) \in C^0(\mathbb{R}^+; L^1 \cap \mathrm{BV}(\mathbb{R}; [0, 1])) \times W^{1,1}(\mathbb{R}^+; \mathbb{R})$ such that $\rho$ is a weak solution of the conservation law with initial datum $\rho_0$ and satisfies the Kružkov entropy inequalities for every constant $k \in [0, 1]$ and every nonnegative test function vanishing on the curve $\{(t, y(t)) : t > 0\}$; $y$ is a Carathéodory solution of the ODE; and for a.e. $t > 0$, $\lim_{x \to y(t)^\pm} \bigl(f(\rho) - \omega(\rho)\, \rho\bigr)(t, x) \le F_\alpha$.

**Existence.** For every $\rho_0 \in \mathrm{BV}(\mathbb{R}; [0, 1])$ and every $y_0 \in \mathbb{R}$, the moving-bottleneck model has a solution.

## Remarks

The source's claims beyond the statement above. Delle Monache and Goatin, Section 1 of the 2012 report: "The continuous dependence on initial data is currently under investigation." Chalons, Delle Monache and Goatin, Section 1 (deposited 2014, published 2017): "no stability result with respect to initial data is currently available for the PDE-ODE system considered in this paper."

## Depends on

- [Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram](lwr-traffic-flow-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Proof depends on

- [Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram](lwr-traffic-flow-conservation-law.md)
- [Riemann solution for the concave LWR conservation law](lwr-riemann-problem-shocks-and-rarefactions.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Expansion

A full expansion splits this node into: (1) the constrained Riemann solver at the vehicle position, which produces a non-classical shock travelling at speed $V_b$ when the constraint is active (Delle Monache–Goatin, Section 2, Definition 1); (2) wave-front tracking approximations and the decrease of a Glimm-type functional (Section 3.1 and Lemma 2); (3) convergence of the approximations and verification of each condition of the definition of solution (Section 3.3, Lemma 3).

## Sources

- [M. L. Delle Monache and P. Goatin, Scalar conservation laws with moving constraints arising in traffic flow modeling: an existence result, *J. Differential Equations* 257 (2014), 4015–4029](https://doi.org/10.1016/j.jde.2014.07.014); read in the authors' report version, [M. L. Delle Monache and P. Goatin, Scalar conservation laws with moving density constraints arising in traffic flow modeling, Inria Research Report RR-8119 (2012)](https://inria.hal.science/hal-00745671v1), Section 1 (eqs. (1.1)–(1.3)), Section 2 (eqs. (2.3)–(2.5), Definition 1), Definition 2 (eqs. (3.3a)–(3.3d)) and Theorem 1.
- [C. Chalons, M. L. Delle Monache, and P. Goatin, A conservative scheme for non-classical solutions to a strongly coupled PDE-ODE problem, *Interfaces Free Bound.* 19 (2017), 553–570](https://doi.org/10.4171/IFB/392), Sections 1–2 (read in the HAL version hal-01070262v1).
