# Road network and weak solution at a junction

A road network is a finite family of intervals joined at junctions; a weak solution at a junction is a family of densities whose weak formulation holds for test functions smooth across the junction, and for densities of bounded variation it conserves the total flux through the junction.

A **road network** is a finite collection of roads $I_i = [a_i, b_i] \subset \mathbb{R}$, $i = 1, \dots, N$, with $a_i < b_i$ and possibly $a_i = -\infty$ or $b_i = +\infty$, together with a finite collection of **junctions**; each junction $J$ has incoming roads, which meet $J$ at their endpoints $b_i$, and outgoing roads, which meet $J$ at their endpoints $a_j$, and each road is incoming for at most one junction and outgoing for at most one junction. On every road the density $\rho_i : [0, \infty) \times I_i \to [0, 1]$ is a weak entropic (Kružkov) solution of $\partial_t \rho + \partial_x f(\rho) = 0$, with one flux $f$ for all roads: $f : [0, 1] \to \mathbb{R}$ is smooth and strictly concave with $f'' \le -c < 0$ for some $c > 0$ and $f(0) = f(1) = 0$, and $\sigma \in (0, 1)$ denotes its maximum point.

Fix a junction $J$ with incoming roads $I_1, \dots, I_n$ and outgoing roads $I_{n+1}, \dots, I_{n+m}$. A **weak solution at $J$** is a collection $\rho_l : [0, \infty) \times I_l \to \mathbb{R}$, $l = 1, \dots, n + m$, such that

$$
\sum_{l=1}^{n+m} \int_0^{\infty} \int_{a_l}^{b_l} \bigl(\rho_l\, \partial_t \varphi_l + f(\rho_l)\, \partial_x \varphi_l\bigr)\, dx\, dt = 0
$$

for all smooth $\varphi_l$ with compact support in $(0, \infty) \times (a_l, b_l]$ for $l \le n$ and in $(0, \infty) \times [a_l, b_l)$ for $l > n$ that are smooth across the junction: $\varphi_i(\cdot, b_i) = \varphi_j(\cdot, a_j)$ and $\partial_x \varphi_i(\cdot, b_i) = \partial_x \varphi_j(\cdot, a_j)$ for $i \le n < j$.

If $\rho$ is a weak solution at $J$ and each $x \mapsto \rho_l(t, x)$ has bounded variation, then $\rho$ satisfies the **Rankine–Hugoniot condition at $J$**:

$$
\sum_{i=1}^{n} f\bigl(\rho_i(t, b_i^-)\bigr) = \sum_{j=n+1}^{n+m} f\bigl(\rho_j(t, a_j^+)\bigr) \qquad \text{for a.e. } t > 0.
$$

## Depends on

- [Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram](../macroscopic-traffic-flow-pdes/lwr-traffic-flow-conservation-law.md)
- [Integral weak solution of a scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/weak-solution-of-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Proof depends on

- [Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram](../macroscopic-traffic-flow-pdes/lwr-traffic-flow-conservation-law.md)
- [Integral weak solution of a scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/weak-solution-of-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Sources

- [G. M. Coclite, M. Garavello, and B. Piccoli, Traffic flow on a road network, *SIAM J. Math. Anal.* 36 (2005), 1862–1886](https://doi.org/10.1137/S0036141004402683), Section 2, eqs. (2.4)–(2.7), assumption (F) and Remark 2.1 (numbering of the authors' copy).
