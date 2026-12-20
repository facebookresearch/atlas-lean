# Moser parabolic Harnack inequality

For a nonnegative local weak solution of a divergence-form uniformly parabolic equation with bounded measurable coefficients, the supremum over a lower space-time cylinder is bounded by a universal multiple of the infimum over a time-lagged upper cylinder.

Let $U \subseteq \mathbb{R}^n$ be open, let $T > 0$, let $U_T = U \times (0, T)$, and let $A(x, t) = (a^{ij}(x, t)) \in L^\infty(U_T; \mathbb{R}^{n \times n})$ be symmetric and satisfy $\lambda |\xi|^2 \le \sum_{i,j} a^{ij}(x, t) \xi_i \xi_j \le \Lambda |\xi|^2$ almost everywhere for constants $0 < \lambda \le \Lambda$. A function $u \in L^2(0, T; H^1(U)) \cap L^\infty(0, T; L^2(U))$ is a local weak solution of $u_t - \operatorname{div}(A \nabla u) = 0$ in $U_T$ if

$$
\iint_{U_T} \bigl( -u \, \partial_t \varphi + A \nabla u \cdot \nabla \varphi \bigr)\,dx\,dt = 0 \qquad \text{for all } \varphi \in C_c^\infty(U_T).
$$

Fix a parabolic cylinder $Q(x_0, t_0, R) = B_R(x_0) \times (t_0 - R^2, t_0) \subset\subset U_T$, and set the separated subcylinders

$$
Q^- = B_{R/2}(x_0) \times \bigl(t_0 - \tfrac{3}{4} R^2, t_0 - \tfrac{1}{2} R^2\bigr), \qquad Q^+ = B_{R/2}(x_0) \times \bigl(t_0 - \tfrac{1}{4} R^2, t_0\bigr).
$$

Then there exists $C = C(n, \lambda, \Lambda) > 0$, independent of $R$ and $u$, such that every nonnegative local weak solution $u$ satisfies

$$
\operatorname*{ess\,sup}_{Q^-} u \le C \, \operatorname*{ess\,inf}_{Q^+} u.
$$

The strict positive time lag between $Q^-$ and $Q^+$ is essential, as demonstrated by the Gaussian heat kernel at fixed time.

## Depends on

- [Space-time cylinder](../cylinder.md)
- [Sobolev space $H^1(U)$](../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Space-time cylinder](../cylinder.md)
- [Sobolev space $H^1(U)$](../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Expansion

A complete decomposition requires separate pages for: (1) parabolic Caccioppoli energy inequalities for powers $u^p$ ($p \ne 0$) and for $\log(u + \varepsilon)$; (2) parabolic Sobolev embedding $L^\infty_t L^2_x \cap L^2_t H^1_x \hookrightarrow L^{2(n+2)/n}_{t,x}$; (3) forward Moser iteration bounding $\operatorname*{ess\,sup}_{Q^-} u$ by positive $L^p$ averages; (4) the parabolic John–Nirenberg / Bombieri–Giusti lemma (incorporating Moser's 1967 correction) bridging $\log u$ across the time lag from $Q^-$ to $Q^+$; and (5) negative-exponent Moser iteration from $L^{-p}(Q^+)$ to $\operatorname*{ess\,inf}_{Q^+} u$.

## Sources

- [J. Moser, A Harnack inequality for parabolic differential equations, *Comm. Pure Appl. Math.* 17 (1964), 101–134](https://doi.org/10.1002/cpa.3160170106), Theorem 1, pp. 102–103.
- [J. Moser, Correction to 'A Harnack inequality for parabolic differential equations', *Comm. Pure Appl. Math.* 20 (1967), 231–236](https://doi.org/10.1002/cpa.3160200107).
