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
- [The classes $L^2(0,T;H^1(U))$ and $L^\infty(0,T;L^2(U))$](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-lq-sobolev.md)
- [Weak spatial partial derivatives on $U_T$](../has-weak-spatial-partials.md)
- [Space-time test functions in $C_c^\infty(U_T)$](../is-space-time-test-function.md)
- [The $L^\infty$ space of coefficient fields](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Restriction of Lebesgue measure to each subcylinder](../../../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Essential supremum on $Q^-$ and its order dual, the essential infimum on $Q^+$](../../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)
- [Gaussian heat kernel](../../heat-equation/heat-kernel.md)

## Proof depends on

- [Space-time cylinder](../cylinder.md)
- [Sobolev space $H^1(U)$](../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Hölder's inequality with an essentially bounded factor](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md)
- [Weak gradients of Sobolev truncations](../../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/strong-approximation-by-symmetric-truncations.md)
- [Sobolev chain rule for $C^1$ functions with bounded derivative that vanish at zero](../../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/chain-rule-for-sobolev-compositions.md)
- [Zero extension of $H^1_0$ functions and their weak gradients](../../../../function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/isometry-of-zero-extension-for-zero-boundary-data.md)
- [Spatial Gagliardo–Nirenberg inequality with target exponent $2(n+2)/n$](../../../../function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-interpolation-inequality.md)
- [Poincaré–Wirtinger inequality on spatial balls](../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md)
- [Finite measure of bounded cylinders](../volume-cylinder-lt-top.md)
- [Large-exponent limit of $L^p$ norms on sets of finite measure](../../../../../MeasureTheory/lp-spaces/essential-supremum/norm-limits-and-endpoint-counterexamples/large-exponent-limit-with-a-finite-moment.md)
- [Positivity of the heat kernel](../../heat-equation/heat-kernel-pos.md)
- [The heat equation identity for the kernel](../../heat-equation/heat-kernel-has-deriv-at-time-eq-laplaci.md)

## Expansion

- Parabolic Caccioppoli inequalities for nonzero powers and the logarithm of $v = u + \varepsilon$, $\varepsilon > 0$, and the parabolic Sobolev embedding $L^\infty_t L^2_x \cap L^2_t H^1_x \hookrightarrow L^{2(n+2)/n}_{t,x}$ on cylinders over balls.
- Moser's local mean-value bounds, uniform in $\varepsilon$: an upper bound for $\operatorname*{ess\,sup}_{Q^-} v$ and a lower bound for $\operatorname*{ess\,inf}_{Q^+} v$ by constant multiples of the power means of orders $p$ and $-p$, respectively, on larger time-separated cylinders, for some $p > 0$.
- A time-lagged parabolic John–Nirenberg crossover estimate for $\log v$ on $Q^-$ and $Q^+$.

## Sources

- [J. Moser, A Harnack inequality for parabolic differential equations, *Comm. Pure Appl. Math.* 17 (1964), 101–134](https://doi.org/10.1002/cpa.3160170106), Theorem 1, pp. 102–103.
- [J. Moser, Correction to 'A Harnack inequality for parabolic differential equations', *Comm. Pure Appl. Math.* 20 (1967), 231–236](https://doi.org/10.1002/cpa.3160200107).
