# Garnier-Giletti-Hamel-Roques theorem on the inside dynamics of pulled and pushed fronts

Decomposing a travelling front of positive speed into neutral fractions, fronts with $\int U^2e^{cx} < \infty$ (pushed) keep every nonzero fraction in a fixed positive proportion, while KPP-type fronts are carried by their leading edge and lose fractions absent from it.

Let $f \in C^1([0, 1])$ with $f(0) = f(1) = 0$ and let $U$ be a decreasing travelling front of $u_t = u_{xx} + f(u)$ with speed $c > 0$, $U(-\infty) = 1$, $U(+\infty) = 0$. Write $U = \sum_{i=1}^k v_i^0$ with continuous $v_i^0 \ge 0$, and let each fraction solve, in the moving frame, $\partial_t v_i = \partial_x^2 v_i + c\,\partial_x v_i + v_if(U)/U$, so that $\sum_i v_i(t) = U$ for all $t$. Call the front pushed if $\int_{\mathbb{R}} U(x)^2e^{cx}\,dx < \infty$. This holds (a) for bistable $f$ with $f'(0) < 0$, $f'(1) < 0$ and $\int_0^1 f > 0$, which forces $c > 0$ and decay of $U$ at rate $\lambda = (c + \sqrt{c^2 - 4f'(0)})/2 > c$; (b) for ignition-type $f$ vanishing on $[0, \theta]$, where $U$ decays like $e^{-cx}$; and (c) for monostable $f$ exactly when $U$ decays at an exponential rate $\lambda > c/2$. Standing bistable waves ($c = 0$) are excluded.

**Theorem (Garnier–Giletti–Hamel–Roques 2012).** Under the hypotheses above: (i) if $f(u) \le f'(0)u$ on $[0, 1]$ and $c \ge 2\sqrt{f'(0)}$, and $v_i^0 = 0$ on a half-line $[A, \infty)$, then $v_i(t, \cdot) \to 0$ locally uniformly as $t \to \infty$; (ii) if the front is pushed, then for every $i$, locally uniformly in $x \in \mathbb{R}$,

$$
v_i(t, x) \to p_i\,U(x), \qquad p_i = \frac{\int_{\mathbb{R}} v_i^0(y)\,U(y)\,e^{cy}\,dy}{\int_{\mathbb{R}} U(y)^2\,e^{cy}\,dy},
$$

with $p_i > 0$ whenever $v_i^0 \not\equiv 0$ and $\sum_i p_i = 1$. The weight $U(x)e^{cx}$ is the left null vector of the linearized operator, paired with the right null vector $U$, so $p_i$ is the projection of $v_i^0$ on the neutral mode. Pushed fronts preserve the initial diversity of a neutral marker, while in KPP-type fronts fractions absent from the leading edge die out.

## Depends on

None.

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Neutral-fraction decomposition of travelling fronts and the weighted integrability that defines pushed fronts
2. KPP-type case: comparison with the leading-edge dynamics for fractions supported away from the edge
3. Pushed case: weighted spectral gap and convergence to the projections on the neutral mode

## Sources

- [J. Garnier, T. Giletti, F. Hamel and L. Roques, *Inside dynamics of pulled and pushed fronts*, J. Math. Pures Appl. 98 (2012), 428-449](https://doi.org/10.1016/j.matpur.2012.02.005)
