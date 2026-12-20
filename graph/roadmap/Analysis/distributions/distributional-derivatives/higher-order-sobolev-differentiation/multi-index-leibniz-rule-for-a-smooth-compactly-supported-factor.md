# Multi-index Leibniz rule for a smooth compactly supported factor

Let $\Omega\subseteq\mathbb R^n$ be open, $k\ge1$ an integer and $1\le p\le\infty$. Suppose $u\in W^{k,p}(\Omega)$ is real valued and $\eta\in C_c^\infty(\Omega)$ is real, with compact support contained in $\Omega$. Then $\eta u\in W^{k,p}(\Omega)$. For every $\alpha\in\mathbb N_0^n$ with $1\le |\alpha|=\sum_j\alpha_j\le k$,

$$
D^\alpha(\eta u)=\sum_{\beta\le\alpha}\binom{\alpha}{\beta}\,(D^\beta\eta)\,D^{\alpha-\beta}u
\qquad\text{Lebesgue-almost everywhere in }\Omega.
$$

Here $\beta\le\alpha$ means $\beta_j\le\alpha_j$ for every coordinate, and $\binom{\alpha}{\beta}=\prod_{j=1}^n\binom{\alpha_j}{\beta_j}$. The derivatives of $\eta$ are classical and those of $u$ and $\eta u$ are weak; order zero denotes the function itself.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Multi-indices of order at most `k`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/multi-indices.md)
- [Multi-index binomial coefficient](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/multi-choose.md)
- [Mixed partial derivative](../../../function-spaces/sobolev-embedding-theorem/mixed-deriv.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): for a test $\varphi$, the smooth product $\eta\varphi$ has compact support in $\Omega$. Test $D_j u$ against this product and expand its classical partial derivative; this gives $\int_\Omega \eta u\,\partial_j\varphi=-\int_\Omega(\eta D_j u+u\partial_j\eta)\varphi$.
- [Order and commutation of iterated weak partials](order-and-commutation-of-iterated-weak-partials.md): in the induction from $\delta$ to $\delta+e_j$ ($e_j$ is the $j$th unit multi-index), apply the first-order rule to each term. The multiplier $D^\sigma\eta$ is still a smooth test, and the weak factor $D^{\delta-\sigma}u$ still has one derivative available because $|\delta|<k$.
- [Pascal's rule for binomial coefficients](../../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/binomial-sums-of-fibonacci-and-lucas-numbers/choose-succ-int.md): collect terms with final multiplier index $\beta$: their coefficient is $\binom{\delta}{\beta}+\binom{\delta}{\beta-e_j}=\binom{\delta+e_j}{\beta}$ by Pascal’s identity in coordinate $j$, taking coefficients outside the index range as zero.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): each classical derivative of $\eta$ vanishes off its compact support and is bounded there by continuity.
- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): each term is a bounded factor times an $L^p$ weak derivative, hence belongs to $L^p(\Omega)$, including when $p=\infty$. This also applies to $\eta u$ itself.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): the resulting finite sum of $L^p$ functions is in $L^p$ for every exponent under consideration.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§1.3, Lemma 1.14(5), p. 9 and proof, pp. 10–11](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12); [§1.2, Definition 1.8 and exponent conventions, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).
