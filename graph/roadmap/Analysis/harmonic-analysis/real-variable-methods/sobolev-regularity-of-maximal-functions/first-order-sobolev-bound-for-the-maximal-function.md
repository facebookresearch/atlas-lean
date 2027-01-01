# First-order Sobolev bound for the maximal function

Let $n\ge 1$, $1<p<\infty$ and let $M$ be the centered Hardy–Littlewood maximal operator on $\mathbb R^n$. For every real $u\in W^{1,p}(\mathbb R^n)$ the maximal function $Mu$ belongs to $W^{1,p}(\mathbb R^n)$, and there is a finite constant $C(n,p)$, independent of $u$, such that

$$
\|Mu\|_{W^{1,p}(\mathbb R^n)}\le C(n,p)\,\|u\|_{W^{1,p}(\mathbb R^n)}.
$$

The norm used here is $(\|u\|_{L^p}^p+\|\nabla u\|_{L^p}^p)^{1/p}$ with Euclidean length for the weak gradient. Membership is understood up to equality almost everywhere.

## Depends on

- [Centered maximal function on Euclidean space](centered-maximal-function-on-euclidean-space.md): the supremum is over open balls centered at the evaluation point.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): both the function and its first weak derivatives are in $L^p$.
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): the components of the weak gradient are distributional first partial derivatives.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norms of the function and of the Euclidean length of its gradient enter the Sobolev norm.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): representatives may differ on a Lebesgue-null set.

## Proof depends on

- [Strong $L^p$ bound for centered maximal averages](../level-set-bounds-for-centered-maximal-averages/strong-lp-bound-for-centered-maximal-averages.md): the $L^p$ estimate for $M$ and finiteness almost everywhere.
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): translation invariance of Lebesgue null sets.
- [Differences of finite maximal values under translation](differences-of-finite-maximal-values-under-translation.md): pointwise control of increments of $Mu$ by maximal averages of increments of $u$.
- [Interior $L^p$ bound for Sobolev difference quotients](../../../function-spaces/sobolev-characterization-by-difference-quotients/interior-lp-bound-for-sobolev-difference-quotients.md): a uniform bound on the vector of coordinate quotients of $u$ on every ball, for every nonzero step in the whole-space case.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): convergence of nonnegative integrals over increasing balls exhausting $\mathbb R^n$.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): an $L^p$ bound for a finite sum of coordinate magnitudes.
- [Bounded difference quotients give a weak gradient](../../../function-spaces/sobolev-characterization-by-difference-quotients/bounded-difference-quotients-give-a-weak-gradient.md): first-order Sobolev membership and a weak gradient norm bound from uniform whole-space bounds on the vector of difference quotients.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.1, “Maximal operator on Sobolev spaces”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=126), Department of Mathematics, Aalto University, 2026, Theorem 5.4, inequality (5.5) and its difference-quotient proof, printed p. 123; Theorem 5.3(2), p. 122, and §2.5, Theorem 2.32, pp. 51–54.

## Related topics

- [$L^p$ bound for the dyadic maximal function](../dyadic-maximal-function/lintegral-rpow-dyadic-maximal-function-l.md): the one-dimensional dyadic estimate is not the strong bound for centered Euclidean balls used here.
- [Endpoint weak gradient of the centered disk maximal function, as a statement](../../../function-spaces/centered-disk-maximal-sobolev-endpoint.md): the planar $p=1$ weak-gradient question is a different assertion, not a case of this estimate.
