# First-order Sobolev bound for the maximal function

Let $1<p<\infty$ and let $M$ be the centered Hardy–Littlewood maximal operator on $\mathbb R^n$. For every real $u\in W^{1,p}(\mathbb R^n)$ the maximal function $Mu$ belongs to $W^{1,p}(\mathbb R^n)$, and there is a finite constant $C(n,p)$, independent of $u$, such that

$$
\|Mu\|_{W^{1,p}(\mathbb R^n)}\le C(n,p)\,\|u\|_{W^{1,p}(\mathbb R^n)}.
$$

The norm used here is $(\|u\|_{L^p}^p+\|\nabla u\|_{L^p}^p)^{1/p}$ with Euclidean length for the weak gradient. Membership is understood up to equality almost everywhere.

## Depends on

- [Centered maximal function on Euclidean space](centered-maximal-function-on-euclidean-space.md): the supremum is over open balls centered at the evaluation point.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): both the function and its first weak derivatives are in $L^p$.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norms of the function and of the Euclidean length of its gradient enter the Sobolev norm.

## Proof depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): with $u_h(y)=u(y+h)$ the translation identity is $(Mu)(x+h)=M(u_h)(x)$.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): comparing the averages at each radius and then taking suprema yields $|M(u_h)-Mu|\le M(u_h-u)$ almost everywhere.

## Expansion

Attach the strong $L^p$ estimate for the centered maximal operator (Theorem 5.3(2), p. 122) and the direct and converse integrated difference-quotient estimates used on $\mathbb R^n$ (Theorem 2.32(1),(3), pp. 51–54) in the proof of Theorem 5.4.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.1, “Maximal operator on Sobolev spaces”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=126), Department of Mathematics, Aalto University, 2026, Theorem 5.4, inequality (5.5) and its difference-quotient proof, printed p. 123; Theorem 5.3(2), p. 122, and §2.5, Theorem 2.32, pp. 51–54.

## Related topics

- [$L^p$ bound for the dyadic maximal function](../dyadic-maximal-function/lintegral-rpow-dyadic-maximal-function-l.md): the one-dimensional dyadic estimate is not the strong bound for centered Euclidean balls used here.
- [Endpoint weak gradient of the centered disk maximal function, as a statement](../../../function-spaces/centered-disk-maximal-sobolev-endpoint.md): the planar $p=1$ weak-gradient question is a different assertion, not a case of this estimate.
