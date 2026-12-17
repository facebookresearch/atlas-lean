# Small-step criterion for first-order Sobolev membership

Let $1<p<\infty$. A real measurable $u$ belongs to $W^{1,p}(\mathbb R^n)$ if and only if $u\in L^p(\mathbb R^n)$ and

$$
\limsup_{h\to0,\,h\ne0}\|D^h u\|_{L^p(\mathbb R^n;\mathbb R^n)}<\infty.
$$

The step $h$ ranges over real numbers of either sign. It is a bound on the norms of the coordinate difference quotients near zero; the hypothesis does not require a pointwise limit of those quotients.

## Depends on

- [Coordinate difference quotients on an open set](coordinate-difference-quotients-on-an-open-set.md): the vector is formed from one quotient for each coordinate, with denominator $h$.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md): first-order Sobolev membership on the whole space requires the function and its first weak derivatives in $L^p$.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use Lebesgue measure and the Euclidean length in the vector-valued norm.

## Proof depends on

- [Interior $L^p$ bound for Sobolev difference quotients](interior-lp-bound-for-sobolev-difference-quotients.md): exhaust the whole space by increasing balls in the forward estimate for each nonzero step.
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): the integrals of the $p$th powers over those balls increase to the integral over the whole space.
- [Bounded difference quotients give a weak gradient](bounded-difference-quotients-give-a-weak-gradient.md): the converse uses a bound on difference quotients to obtain the weak derivatives.
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md): every coordinate translate has the same $L^p$ norm as the input.
- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): away from $h=0$, the triangle inequality gives $\|D_j^h u\|_p\le 2\|u\|_p/|h|$. Summing over finitely many coordinates extends the small-step bound to all steps, so the whole-space converse applies.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §2.5, “Difference quotients”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=57), Department of Mathematics, Aalto University, 2026, Remark 2.33, printed p. 54, following Theorem 2.32.
