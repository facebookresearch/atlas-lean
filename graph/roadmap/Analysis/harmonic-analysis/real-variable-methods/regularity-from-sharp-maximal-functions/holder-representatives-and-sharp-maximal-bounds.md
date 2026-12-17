# Hölder representatives and sharp maximal bounds

Let $0<\beta\le1$ and let $f$ be real and locally integrable on $\mathbb R^n$. There exists a representative $v$ of $f$ and a finite $L$ such that

$$
|v(x)-v(y)|\le L|x-y|^\beta\qquad(x,y\in\mathbb R^n)
$$

if and only if the global fractional sharp maximal function $f^{\#}_\beta$ belongs to $L^\infty(\mathbb R^n)$. A representative agrees with $f$ Lebesgue-almost everywhere. This is global Hölder control of differences; it does not require $v$ itself to be bounded.

## Depends on

- [Fractional sharp maximal function](fractional-sharp-maximal-function.md): the oscillation is computed about the mean of the function over each ball.
- [Hölder continuity](../../../partial-differential-equations/singularity-formation-for-the-euler-equations/holder.md): the Hölder condition bounds differences at every pair of points.
- [Essential supremum of a function](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md): essential boundedness applies to the sharp maximal function, not to the representative.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): a representative may be changed on a null set.

## Proof depends on

- [Two-point bound from local mean oscillations](two-point-bound-from-local-mean-oscillations.md): outside a null set each truncated sharp function is bounded by the essential bound for the global one, giving a Hölder estimate there.
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): every nonempty open ball has positive Lebesgue measure, so the good set is dense; the Hölder estimate makes its values Cauchy along any sequence approaching a missing point, and taking real limits preserves that estimate.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): conversely average $v(y)-v(z)$ in $z$ and then in $y$ on one ball; two points in the ball of radius $r$ are at distance at most $2r$. The sharp function is measurable: at each fixed radius the scaled mean oscillation is continuous in the center, so its strict superlevel sets after taking the supremum are unions of open sets.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.5, “Pointwise estimates”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=152), Department of Mathematics, Aalto University, 2026, §5.5, Remark 5.50, pp. 149–150, for the equivalence with a Hölder representative. In the converse the author writes $C^{0,\beta}$; the displayed ball calculation uses only the Hölder difference inequality, not boundedness of the values (compare §3.3, p. 75). The dense-set extension and measurability details are supplied here.
- Pinned Mathlib: [extension from a dense set into a complete space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/UniformEmbedding.lean#L535 "Dense.extend_exists") gives the limits used for the representative. Taking limits of the same Hölder inequality preserves its constant.
