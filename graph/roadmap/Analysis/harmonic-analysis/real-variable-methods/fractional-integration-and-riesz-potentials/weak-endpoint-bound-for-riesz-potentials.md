# Weak endpoint bound for Riesz potentials

Let $0<\alpha<n$, put $q=n/(n-\alpha)$, and let $f\in L^1(\mathbb R^n)$ be real. At every threshold $t>0$,

$$
\left|\{x\in\mathbb R^n:|I_\alpha f(x)|\ge t\}\right|\le C(n,\alpha)\left(\frac{\|f\|_{L^1}}{t}\right)^q.
$$

Here the bars around the set denote Lebesgue measure. The same bound holds with a strict superlevel set. This is a weak endpoint bound, not an $L^q$ norm estimate.

## Depends on

- [Euclidean Riesz potential](euclidean-riesz-potential.md): use the unnormalized Euclidean scalar kernel.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): Lebesgue measure gives the indicated norms.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): measure the set where the potential exceeds a positive threshold.

## Proof depends on


- [Pointwise interpolation for Riesz potentials](pointwise-interpolation-for-riesz-potentials.md): at $p=1$ the power of the maximal function is $1/q$. For nonzero $f$, the strict $t$-superlevel set of the absolute potential is contained in a superlevel set of $Mf$ at height $c\,t^q\|f\|_1^{1-q}$, including points where $Mf=\infty$.
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md): apply the centered weak maximal estimate to the containing set. Applied to the positive potential and thresholds tending to infinity, the bound also shows absolute convergence almost everywhere.
- [Continuity of measures from below and from above](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md): let positive thresholds increase to $t$ from below. Their strict superlevel sets decrease to the non-strict superlevel set and the first has finite measure.
- [Superlevel measure comparison for Riesz potentials](riesz-potential-superlevel-comparison.md)
- [Weak type one bound for centered maximal averages](../level-set-bounds-for-centered-maximal-averages/weak-type-one-bound-for-centered-maximal-averages.md)

## Sources


- Juha Kinnunen, [*Sobolev Spaces*, §5.2, “Representation formulas and Riesz potentials”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=133), Department of Mathematics, Aalto University, 2026, Remark 5.19, printed pp. 130–131, including the non-strict superlevel set on p. 131.
- For measurability of nonnegative potentials used in the superlevel sets, use [measurability of a nonnegative parameter integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L145 "Measurable.lintegral_prod_right") on a Borel representative; changing the representative on a null set does not change the integrals.
- Juha Kinnunen, Sobolev Spaces, Department of Mathematics, Aalto University, 2026 version, §5.1, Theorem 5.3(1), printed p. 122, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf.

## Related topics

- [Weak type (1,1) of the dyadic maximal function](../dyadic-maximal-function/dyadic-maximal-function-mul-volume-le-li.md): the dyadic weak estimate is for another maximal operator; it does not supply the centered estimate on Euclidean space.
