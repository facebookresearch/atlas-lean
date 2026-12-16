# Two-point bound from local mean oscillations

Let $f\in L^1_{\rm loc}(\mathbb R^n)$ be real and let $\beta>0$. There is a constant $C(n,\beta)$ and a Lebesgue-null set $E\subseteq\mathbb R^n$ such that, for every pair of distinct points $x,y\notin E$, with $d=|x-y|$,

$$
|f(x)-f(y)|\le C(n,\beta)\,d^\beta\bigl(f^{\#}_{\beta,4d}(x)+f^{\#}_{\beta,4d}(y)\bigr).
$$

The same exceptional set works for all pairs. Each sharp maximal function on the right uses only balls of radius less than $4d$.

## Depends on

- [Fractional sharp maximal function](fractional-sharp-maximal-function.md): the oscillation is computed about the mean of the function over each ball.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): all pairs are taken from the complement of one null set.

## Proof depends on

- [Almost every point is a Lebesgue point, for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-almost-everywhere/ae-tendsto-average-norm-sub.md): the linked theorem uses closed balls. Every Euclidean sphere of positive radius is Lebesgue-null, so their volumes and the integrals in the averages agree with those on the open balls here. Outside a single null set the averages tend to $f(x)$ as the radius decreases to zero.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bound the difference of nested-ball averages by the integral of an absolute deviation, using the volume ratio of the balls.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): telescoping along the radii $2^{-i}r$ gives a summable factor $2^{-i\beta}$. Here we take $r=3d/2$ instead of the printed $2d$, so $B(x,r)\subset B(y,2r)$ and all radii in both telescopes are strictly below $4d$.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.5, “Pointwise estimates”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=151), Department of Mathematics, Aalto University, 2026, §5.5, Lemma 5.48 and (5.49), pp. 148–149, for the stated cutoff and estimate. The proof below that display uses $r=2|x-y|$; the smaller starting radius in this page’s proof annotation enforces the strict cutoff directly.
- Pinned Mathlib: [Euclidean ball volume](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L308 "EuclideanSpace.volume_ball") supplies the volume ratio for the nested balls. For the null boundary see [the measure of a positive-radius sphere](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L519 "MeasureTheory.Measure.addHaar_sphere_of_ne_zero").
