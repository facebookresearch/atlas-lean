# Order-one Riesz kernel on finite-measure sets

Let $n\ge2$. There is a constant $C(n)$ such that for every Lebesgue-measurable $E\subseteq\mathbb R^n$ of finite measure and every $x\in\mathbb R^n$,

$$
\int_E \frac{dy}{|x-y|^{n-1}}\le C(n)|E|^{1/n}.
$$

No boundedness or regularity of $E$ is required.

## Depends on

- [Euclidean Riesz potential](euclidean-riesz-potential.md): use the unnormalized Euclidean scalar kernel.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): the set has finite Lebesgue measure.

## Proof depends on

- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md): when $|E|>0$, choose a ball centered at $x$ with the same volume. Subtracting the common intersection leaves equal measures inside and outside the ball.
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): on the part of $E$ outside the ball the kernel is at most $r^{1-n}$. On the part of the ball outside $E$ it is at least $r^{1-n}$ except possibly at its center, a Lebesgue-null singleton. The two parts have equal volume, so the integral over $E$ is no larger than that over the ball. Polar integration gives a constant times $r$; for $|E|=0$ the original integral is zero.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.2, “Representation formulas and Riesz potentials”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=130), Department of Mathematics, Aalto University, 2026, Lemma 5.14, printed pp. 127–128.
- For the equal-volume ball and the radial computation, see [volume of a Euclidean ball](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L308 "EuclideanSpace.volume_ball") and [integration of a radial function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L297 "MeasureTheory.integral_fun_norm_addHaar"). After translation to the origin, [radial integrability on a ball](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L274-L276) applies because the radial kernel times the Jacobian is one on $(0,r)$.
