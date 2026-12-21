# Strong $L^p$ to $L^q$ bound for Riesz potentials

Let $n\ge1$ be an integer, $0<\alpha<n$ and $1<p<n/\alpha$. Put $q=np/(n-\alpha p)$, equivalently $1/q=1/p-\alpha/n$. For each real $f\in L^p(\mathbb R^n)$ its Riesz potential is defined by an absolutely convergent integral almost everywhere and

$$
\|I_\alpha f\|_{L^q(\mathbb R^n)}\le C(n,\alpha,p)\,\|f\|_{L^p(\mathbb R^n)}.
$$

The constant is finite and independent of $f$. All norms use Lebesgue measure and the potential has no normalizing factor.

## Depends on

- [Euclidean Riesz potential](euclidean-riesz-potential.md): use the unnormalized Euclidean scalar kernel.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): Lebesgue measure gives the indicated norms.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the integral need not exist at every individual point.

## Proof depends on

- [Pointwise interpolation for Riesz potentials](pointwise-interpolation-for-riesz-potentials.md): the absolute potential at points with finite centered maximal value.
- [Strong $L^p$ bound for centered maximal averages](../level-set-bounds-for-centered-maximal-averages/strong-lp-bound-for-centered-maximal-averages.md): all positive radii and open Euclidean balls centered at the evaluation point.
- [A nonnegative function with finite integral is finite almost everywhere](../../../../Probability/concentration-inequalities/markov-s-inequality/ae-lt-top.md)
- [Measurable representative for a countably generated target](../../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/measurable-function-version.md)
- [Measurability of distance on a product](measurability-of-distance-on-the-product.md)
- [Measurability of a fixed power](measurability-of-a-fixed-power.md)
- [Joint measurability of continuous multiplication](continuous-multiplication-is-jointly-measurable.md): use real multiplication before taking the two nonnegative parts.
- [Pointwise product of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md)
- [Measurability of the nonnegative part with extended values](measurable-nonnegative-part.md)
- [Measurability of a nonnegative parameter integral](measurability-of-a-nonnegative-parameter-integral.md)
- [Measurability of strict lower rays](measurable-strict-lower-rays.md): for the two measurable nonnegative integrals $P_+,P_-$ take the preimages of $[0,+\infty)$.
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): measurable maps pull back measurable sets to measurable sets.
- [Intersection of two measurable sets](intersecting-two-measurable-sets.md): form $A=\{P_+<+\infty\}\cap\{P_-<+\infty\}$.
- [The real projection on the extended nonnegative reals](extended-nonnegative-real-projection.md)
- [Composition of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md): apply the real projection to each of $P_+$ and $P_-$.
- [Joint measurability of continuous subtraction](continuous-subtraction-is-jointly-measurable.md): apply this on $\mathbb R$.
- [Pointwise difference of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/difference.md): subtract the two real projections.
- [Additivity of the integral when one function is measurable](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md): since $|h|=h_++h_-$, the lower integral of $|h|$ is $P_++P_-<+\infty$ on $A$, so the measurable integrand is integrable there.
- [Real integral from the two nonnegative parts](real-integral-from-two-nonnegative-integrals.md): on $A$ the integrand is integrable and the difference is the signed integral.
- [Measurability after setting a map to zero outside a measurable set](measurable-zero-extension-by-an-indicator.md): keep that difference on $A$ and set it to zero everywhere else.
- [Almost-everywhere equality in the lower integral](almost-everywhere-equality-in-the-lower-integral.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md)
- [Lower integral of a finite constant multiple](lower-integral-of-a-finite-constant-multiple.md)

## Sources

- Mathlib, [`Measurable.ennreal_toReal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/Real.lean#L340-L342) (the projection composed with a measurable function) and [`MeasurableSet.preimage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Basic.lean#L312-L313) (the two finiteness tests).
- Juha Kinnunen, [*Sobolev Spaces*, §5.2](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=132), Department of Mathematics, Aalto University, PDF of 20 September 2026, Theorem 5.17 and its proof, printed pp. 129–130, especially (5.18). For the kernel see [Remark 5.12, p. 127](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=130); for the centered maximal function and its strong bound see [§5.1, Definition 5.1 and Theorem 5.3(2), pp. 121–122](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=124).
- Mathlib, [measurability of a nonnegative parameter integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L145-L147 "Measurable.lintegral_prod_right"), for the positive and negative parts of the integrand.

## Related topics

- [Positivity of the Newtonian interaction energy](../../../../Physics/relativity-and-mathematical-physics/quantum-foundations-and-state-reduction/newtonian-interaction-energy-positive.md): the three-dimensional Newtonian energy application uses the order-two potential, not a different exponent convention.
