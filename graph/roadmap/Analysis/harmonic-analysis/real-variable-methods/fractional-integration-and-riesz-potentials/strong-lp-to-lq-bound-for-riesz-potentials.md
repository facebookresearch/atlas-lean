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
- [Pointwise product of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md)
- [Measurability of the nonnegative part with extended values](measurable-nonnegative-part.md)
- [Measurability of a nonnegative parameter integral](measurability-of-a-nonnegative-parameter-integral.md)
- [Almost-everywhere equality in the lower integral](almost-everywhere-equality-in-the-lower-integral.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md)
- [Lower integral of a finite constant multiple](lower-integral-of-a-finite-constant-multiple.md)

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.2](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=132), Department of Mathematics, Aalto University, PDF of 20 September 2026, Theorem 5.17 and its proof, printed pp. 129–130, especially (5.18). For the kernel see [Remark 5.12, p. 127](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=130); for the centered maximal function and its strong bound see [§5.1, Definition 5.1 and Theorem 5.3(2), pp. 121–122](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=124).
- Mathlib, [measurability of a nonnegative parameter integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L145-L147 "Measurable.lintegral_prod_right"), for the positive and negative parts of the integrand.

## Related topics

- [Positivity of the Newtonian interaction energy](../../../../Physics/relativity-and-mathematical-physics/quantum-foundations-and-state-reduction/newtonian-interaction-energy-positive.md): the three-dimensional Newtonian energy application uses the order-two potential, not a different exponent convention.
