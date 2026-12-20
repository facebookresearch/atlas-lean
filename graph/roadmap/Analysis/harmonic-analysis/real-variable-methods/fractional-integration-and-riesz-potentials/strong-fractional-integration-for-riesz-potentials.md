# Strong fractional integration for Riesz potentials

Let $0<\alpha<n$ and $1<p<n/\alpha$. Put $q=np/(n-\alpha p)$, equivalently $1/q=1/p-\alpha/n$. For each real $f\in L^p(\mathbb R^n)$ its Riesz potential is defined by an absolutely convergent integral almost everywhere and

$$
\|I_\alpha f\|_{L^q(\mathbb R^n)}\le C(n,\alpha,p)\,\|f\|_{L^p(\mathbb R^n)}.
$$

## Depends on

- [Euclidean Riesz potential](euclidean-riesz-potential.md): use the unnormalized Euclidean scalar kernel.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): Lebesgue measure gives the indicated norms.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the integral need not exist at every individual point.

## Proof depends on

- [Pointwise interpolation for Riesz potentials](pointwise-interpolation-for-riesz-potentials.md): apply the pointwise bound to $|f|$ and raise it to $q$: the exponent on $Mf$ is $q(1-\alpha p/n)=p$. The strong maximal inequality makes $Mf$ finite almost everywhere and controls its $L^p$ norm.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): the estimate for the nonnegative absolute potential yields absolute convergence almost everywhere and also bounds the signed potential.

## Expansion

Attach the strong $L^p$ estimate for the centered Hardy–Littlewood maximal operator (Theorem 5.3(2), p. 122) used in Theorem 5.17.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.2, “Representation formulas and Riesz potentials”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=132), Department of Mathematics, Aalto University, 2026, Theorem 5.17, printed pp. 129–130.
- For measurability, take a Borel representative and set the kernel to zero on the diagonal. Apply [measurability of a nonnegative parameter integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L145 "Measurable.lintegral_prod_right") to the nonnegative joint integrand, using positive and negative parts for signed data.

## Related topics

- [Positivity of the Newtonian interaction energy](../../../../Physics/relativity-and-mathematical-physics/quantum-foundations-and-state-reduction/newtonian-interaction-energy-positive.md): the three-dimensional Newtonian energy application uses the order-two potential, not a different exponent convention.
