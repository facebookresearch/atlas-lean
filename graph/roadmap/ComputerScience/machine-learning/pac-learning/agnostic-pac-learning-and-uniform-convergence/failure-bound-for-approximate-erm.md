# Failure bound for approximate empirical risk minimization

Let $Z$ be a measurable space, $C$ a nonempty hypothesis class and $\ell$
a real loss nonnegative on $C\times Z$. Write $L_S$ and $L_D$ for empirical
and expected risk. Suppose $C$ has the uniform convergence property with
sample complexity $m^{UC}$. Take $\varepsilon,\delta\in(0,1)$, $\eta\ge 0$
and an integer $m\ge 1$ with $m\ge m^{UC}(\varepsilon/2,\delta)$.

Let $A\colon Z^m\to C$ satisfy $L_S(A(S))\le L_S(h)+\eta$ for every sample
$S\in Z^m$ and every $h\in C$. For every probability distribution $D$ on
$Z$, the losses $\ell(h,\cdot)$ for $h\in C$ are integrable under $D$.
This includes the loss of every output $A(S)$, even for tuples $S$ in
null sets. With $(D^m)^*$ denoting the outer measure of the product law
of $m$ independent draws from $D$,

$$
(D^m)^*\!\left(\left\{S\in Z^m :
 L_D(A(S))>\inf_{h\in C}L_D(h)+\varepsilon+\eta
\right\}\right)\le\delta.
$$

Neither the rule nor its failure set needs to be measurable. The risk
infimum need not be attained.

## Depends on

- [Uniform convergence property and eps-representative samples](uniform-convergence-property-and-eps-representative-samples.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)
- [Approximation-estimation (bias-complexity) decomposition](approximation-estimation-decomposition.md)

## Proof depends on

- [Approximate empirical risk minimization on a representative sample](approximate-erm-on-a-representative-sample.md)
- [Lower bounds pass to the infimum](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/lower-bounds-pass-to-the-infimum.md)
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)

## Expansion

Check that the measurable event of $\varepsilon/2$-representative samples
has positive probability and supplies integrability for the whole class.
Verify the comparison with the infimum and the inclusion of the strict
failure set in the complement of this event.

## Sources

The result is derived here using the linked definitions of risk and
uniform convergence.
