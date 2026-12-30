# Agnostic PAC learning by approximate empirical risk minimization

Let $Z$ be a measurable space of examples, $C$ a nonempty hypothesis class
and $\ell$ a real loss nonnegative on $C\times Z$. Suppose $C$ has the
uniform convergence property with sample complexity $m^{UC}$.

Then $C$ is agnostic PAC learnable over all probability distributions on
$Z$, even if some samples have no empirical risk minimizer. For each
$\varepsilon,\delta\in(0,1)$ a sufficient sample size is

$$
m=\max\{1,m^{UC}(\varepsilon/4,\delta)\}.
$$

At this size there is a rule $A\colon Z^m\to C$ with empirical risk
$L_S(A(S))\le L_S(h)+\varepsilon/2$ for every sample $S$ and every $h\in C$.
For each distribution $D$ the losses of all class members and all outputs
are integrable and nonnegative under $D$. The samples on which the expected
risk $L_D(A(S))$ exceeds $\inf_{h\in C}L_D(h)+\varepsilon$ have outer
measure at most $\delta$ under the product law $D^m$.

## Depends on

- [Uniform convergence property and eps-representative samples](uniform-convergence-property-and-eps-representative-samples.md)
- [Agnostic PAC learnability for a general loss](../agnostic-pac-learning/is-agnostic-paclearnable.md)
- [Fixed-sample agnostic PAC learner for a general loss](../agnostic-pac-learning/is-agnostic-paclearner-for.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

- [Existence of approximate empirical risk minimizers on all samples](existence-of-approximate-erm-rules.md)
- [Failure bound for approximate empirical risk minimization](failure-bound-for-approximate-erm.md)

## Expansion

Check the use of $\varepsilon/2$ for both the optimization tolerance and
the accuracy parameter of the failure bound. Verify that the sample size
is positive even when the uniform convergence bound is zero and that one
rule for the given accuracy and confidence works for every distribution.

## Related topics

- [Uniform convergence implies ERM is an agnostic PAC learner](uniform-convergence-implies-erm-is-an-agnostic-pac-learner.md), for exact minimizers

## Sources

The result is derived here from the linked uniform convergence and
agnostic PAC definitions.
