# Non-density of positive powers in $L^1[0,1]$

Let $(\lambda_k)_{k\ge1}$ be a sequence of distinct positive real numbers satisfying

$$
\sum_{k=1}^\infty\frac{1}{\lambda_k}<\infty.
$$

The real linear span of the functions $x\mapsto x^{\lambda_k}$ is not dense in real $L^1([0,1],dx)$ for Lebesgue measure. Only finite linear combinations are used, with no constant adjoined.

The example $\lambda_k=\binom{k+1}{2}$ for $k\ge1$ has reciprocal sum $2$.

## Depends on

- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): the monomials with positive real exponents.
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md): finite real linear combinations.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norm with $p=1$.
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the restriction of $dx$ to the unit interval.
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): density means that the norm closure is the whole space.
- [Convergence of a series in order](../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): convergence of the reciprocal series by partial sums.

## Proof depends on

- [Derivatives and integrals of power laws](../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): primitives of the powers, with exponents shifted by one.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integration from zero to a variable upper endpoint.
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): control of the primitive error by the integral of the absolute error.
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): comparison on subintervals and the bound of the square integral by the squared uniform bound on an interval of length one.
- [Distance to a finite span of powers in $L^2[0,1]$](distance-to-a-finite-span-of-powers-in-l2.md): the target exponent is $1$ and the approximating exponents are $\lambda_k+1$.
- [Linear lower bound for the exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): control of the factors $1+3/\lambda_k$ in the reciprocal of the distance product.

## Related topics

- [Müntz–Szász theorem for integer exponents](muntz-szasz-nat.md): this concerns the uniform norm and includes the constant. An obstruction to uniform approximation alone does not give one in $L^1$.

## Sources

- P. Borwein and T. Erdélyi, [*The full Müntz theorem in $C[0,1]$ and $L_1[0,1]$*](https://people.tamu.edu/~terdelyi/papers-online/Fullmuntz.pdf), Journal of the London Mathematical Society (2) 54 (1996), 102–110, author version, §2, Theorem 2.3, p. 3, the necessary condition for density with exponents greater than $-1$; §4, pp. 10–11, for the integration step.
