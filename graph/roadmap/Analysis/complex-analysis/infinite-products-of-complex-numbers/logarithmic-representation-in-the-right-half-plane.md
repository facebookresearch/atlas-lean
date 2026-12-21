# The logarithmic series of an absolutely convergent product

Let $a_n\in\mathbb C$ for $n\ge1$. If $\prod_{n\ge1}(1+a_n)$ converges absolutely, its complex partial products converge. If in addition $\operatorname{Re} a_n>-1$ for every $n$, then the series of principal logarithms $\sum_{n\ge1}\operatorname{Log}(1+a_n)$ converges absolutely and

$$\prod_{n\ge1}(1+a_n)=\exp\!\left(\sum_{n\ge1}\operatorname{Log}(1+a_n)\right)\ne0.$$

## Depends on

- [Convergence and absolute convergence of a complex product](convergence-of-complex-partial-products.md): absolute convergence refers to the positive comparison product.
- [Principal logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md): the logarithm is the principal one, with value zero at one.
- [Normal convergence of a series of functions on a set](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/converges-normally-on.md): on a one-point set, normal convergence is precisely summability of the absolute values of the scalar terms.

## Proof depends on

- [Expansion of a product of affine linear polynomials](../../../Algebra/polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-eq-sum.md): the singleton terms of the positive finite expansion give $1+\sum_{n=1}^N |a_n|\le A_N$. Thus the sum of the nonnegative deviations is finite, and $a_n\to0$.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): the derivative of the principal logarithm at $1$ is $1$. Hence $|\operatorname{Log}(1+a_n)|\le 2|a_n|$ for sufficiently large $n$ (also when $a_n=0$).
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): exponentiation is continuous. For fixed $a$, differentiating $e^{a+t}e^{-t}$ gives zero.
- [A function with zero derivative on a region is constant](../cauchy-theory/cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): evaluating that constant at $t=0$ gives $e^{a+t}e^{-t}=e^a$. First take $a=0$ to get $e^t e^{-t}=1$; multiplying then gives the exponential addition law. Exponentiating the finite sum of the principal logarithms now gives the finite product. Its limit is the nonzero exponential of the limiting sum. For unrestricted factors, apply the argument to the tail and restore the finite initial product.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=195), v1.10 (November 5, 2026), §8.1, [Propositions 8.1.2–8.1.3](https://www.jirka.org/ca/ca.pdf#page=196), pp. 196–197.
