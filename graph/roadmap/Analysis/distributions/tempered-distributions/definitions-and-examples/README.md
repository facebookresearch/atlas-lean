# Tempered distributions: definitions and examples

A tempered distribution on $\mathbb R^n$ is a continuous linear functional $T\colon\mathcal S(\mathbb R^n)\to\mathbb C$ on the Schwartz space: the smooth complex-valued functions $\varphi$ on $\mathbb R^n$ for which every $\sup_{x}|x^\alpha\partial^\beta\varphi(x)|$, with $\alpha,\beta$ multi-indices, is finite, with the topology these quantities define.

## Idea

Testing against Schwartz functions, which decay faster than any polynomial together with all their derivatives, lets one integrate against locally integrable functions of polynomial growth at infinity. Point evaluation gives a distribution without integrating against a function. In two dimensions, subtracting the test function’s value at the origin inside the unit disk makes the finite-part integral converge. For a related one-dimensional example with real-valued tests, see [Existence of the Cauchy principal value of $\varphi(x)/x$](../../cauchy-principal-value-exists.md). The [Schwartz space](../../schwartz-space/README.md) topic explains why the test-function space is complete.

## Statements

- [Tempered distribution](tempered-distribution.md)
- [Schwartz functions and their seminorm topology](schwartz-space.md)
- [The Schwartz space is complete](schwartz-space-is-complete.md)
- [Partial derivatives are continuous linear operators on the Schwartz space](differentiation-is-continuous-on-schwartz-space.md)
- [Delta distribution](delta-distribution.md)
- [Regular tempered distributions of polynomially weighted integrable functions](regular-tempered-distribution.md)
- [A regular tempered distribution determines its function almost everywhere](regular-distribution-determines-function.md)
- [Finite part of $1/|x|^2$ in the plane](finite-part-of-inverse-square-in-the-plane.md): a singular example.

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, author-hosted chapter: [Chapter 11, §§11.1–11.2, pp. 287–293](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=1).
