# Tempered distribution

A tempered distribution on $\mathbb R^n$ is a continuous linear functional $T\colon\mathcal S(\mathbb R^n)\to\mathbb C$ on the Schwartz space: the smooth complex-valued functions $\varphi$ on $\mathbb R^n$ for which every $\sup_{x}|x^\alpha\partial^\beta\varphi(x)|$, with $\alpha,\beta$ multi-indices, is finite, topologised by this countable family of seminorms.

## Idea

Testing against Schwartz functions, which decay faster than any polynomial together with all their derivatives, lets one integrate against any locally integrable function of polynomial growth, and also handle objects that are not functions at all. Point evaluation gives the delta distribution; subtracting the value at the origin near a nonintegrable singularity gives finite parts, such as that of $1/|x|^2$ in the plane. The principal value of $1/x$ on the line is another singular example; the limit defining it [exists for every Schwartz function](../../cauchy-principal-value-exists.md). The Schwartz space has a complete metrizable topology on which differentiation is continuous, and this is what later lets every tempered distribution be differentiated.

## Statements

- [Tempered distribution](tempered-distribution.md)
- [Seminorms and the topology they generate](topology-generated-by-seminorms.md): the topology put on the Schwartz space.
- [Schwartz space](schwartz-space.md)
- [The Schwartz space is complete](schwartz-space-is-complete.md)
- [Partial derivatives are continuous linear operators on the Schwartz space](differentiation-is-continuous-on-schwartz-space.md)
- [Delta distribution](delta-distribution.md)
- [Regular tempered distributions of polynomially weighted integrable functions](regular-tempered-distribution.md)
- [A regular tempered distribution determines its function almost everywhere](regular-distribution-determines-function.md)
- [Finite part of $1/|x|^2$ in the plane](finite-part-of-inverse-square-in-the-plane.md): a singular example.

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, author-hosted chapter: [Chapter 11, §§11.1–11.2, pp. 287–293](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=1).
