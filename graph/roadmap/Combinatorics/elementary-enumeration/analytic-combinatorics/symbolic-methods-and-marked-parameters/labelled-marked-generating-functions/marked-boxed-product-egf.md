# Marked generating function of a boxed labelled product

Let $B(z,\boldsymbol u)$ and $C(z,\boldsymbol u)$ be the exponential marked series of two labelled classes with label-compatible parameters in the same $\mathbb N^d$. The first class has no size-zero objects; the second may have them. Restrict the inherited parameter of their labelled product to the boxed product, which puts the composite's least label in the first factor. The exponential marked series is

$$A(z,\boldsymbol u)=\int_0^z (\partial_t B)(t,\boldsymbol u)C(t,\boldsymbol u)\,dt.$$

The integral is the formal primitive with zero constant coefficient over $\mathbb Q[u_1,\ldots,u_d]$: a term $g_k(\boldsymbol u)t^k$ gives $g_k(\boldsymbol u)z^{k+1}/(k+1)$.

## Depends on

- [Exponential generating function of a marked class](../marked-generating-functions/exponential-marked-series.md)
- [Inheritance of a parameter under labelled constructions](inherited-labelled-parameter.md)
- [Boxed product of labelled classes](../pointing-substitution-and-symmetry/boxed-labelled-product.md)

## Proof depends on

- [Exponential generating function of a boxed product](../pointing-substitution-and-symmetry/boxed-product-egf.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.7.2, boxed product and its marked integral, pp. 201–202](https://ac.cs.princeton.edu/home/AC.pdf), with the [authors’ errata for p. 201, line −2](https://ac.cs.princeton.edu/errata/). The erratum corrects the name of the factor that receives the least label; the unmarked definition already identifies that factor on p. 139. The marked integral is on p. 202.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.6.3, Theorem II.5 and Eq. (60), p. 139](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.5, p. 731 (formal derivatives and primitives)](https://ac.cs.princeton.edu/home/AC.pdf).
