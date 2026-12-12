# Counting components in labelled constructions

Let $B(z)$ be the EGF of a labelled class with no size-zero objects. For each labelled construction below, let $A(z,u)$ mark the number of components and let $S(z)$ be the EGF of the total component count over each size layer:

| Construction | $A(z,u)$ | $S(z)$ |
| --- | --- | --- |
| Sequence | $(1-uB(z))^{-1}$ | $B(z)(1-B(z))^{-2}$ |
| Set | $\exp(uB(z))$ | $B(z)\exp(B(z))$ |
| Cycle | $-\log(1-uB(z))$ | $B(z)(1-B(z))^{-1}$ |

Here $A\in\mathbb Q[u][[z]]$ and $S(z)=(\partial_u A)(z,1)$, coefficientwise. An empty sequence or set has component count zero; cycles are nonempty.

## Depends on

- [Exponential generating function of a marked class](../marked-generating-functions/exponential-marked-series.md)
- [Exponential generating function of a labelled class](../labelled-symbolic-method/exponential-generating-function.md)
- [Sequence construction on a labelled class](../labelled-symbolic-method/labelled-sequence-construction.md)
- [Set construction on a labelled class](../labelled-symbolic-method/labelled-set-construction.md)
- [Cycle construction on a labelled class](../labelled-symbolic-method/labelled-cycle-construction.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)
- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)

## Proof depends on

- [Marked generating function of a labelled sequence](marked-labelled-sequence-egf.md)
- [Marked generating function of a labelled set](marked-labelled-set-egf.md)
- [Marked generating function of a labelled cycle](marked-labelled-cycle-egf.md)
- [Generating function for total values of a parameter](../marked-generating-functions/cumulative-parameter-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Proposition III.6 and Figure III.13, p. 178](https://ac.cs.princeton.edu/home/AC.pdf).
