# Exponential generating function for labelled cycles

Let $F(t)$ be the EGF of a labelled class $X$ with $X_0=\varnothing$. The EGF for cycles over $X$ of all positive lengths is

$$\sum_{k\ge1}\frac{F(t)^k}{k}=-\log(1-F(t)).$$

Here the logarithm is formal, taken at the series $1-F(t)$ with constant coefficient one.

## Depends on

- [Labelled combinatorial class](labelled-class.md)
- [Cycle construction on a labelled class](labelled-cycle-construction.md)
- [Exponential generating function of a labelled class](exponential-generating-function.md)
- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)

## Proof depends on

- [Exponential generating function for labelled cycles of fixed length](labelled-cycle-fixed-length-egf.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009: §II.2.1, p. 103 (sum over positive lengths and logarithm of the reciprocal); Theorem II.1, p. 104 (unrestricted cycle formula); Appendix A.5, p. 731 (formal logarithm and substitution).
