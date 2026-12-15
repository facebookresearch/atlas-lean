# Labelled constructions with bounded component size

Let $B(z)$ be the EGF of a labelled class of positive-size components. For $b\ge0$, put $B_{\le b}(z)=\sum_{i=0}^b ([z^i]B)z^i$. Restrict each of the labelled sequence, set and cycle constructions to objects whose individual components have size at most $b$. Their EGFs in $\mathbb Q[[z]]$, respectively, are

$$(1-B_{\le b}(z))^{-1},\qquad \exp(B_{\le b}(z)),\qquad -\log(1-B_{\le b}(z)).$$

The empty sequence and set are included, and cycles are nonempty.

## Depends on

- [Exponential generating function of a labelled class](../labelled-symbolic-method/exponential-generating-function.md)
- [Sequence construction on a labelled class](../labelled-symbolic-method/labelled-sequence-construction.md)
- [Set construction on a labelled class](../labelled-symbolic-method/labelled-set-construction.md)
- [Cycle construction on a labelled class](../labelled-symbolic-method/labelled-cycle-construction.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)
- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)

## Proof depends on

- [Exponential generating function for labelled sequences](../labelled-symbolic-method/labelled-sequence-egf.md)
- [Exponential generating function for labelled sets](../labelled-symbolic-method/labelled-set-egf.md)
- [Exponential generating function for labelled cycles](../labelled-symbolic-method/labelled-cycle-egf.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.8.1, the largest-component restriction and truncation rule, pp. 214–215](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem II.1, labelled sequence, set and cycle rules, pp. 103–104](https://ac.cs.princeton.edu/home/AC.pdf).
