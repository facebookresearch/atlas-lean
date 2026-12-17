# Counting components of a prescribed size

Let $B(z)=\sum_{n\ge1}b_n z^n/n!$ be the EGF of a labelled class of positive-size objects. Fix $r\ge1$. For each labelled construction below, let $A(z,u)$ mark the number of components of size $r$ and let $S(z)$ be the EGF of the total of that statistic over each size layer. Put $D(z)=b_r z^r/r!$ and $H(z,u)=B(z)+(u-1)D(z)$.

| Construction | $A(z,u)$ | $S(z)$ |
| --- | --- | --- |
| Sequence | $(1-H(z,u))^{-1}$ | $D(z)(1-B(z))^{-2}$ |
| Set | $\exp(H(z,u))$ | $D(z)\exp(B(z))$ |
| Cycle | $-\log(1-H(z,u))$ | $D(z)(1-B(z))^{-1}$ |

Here $A\in\mathbb Q[u][[z]]$ and $S(z)=(\partial_u A)(z,1)$, coefficientwise.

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

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Note III.12, p. 179 (mark for a prescribed component size)](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem III.2 and Eq. (29), p. 175 (composition with the reweighted input)](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Proposition III.6 and Fig. III.13, p. 178 (component marks and totals)](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.2.1 and Note III.2, p. 159 (total from the mark derivative)](https://ac.cs.princeton.edu/home/AC.pdf).
