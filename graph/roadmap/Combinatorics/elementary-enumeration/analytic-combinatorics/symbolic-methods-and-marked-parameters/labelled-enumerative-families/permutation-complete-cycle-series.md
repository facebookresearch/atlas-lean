# Permutation series marked by all cycle lengths

For a permutation $\sigma$ of $[n]$, let $m_j(\sigma)$ count its cycles of length $j$, including fixed points at $j=1$. For independent indeterminates $u_j$ with $j\ge1$, the identity in $\mathbb Q[u_1,u_2,\ldots][[z]]$ is

$$\sum_{n\ge0}\frac{z^n}{n!}\sum_{\sigma\in\operatorname{Sym}([n])}\prod_{j=1}^{n} u_j^{m_j(\sigma)}
 =\exp\left(\sum_{j\ge1}u_j\frac{z^j}{j}\right).$$

The degree-$n$ coefficient uses only the first $n$ marks; the empty permutation contributes the constant $1$.

## Expansion

Relate the coefficients of Eq. (39), p. 187, to the cycle-type count in Eq. (40), p. 188, with fixed points included.

## Depends on

- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)
- [Full cycle type of a permutation of a finite set, fixed points included](../../../../../GroupTheory/permutation-groups/symmetric-groups/permutation-cycle-type.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.4.1, Eq. (36), p. 120](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.6, Eqs. (39)–(40) and Note III.22, pp. 187–188](https://ac.cs.princeton.edu/home/AC.pdf).
