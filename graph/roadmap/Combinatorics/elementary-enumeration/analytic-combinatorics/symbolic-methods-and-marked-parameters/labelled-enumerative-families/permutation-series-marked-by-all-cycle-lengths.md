# Permutation series marked by all cycle lengths

For a permutation $\sigma$ of $[n]$, let $m_j(\sigma)$ count its cycles of length $j$, including fixed points at $j=1$. For independent indeterminates $u_j$ with $j\ge1$, the identity in $\mathbb Q[u_1,u_2,\ldots][[z]]$ is

$$\sum_{n\ge0}\frac{z^n}{n!}\sum_{\sigma\in\operatorname{Sym}([n])}\prod_{j=1}^{n} u_j^{m_j(\sigma)}
 =\exp\left(\sum_{j\ge1}u_j\frac{z^j}{j}\right).$$

The degree-$n$ coefficient uses only the first $n$ marks; the empty permutation contributes the constant $1$.

## Depends on

- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)
- [Full cycle type of a permutation of a finite set, fixed points included](../../../../../GroupTheory/permutation-groups/symmetric-groups/permutation-cycle-type.md)

## Proof depends on

- [Permutation series with the first $d$ cycle lengths marked](permutation-series-with-finitely-many-cycle-marks.md)
- [Coefficients of the exponential via truncation](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/coeff-exp-of-constant-coeff-zero.md)
- Fix $n\ge0$ and put $d=\max(n,1)$. Every cycle of a permutation of $[n]$ has length at most $n$, so $m_j(\sigma)=0$ for $j>n$, and the degree-$n$ coefficient of the left side is that of the series of the finite-mark page for this $d$, read in $\mathbb Q[u_1,u_2,\ldots]$.
- On the right side the degree-$n$ coefficient of $\exp(w)$ depends only on the terms of $w$ of degree at most $n$. The exponent of the finite-mark page differs from $\sum_{j\ge1}u_jz^j/j$ only in terms of degree greater than $d\ge n$ (there $u_j$ is replaced by $1$), so the two right sides have the same degree-$n$ coefficient. This is also why only $u_1,\ldots,u_n$ occur in degree $n$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.4.1, Eq. (36), p. 120](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.6, Eqs. (39)–(40) and Note III.22, pp. 187–188](https://ac.cs.princeton.edu/home/AC.pdf).
