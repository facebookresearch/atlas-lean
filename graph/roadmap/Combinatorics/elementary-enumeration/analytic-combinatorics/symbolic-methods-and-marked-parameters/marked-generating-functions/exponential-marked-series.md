# Exponential generating function of a marked class

For the counting array $c_{n,\boldsymbol m}$ of a class with a fixed finite number $d\ge1$ of marks, the exponential marked series is formal in $t$ with coefficients in $R=\mathbb Q[u_1,\ldots,u_d]$:

$$H(t,\boldsymbol u)=\sum_{n\ge0} t^n P_n(\boldsymbol u),\qquad P_n=[t^n]H=\frac{1}{n!}\sum_{\boldsymbol m\in\mathbb N^d}c_{n,\boldsymbol m}\boldsymbol u^{\boldsymbol m},\qquad \boldsymbol u^{\boldsymbol m}=\prod_{j=1}^d u_j^{m_j}.$$

Each row has finite support, so $P_n$ is a polynomial.

## Depends on

- [Counting array for a parameter vector](marked-counting-array.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Eq. (15), p. 163, and Definition III.4, Eq. (16) (exponential case), p. 164](https://ac.cs.princeton.edu/home/AC.pdf).
