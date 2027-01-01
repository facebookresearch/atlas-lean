# The strict coefficient test on a disk

Let $F\in\mathbb C[X]$ have degree $n\ge 2$ and leading coefficient $a_n$ with $1/4<|a_n|\le 1$. Let $m\in\mathbb C$ and $r>0$ be real, and write $\Delta=\{z\in\mathbb C:|z-m|<r\}$. Fix an integer $k$ with $0\le k\le n$ and a real number $K\ge 1$.

For each integer $j$ with $0\le j\le n$, let $F^{(j)}$ be the $j$-th derivative, with $F^{(0)}=F$, and set $c_j=F^{(j)}(m)r^j/j!$. For the tuple $c=(c_0,\ldots,c_n)$, let $S_k(c)$ be the sum of the magnitudes of all entries except $c_k$. The **Pellet test** $T_k(\Delta,K,F)$ holds exactly when

$$|c_k|>K S_k(c).$$

Equality does not pass the test.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Taylor expansion of an entire function](../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/has-sum-wiman-taylor-coefficient-mul-pow.md)
- [Sum of coefficient magnitudes with one index omitted](omitted-coefficient-sum.md)

## Remarks

The cited version is an arXiv preprint.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (2016), §3.1, Definition 1, equation (3), p. 12; §2, disk notation, p. 11; equation (1), p. 4.
