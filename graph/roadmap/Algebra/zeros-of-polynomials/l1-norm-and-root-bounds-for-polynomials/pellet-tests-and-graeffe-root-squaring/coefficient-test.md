# The strict coefficient test on a disk

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$, with $m\in\mathbb C$ and $r>0$. Choose $0\le k\le n$ integral and a real $K\ge1$. For $0\le j\le n$ let $c_j=F^{(j)}(m)r^j/j!$, where $F^{(0)}=F$. The **Pellet test** $T_k(\Delta,K,F)$ is the comparison

$$|c_k|>K\sum_{\substack{0\le j\le n\\ j\ne k}}|c_j|.$$

The distinguished term is omitted from the sum, and equality does not pass the test.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Taylor expansion of an entire function](../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/has-sum-wiman-taylor-coefficient-mul-pow.md)
- [L1 norm as a sum up to the degree](../l1-norm-eq-sum-range.md)

## Proof depends on

None; this is a definition.

## Expansion

Express the finitely many Taylor coefficients at the disk center and the sum of absolute values excluding the chosen index.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), Definition 1 and (3), p. 12; §2 for the disk and equation (1), p. 4, for the normalization.
- R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, Journal of Symbolic Computation 86 (2018), 51–96 (not read; unverified)
