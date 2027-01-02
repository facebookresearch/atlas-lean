# A successful Pellet test gives strict domination on the unit circle

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Let $m\in\mathbb C$, let $r\in\mathbb R$ with $r>0$, and put $\Delta=\{z\in\mathbb C:|z-m|<r\}$. Define the coefficients $b_j\in\mathbb C$ for $0\le j\le n$ by

$$
F_\Delta(X)=F(m+rX)=\sum_{j=0}^{n}b_jX^j.
$$

For $k\in\{0,\ldots,n\}$ and $K\in\mathbb R$ with $K\ge1$, assume $T_k(\Delta,K,F)$ holds. Then for every $w\in\mathbb C$ with $|w|=1$,

$$
|F_\Delta(w)-b_kw^k|<|b_kw^k|.
$$

## Depends on

- [The strict coefficient test on a disk](coefficient-test.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Moving the coefficient test to the unit disk](unit-disk-test.md)

## Remarks

The normalized test gives $|b_k|>K\sum_{0\le j\le n,\,j\ne k}|b_j|$. On the unit circle, every $|w^j|$ equals one. The triangle inequality therefore bounds the left-hand side by the sum of the moduli of the other coefficients. This sum is strictly less than $|b_k|=|b_kw^k|$ because $K\ge1$.

This is a direct consequence of the coefficient comparison in the cited arXiv preprint, not a separately stated result there.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (2016), §1.1, p. 4, for coefficient dominance and the input convention; §2, p. 11, for $F_\Delta$; §3.1, p. 13, for the equivalence immediately preceding Theorem 1.
