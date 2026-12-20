# The normalized form of the strict coefficient test

Let $F\in\mathbb C[X]$ have degree $n\ge 2$ and leading coefficient $a_n$ with $1/4<|a_n|\le 1$. Let $m\in\mathbb C$, let $r>0$ be real, and set $\Delta=\{z\in\mathbb C:|z-m|<r\}$. Fix an integer $k$ with $0\le k\le n$ and a real number $K\ge 1$. Write $F^{(j)}$ for the $j$-th derivative, with $F^{(0)}=F$.

If $F^{(k)}(m)=0$, then $T_k(\Delta,K,F)$ fails. If $F^{(k)}(m)\ne 0$, then $T_k(\Delta,K,F)$ holds if and only if

$$\sum_{0\le j<k}\left|\frac{F^{(j)}(m)}{F^{(k)}(m)}\,r^{j-k}\,\frac{k!}{j!}\right|+\sum_{k<j\le n}\left|\frac{F^{(j)}(m)}{F^{(k)}(m)}\,r^{j-k}\,\frac{k!}{j!}\right|<\frac{1}{K}.$$

Both sums range over integers. The first is empty for $k=0$ and the second is empty for $k=n$. The exponent $j-k$ is an integer, so negative powers of $r$ use its reciprocal.

## Depends on

- [The strict coefficient test on a disk](coefficient-test.md)

## Proof depends on

- [Sum of coefficient magnitudes with one index omitted](omitted-coefficient-sum.md) — the sum is nonnegative, so success requires $c_k\ne 0$. Split the sum at $k$ and divide by $K|c_k|$, where $c_k=F^{(k)}(m)r^k/k!$.

## Remarks

The cited version is an arXiv preprint.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (2016), §3.1, Definition 1, equations (3)–(4), p. 12.
