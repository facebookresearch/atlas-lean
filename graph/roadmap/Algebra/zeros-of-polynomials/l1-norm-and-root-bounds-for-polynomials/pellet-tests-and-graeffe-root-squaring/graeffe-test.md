# Pellet’s test after shifting and squaring the roots

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$, with $m\in\mathbb C$ and $r>0$. Set $H(X)=F(m+rX)$ and take

$$N=\left\lceil\log_2(1+\log_2 n)\right\rceil+5.$$

For $0\le k\le n$, the Graeffe version $T_k^G(\Delta,K,F)$ tests index $k$ on the open unit disk for $H^{[N]}$. Writing $b_j$ for the coefficients of $H^{[N]}$, it succeeds precisely when $|b_k|>K\sum_{j\ne k}|b_j|$, with the sum over $0\le j\le n$. The exact test in Algorithm 2 takes $1\le K\le3/2$. It starts with the shifted and scaled polynomial, not with an iterate of $F$ about zero.

## Depends on

- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)
- [Moving the coefficient test to the unit disk](unit-disk-test.md)
- [The strict coefficient test on a disk](coefficient-test.md)

## Proof depends on

None; this is a definition.

## Expansion

Specify the ceiling in the iteration count and the strict comparison on the coefficients of the final transformed polynomial.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), §2 for the disk substitution; §3.2, (6) and Lemma 1, pp. 14–15, and Algorithm 2, p. 15. Equation (1), p. 4, applies to the input.
- R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, Journal of Symbolic Computation 86 (2018), 51–96 (not read; unverified)
