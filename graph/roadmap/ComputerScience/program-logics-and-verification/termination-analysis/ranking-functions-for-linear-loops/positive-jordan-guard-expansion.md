# Guard expansion for positive Jordan blocks

Consider the homogeneous loop $P_4$ with $r$ positive-eigenvalue Jordan blocks $J_b$ and $m$ guard rows. Use the guard matrices $B_b$, ordered index set $I$, factors $w_{\ell j}$ and collected coefficients $C_{k,(\ell,j)}$ defined in [Ordered terms of a Jordan loop guard](ordered-jordan-guard-terms.md). For any real initial state $z=(z_b)_{b=1}^r$ write $z(i)=(J_b^i z_b)_{b=1}^r$ for the state after $i$ applications of the update, whether or not the guard stays true.

For every integer $i\ge 0$ and every guard row $1\le k\le m$, the scalar tested against zero is

$$
\mathrm{Cond}_k(z(i))=
\left(\sum_{b=1}^r B_b J_b^i z_b\right)_k
=\sum_{(\ell,j)\in I}w_{\ell j}(i)\,C_{k,(\ell,j)}z.
$$

## Depends on

- [Ordered terms of a Jordan loop guard](ordered-jordan-guard-terms.md)

## Proof depends on

- [Iterates of a Jordan block with positive eigenvalue](positive-jordan-block-iterates.md)

## Sources

- A. Tiwari, [*Termination of Linear Programs*](https://www.csl.sri.com/users/tiwari/papers/cav04.pdf), CAV 2004, author's copy, §4, expansion of the $k$-th inequality using equation (1) and merging of repeated eigenvalues (PDF p. 8). Here $\mathrm{Cond}_k$ denotes the left side of the inequality, as in step (2) on PDF p. 9.
