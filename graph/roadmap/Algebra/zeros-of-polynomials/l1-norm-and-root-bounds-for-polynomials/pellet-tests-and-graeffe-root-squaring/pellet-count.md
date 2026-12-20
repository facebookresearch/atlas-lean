# A successful Pellet test counts roots with multiplicity

Let $F(X)=\sum_{j=0}^{n}a_jX^j\in\mathbb C[X]$ have degree $n\ge2$, with $1/4<|a_n|\le1$. For $m\in\mathbb C$ and $r\in\mathbb R$ with $r>0$, let $\Delta=\{z\in\mathbb C:|z-m|<r\}$ be the open disk of center $m$ and radius $r$. Let $k\in\{0,\ldots,n\}$ and $K\in\mathbb R$ with $K\ge1$. If the strict coefficient test $T_k(\Delta,K,F)$ holds, then the sum of the multiplicities of the distinct roots of $F$ in $\Delta$ is $k$. The sum is zero if there are no roots in the disk. Failure of the test does not rule out a count of $k$.

## Depends on

- [The strict coefficient test on a disk](coefficient-test.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [A successful Pellet test gives strict domination on the unit circle](pellet-unit-circle-domination.md)
- [A dominating monomial determines the root count in the unit disk](dominating-monomial-unit-disk-count.md)

## Remarks

Write $F_\Delta(X)=F(m+rX)$ and let $b_k$ be its coefficient of $X^k$. The first lemma gives the strict boundary comparison of $b_kX^k$ with the remainder $F_\Delta(X)-b_kX^k$. The second lemma then counts $k$ roots of $F_\Delta$ in the open unit disk, with multiplicity.

The affine map $w\mapsto m+rw$ bijects the open unit disk with $\Delta$, since $|m+rw-m|=r|w|$. If $z=m+rw$ is a root of $F$ of multiplicity $e$, write $F(X)=(X-z)^eH(X)$ with $H\in\mathbb C[X]$ and $H(z)\ne0$. Substitution gives $F_\Delta(X)=r^e(X-w)^eH(m+rX)$, and the factor $r^eH(m+rX)$ is nonzero at $X=w$. Thus the bijection preserves multiplicity.

The cited arXiv preprint states the count as a consequence of Pellet's theorem and refers elsewhere for a proof. The argument here uses Rouché's theorem instead.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (2016), §3.1, Theorem 1, p. 13; §1.1, equation (1), p. 4, for the input hypotheses; §2, p. 11, for the disk and affine substitution.
