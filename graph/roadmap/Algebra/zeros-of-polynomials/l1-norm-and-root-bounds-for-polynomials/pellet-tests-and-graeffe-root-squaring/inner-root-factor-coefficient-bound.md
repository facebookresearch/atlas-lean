# The inner root factor is close to its leading monomial

Let $F\in\mathbb C[X]$ have degree $n\ge2$, and let $k$ be an integer with $0\le k\le n$. Let $\Delta$ be the open disk with center $m\in\mathbb C$ and radius $r>0$. For real numbers $0<\alpha<1<\beta$, suppose $\Delta$ is $(\alpha,\beta)$-isolating for $k$ roots of $F$. List the roots in the disk of radius $\alpha r$ about $m$ as $z_1,\ldots,z_k$, counted with multiplicity, and put $u_j=(z_j-m)/r$ for $1\le j\le k$. Define the monic polynomial

$$
A(X)=\prod_{j=1}^k(X-u_j)=\sum_{i=0}^k p_iX^i.
$$

Then

$$
\sum_{i=0}^{k-1}|p_i|\le (1+\alpha)^k-1.
$$

For $k=0$, the polynomial is $1$ and the sum is empty, so both sides are zero.

## Depends on

- [Two concentric disks isolating a root cluster](isolating-disks.md)

## Proof depends on

- [Two concentric disks isolating a root cluster](isolating-disks.md)

## Proof

The inner disk condition gives $|u_j|<\alpha$ for every $j$. For an integer $1\le \ell\le k$, the coefficient $p_{k-\ell}$ is a sum of $\binom{k}{\ell}$ terms obtained by selecting $\ell$ constant terms from the linear factors. Each term has modulus at most $\alpha^\ell$. The triangle inequality and then the binomial theorem give the result by summing over $\ell$.

## Remarks

This finite-product estimate is an auxiliary step for a direct proof of Corollary 1 in the cited preprint, not a separately stated result there. Only the smaller disk is used in this estimate.

## Sources

- R. Becker, M. Sagraloff, V. Sharma, and C. Yap, [*A Near-Optimal Subdivision Algorithm for Complex Root Isolation based on the Pellet Test and Newton Iteration*](https://arxiv.org/html/1509.06231v4), arXiv:1509.06231v4 (2016), §3.1, Definition 1, equation (4), and Corollary 1, p. 13, for the coefficient comparison and the isolation criterion to which this estimate applies.
