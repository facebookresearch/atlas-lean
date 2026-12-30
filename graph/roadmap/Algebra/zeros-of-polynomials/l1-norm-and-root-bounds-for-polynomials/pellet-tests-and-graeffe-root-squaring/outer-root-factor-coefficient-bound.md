# The outer root factor is close to its constant term

Let $F\in\mathbb C[X]$ have degree $n\ge2$, and let $k$ be an integer with $0\le k\le n$. Let $\Delta$ be the open disk with center $m\in\mathbb C$ and radius $r>0$. For real numbers $0<\alpha<1<\beta$, suppose $\Delta$ is $(\alpha,\beta)$-isolating for $k$ roots of $F$. List the remaining roots as $z_{k+1},\ldots,z_n$, counted with multiplicity, and put $u_j=(z_j-m)/r$ for $k<j\le n$. The larger disk is open, so $|u_j|\ge\beta$ and each $u_j$ is nonzero. Define

$$
B(X)=\prod_{j=k+1}^n(1-X/u_j)=\sum_{i=0}^{n-k} q_iX^i.
$$

Then $q_0=1$ and

$$
\sum_{i=1}^{n-k}|q_i|\le (1+\beta^{-1})^{n-k}-1.
$$

For $k=n$, the product is empty, $B=1$, and both sides of the inequality are zero.

## Depends on

- [Two concentric disks isolating a root cluster](isolating-disks.md)

## Proof depends on

- [Two concentric disks isolating a root cluster](isolating-disks.md)

## Proof

Multiplying the constant terms gives $q_0=1$. For an integer $1\le i\le n-k$, the coefficient $q_i$ is a sum of $\binom{n-k}{i}$ terms obtained by selecting $i$ linear terms from the factors. Each selected term contributes a reciprocal of modulus at most $\beta^{-1}$, so each product has modulus at most $\beta^{-i}$. Sum the resulting coefficient bounds and apply the binomial theorem.

## Remarks

This finite-product estimate is an auxiliary step for a direct proof of Corollary 1 in the cited preprint, not a separately stated result there. It uses the larger disk to control the roots outside the cluster.

## Sources

- R. Becker, M. Sagraloff, V. Sharma, and C. Yap, [*A Near-Optimal Subdivision Algorithm for Complex Root Isolation based on the Pellet Test and Newton Iteration*](https://arxiv.org/html/1509.06231v4), arXiv:1509.06231v4 (2016), §3.1, Definition 1, equation (4), and Corollary 1, p. 13, for the coefficient comparison and the isolation criterion to which this estimate applies.
