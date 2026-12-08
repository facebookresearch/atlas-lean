# Extreme rays of UPGMA cones

A UPGMA cone is a pointed polyhedral cone, so its extreme rays generate it. This page names the extreme rays of the cone of a maximal chain of the partition lattice, in terms of combinatorial objects attached to the partitions in the chain.

Let $d \in \mathbb{R}_{\ge 0}^{\binom{n}{2}}$ be a dissimilarity map on $[n] = \{1,\dots,n\}$. UPGMA starts from the partition $\pi_n = 1|2|\cdots|n$ and, for $i = n-1,\dots,1$, merges the two blocks $\lambda,\lambda'$ of $\pi_{i+1}$ that minimize the average linkage

$$
\bar d(\lambda,\lambda') = \frac{1}{|\lambda|\,|\lambda'|} \sum_{x \in \lambda,\ y \in \lambda'} d(x,y),
$$

which is what its weighted update of cluster distances computes. The output is a maximal chain $C = \pi_n \lessdot \pi_{n-1} \lessdot \cdots \lessdot \pi_1$ in the partition lattice $\Pi_n$, equivalently a rooted binary tree with a ranking of its internal nodes. Here $\pi_s$ has $s$ blocks, written $\pi_s = \lambda_1^s|\cdots|\lambda_s^s$, and $\pi_{s} \lessdot \pi_{s-1}$ means that $\pi_{s-1}$ is obtained from $\pi_s$ by merging two blocks. Let $\mathcal{P}(C)$ be the closure of the set of $d$ for which UPGMA returns $C$ (the **UPGMA cone** of $C$). An extreme ray of a pointed polyhedral cone is a ray $\{t v : t \ge 0\}$, with $v \ne 0$ in the cone, such that $v$ is not a sum of two vectors of the cone that are not both on that ray.

A **traversal** of a partition $\pi_s = \lambda_1|\cdots|\lambda_s$ is a set $F$ of $\binom{s}{2}$ pairs containing exactly one pair $\{x,y\}$ with $x \in \lambda_a$, $y \in \lambda_b$ for each pair of blocks $a \ne b$; its induced vector $v(F) \in \mathbb{R}^{\binom{n}{2}}$ has entry $|\lambda_a|\,|\lambda_b|$ at each such pair and $0$ elsewhere. For $s = 1$ the only traversal is empty and its induced vector is $0$, so only the partitions $\pi_s$ with $2 \le s \le n$ contribute.

**Theorem.** For a maximal chain $C$ in $\Pi_n$, the extreme rays of $\mathcal{P}(C)$ are the vectors $v(F)$ for traversals $F$ of the partitions $\pi_s$ in $C$ with $2 \le s \le n$: each such $v(F)$ spans an extreme ray of $\mathcal{P}(C)$, and every extreme ray of $\mathcal{P}(C)$ is spanned by one of them (Theorem 3.6, stated more generally for partial chains starting at $\pi_n$).

## Depends on

- [Average linkage between clusters](../splits-compatibility-ultrametrics-and-upgma/avg-dist.md)

## Proof depends on

- [Inequality description of UPGMA cones](inequality-description-of-upgma-cones.md)

## Expansion

The extreme-ray description is proved by induction along the chain, projecting the cone for the first merge onto the cone of the remaining chain through a coordinate substitution (Proposition 3.8, Lemma 3.10).

## Sources

- Ruth Davidson, Seth Sullivant, Polyhedral combinatorics of UPGMA cones, arXiv:1206.1621 (2012). <https://doi.org/10.48550/arXiv.1206.1621>. Published version: Advances in Applied Mathematics 50(2) (2013), 327–338, <https://doi.org/10.1016/j.aam.2012.10.002>; the result is stated in Theorem 3.6 of the arXiv version.
