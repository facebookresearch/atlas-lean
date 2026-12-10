# Comb trees minimize UPGMA cone extreme rays

Different maximal chains of the partition lattice give UPGMA cones with different numbers of extreme rays. This page asks which rooted tree topology has the UPGMA cone with the fewest extreme rays, for a fixed number $n$ of taxa.

Let $d \in \mathbb{R}_{\ge 0}^{\binom{n}{2}}$ be a dissimilarity map on $[n] = \{1,\dots,n\}$. UPGMA starts from the partition $\pi_n = 1|2|\cdots|n$ and, for $i = n-1,\dots,1$, merges the two blocks $\lambda,\lambda'$ of $\pi_{i+1}$ that minimize the average linkage

$$
\bar d(\lambda,\lambda') = \frac{1}{|\lambda|\,|\lambda'|} \sum_{x \in \lambda,\ y \in \lambda'} d(x,y),
$$

which is what its weighted update of cluster distances computes. The output is a maximal chain $C = \pi_n \lessdot \pi_{n-1} \lessdot \cdots \lessdot \pi_1$ in the partition lattice $\Pi_n$, equivalently a rooted binary tree with a ranking of its internal nodes. Here $\pi_s$ has $s$ blocks, written $\pi_s = \lambda_1^s|\cdots|\lambda_s^s$, and $\pi_{s} \lessdot \pi_{s-1}$ means that $\pi_{s-1}$ is obtained from $\pi_s$ by merging two blocks. Let $\mathcal{P}(C)$ be the closure of the set of $d$ for which UPGMA returns $C$ (the **UPGMA cone** of $C$). Its number of extreme rays is $\sum_{s=2}^{n} \prod_{a=1}^{s} |\lambda_a^{s}|^{\,s-1}$ ([Number of extreme rays of a UPGMA cone](number-of-extreme-rays-of-a-upgma-cone.md)).

The **comb** (caterpillar) topology on $[n]$ is the rooted binary tree whose maximal chain has, for each $s$, a partition $\pi_s$ with $s-1$ singleton blocks and one block of $n-s+1$ elements, so each merge joins one leaf to the one cluster with more than one element. This tree has a single ranking, so it has a single UPGMA cone.

**Proposition.** For each $n$, the comb (caterpillar) topology minimizes the number of extreme rays over all UPGMA cones (Corollary 4.3).

## Depends on

- [Average linkage between clusters](../splits-compatibility-ultrametrics-and-upgma/avg-dist.md)

## Proof depends on

- [Number of extreme rays of a UPGMA cone](number-of-extreme-rays-of-a-upgma-cone.md)
- [Extreme rays of UPGMA cones](extreme-rays-of-upgma-cones.md)

## Sources

- Ruth Davidson, Seth Sullivant, Polyhedral combinatorics of UPGMA cones, arXiv:1206.1621 (2012). <https://doi.org/10.48550/arXiv.1206.1621>. Published version: Advances in Applied Mathematics 50(2) (2013), 327–338, <https://doi.org/10.1016/j.aam.2012.10.002>; the result is stated in Corollary 4.3 of the arXiv version.
