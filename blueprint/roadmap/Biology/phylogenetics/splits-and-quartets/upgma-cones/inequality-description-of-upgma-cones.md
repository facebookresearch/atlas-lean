# Inequality description of UPGMA cones

Which inputs make UPGMA return a given ranked tree? This page describes, for a fixed maximal chain of the partition lattice, the set of dissimilarity maps on which UPGMA returns that chain, as the solution set of a system of linear inequalities.

Let $d \in \mathbb{R}_{\ge 0}^{\binom{n}{2}}$ be a dissimilarity map on $[n] = \{1,\dots,n\}$. UPGMA starts from the partition $\pi_n = 1|2|\cdots|n$ and, for $i = n-1,\dots,1$, merges the two blocks $\lambda,\lambda'$ of $\pi_{i+1}$ that minimize the average linkage

$$
\bar d(\lambda,\lambda') = \frac{1}{|\lambda|\,|\lambda'|} \sum_{x \in \lambda,\ y \in \lambda'} d(x,y),
$$

which is what its weighted update of cluster distances computes. The output is a maximal chain $C = \pi_n \lessdot \pi_{n-1} \lessdot \cdots \lessdot \pi_1$ in the partition lattice $\Pi_n$, equivalently a rooted binary tree with a ranking of its internal nodes. Here $\pi_s$ has $s$ blocks, written $\pi_s = \lambda_1^s|\cdots|\lambda_s^s$, and $\pi_{s} \lessdot \pi_{s-1}$ means that $\pi_{s-1}$ is obtained from $\pi_s$ by merging two blocks. Let $\mathcal{P}(C)$ be the closure of the set of $d$ for which UPGMA returns $C$ (the **UPGMA cone** of $C$).

At step $i$, $\lambda_j^{i+1},\lambda_k^{i+1}$ are the two blocks of $\pi_{i+1}$ that are merged in $\pi_i$, and $\lambda,\lambda'$ ranges over the other pairs of distinct blocks of $\pi_{i+1}$. A cone is pointed when it contains no line.

**Proposition.** For each maximal chain $C$, $\mathcal{P}(C)$ is a pointed polyhedral cone, cut out by $d \ge 0$ and, for each step $i$, the linear inequalities $\bar d(\lambda_j^{i+1},\lambda_k^{i+1}) \le \bar d(\lambda,\lambda')$ for the merged pair $\lambda_j^{i+1},\lambda_k^{i+1}$ and every other pair of blocks of $\pi_{i+1}$ (Proposition 3.2).

## Depends on

- [Average linkage between clusters](../splits-compatibility-ultrametrics-and-upgma/avg-dist.md)

## Proof depends on

- [Average linkage between clusters](../splits-compatibility-ultrametrics-and-upgma/avg-dist.md)

## Expansion

Each step of UPGMA compares averages of the original dissimilarities, so the condition that a given pair is merged at step $i$ is linear in $d$, and the set of inputs returning a chain is a polyhedral cone.

## Sources

- Ruth Davidson, Seth Sullivant, Polyhedral combinatorics of UPGMA cones, arXiv:1206.1621 (2012). <https://doi.org/10.48550/arXiv.1206.1621>. Published version: Advances in Applied Mathematics 50(2) (2013), 327–338, <https://doi.org/10.1016/j.aam.2012.10.002>; the result is stated in Theorem 3.1 and Proposition 3.2 of the arXiv version.
