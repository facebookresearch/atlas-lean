# UPGMA regions are not convex

UPGMA can return a rooted binary tree topology under several rankings of its internal nodes, so the set of inputs that return the topology is a union of several UPGMA cones. This page asks whether that union is a convex set.

Let $d \in \mathbb{R}_{\ge 0}^{\binom{n}{2}}$ be a dissimilarity map on $[n] = \{1,\dots,n\}$. UPGMA starts from the partition $\pi_n = 1|2|\cdots|n$ and, for $i = n-1,\dots,1$, merges the two blocks $\lambda,\lambda'$ of $\pi_{i+1}$ that minimize the average linkage

$$
\bar d(\lambda,\lambda') = \frac{1}{|\lambda|\,|\lambda'|} \sum_{x \in \lambda,\ y \in \lambda'} d(x,y),
$$

which is what its weighted update of cluster distances computes. The output is a maximal chain $C = \pi_n \lessdot \pi_{n-1} \lessdot \cdots \lessdot \pi_1$ in the partition lattice $\Pi_n$, equivalently a rooted binary tree with a ranking of its internal nodes. Here $\pi_s$ has $s$ blocks, and $\pi_{s} \lessdot \pi_{s-1}$ means that $\pi_{s-1}$ is obtained from $\pi_s$ by merging two blocks. Let $\mathcal{P}(C)$ be the closure of the set of $d$ for which UPGMA returns $C$ (the **UPGMA cone** of $C$), and $\mathcal{P}(T) = \bigcup \mathcal{P}(C)$ over the chains whose underlying tree is $T$ (the **UPGMA region** of $T$).

**Proposition.** UPGMA regions $\mathcal{P}(T)$ are not convex in general (Corollary 4.1).

## Depends on

- [Average linkage between clusters](../splits-compatibility-ultrametrics-and-upgma/avg-dist.md)

## Proof depends on

- [Extreme rays of UPGMA cones](extreme-rays-of-upgma-cones.md)

## Expansion

Since a tree topology is the union of the cones of all its rankings, two inputs returning the same topology under different rankings can have a convex combination returning a different topology, which gives non-convexity.

## Sources

- Ruth Davidson, Seth Sullivant, Polyhedral combinatorics of UPGMA cones, arXiv:1206.1621 (2012). <https://doi.org/10.48550/arXiv.1206.1621>. Published version: Advances in Applied Mathematics 50(2) (2013), 327–338, <https://doi.org/10.1016/j.aam.2012.10.002>; the result is stated in Corollary 4.1 of the arXiv version.
