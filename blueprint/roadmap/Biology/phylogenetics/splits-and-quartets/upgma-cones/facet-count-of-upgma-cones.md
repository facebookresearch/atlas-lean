# Facet count of UPGMA cones

UPGMA cones are polyhedral cones cut out by linear inequalities, with one family of inequalities for each merge step. This page asks how many facet-defining inequalities such a cone has, as a function of the number $n$ of taxa.

Let $d \in \mathbb{R}_{\ge 0}^{\binom{n}{2}}$ be a dissimilarity map on $[n] = \{1,\dots,n\}$. UPGMA starts from the partition $\pi_n = 1|2|\cdots|n$ and, for $i = n-1,\dots,1$, merges the two blocks $\lambda,\lambda'$ of $\pi_{i+1}$ that minimize the average linkage

$$
\bar d(\lambda,\lambda') = \frac{1}{|\lambda|\,|\lambda'|} \sum_{x \in \lambda,\ y \in \lambda'} d(x,y),
$$

which is what its weighted update of cluster distances computes. The output is a maximal chain $C = \pi_n \lessdot \pi_{n-1} \lessdot \cdots \lessdot \pi_1$ in the partition lattice $\Pi_n$, equivalently a rooted binary tree with a ranking of its internal nodes. Here $\pi_s$ has $s$ blocks, and $\pi_{s} \lessdot \pi_{s-1}$ means that $\pi_{s-1}$ is obtained from $\pi_s$ by merging two blocks. Let $\mathcal{P}(C)$ be the closure of the set of $d$ for which UPGMA returns $C$ (the **UPGMA cone** of $C$). It is the polyhedral cone cut out by $d \ge 0$ and the average-linkage inequalities of each merge step ([Inequality description of UPGMA cones](inequality-description-of-upgma-cones.md)). A valid inequality of the cone is facet-defining when the set where it holds with equality meets the cone in a face of dimension one less than the cone.

**Proposition.** For each maximal chain $C$ in $\Pi_n$, consider the cone $\mathcal{P}(C)$: it has $O(n^3)$ facet-defining inequalities (Proposition 3.3).

## Depends on

- [Average linkage between clusters](../splits-compatibility-ultrametrics-and-upgma/avg-dist.md)
- [Inequality description of UPGMA cones](inequality-description-of-upgma-cones.md)

## Proof depends on

- [Inequality description of UPGMA cones](inequality-description-of-upgma-cones.md)

## Sources

- Ruth Davidson, Seth Sullivant, Polyhedral combinatorics of UPGMA cones, arXiv:1206.1621 (2012). <https://doi.org/10.48550/arXiv.1206.1621>. Published version: Advances in Applied Mathematics 50(2) (2013), 327–338, <https://doi.org/10.1016/j.aam.2012.10.002>; the result is stated in Proposition 3.3 of the arXiv version.
