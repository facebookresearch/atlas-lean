# UPGMA cones do not form a fan

The UPGMA cones of all maximal chains of the partition lattice together cover the nonnegative orthant of dissimilarity maps. This page asks whether these cones fit together along their boundaries as a polyhedral fan.

Let $d \in \mathbb{R}_{\ge 0}^{\binom{n}{2}}$ be a dissimilarity map on $[n] = \{1,\dots,n\}$. UPGMA starts from the partition $\pi_n = 1|2|\cdots|n$ and, for $i = n-1,\dots,1$, merges the two blocks $\lambda,\lambda'$ of $\pi_{i+1}$ that minimize the average linkage

$$
\bar d(\lambda,\lambda') = \frac{1}{|\lambda|\,|\lambda'|} \sum_{x \in \lambda,\ y \in \lambda'} d(x,y),
$$

which is what its weighted update of cluster distances computes. The output is a maximal chain $C = \pi_n \lessdot \pi_{n-1} \lessdot \cdots \lessdot \pi_1$ in the partition lattice $\Pi_n$, equivalently a rooted binary tree with a ranking of its internal nodes. Here $\pi_s$ has $s$ blocks, and $\pi_{s} \lessdot \pi_{s-1}$ means that $\pi_{s-1}$ is obtained from $\pi_s$ by merging two blocks. Let $\mathcal{P}(C)$ be the closure of the set of $d$ for which UPGMA returns $C$ (the **UPGMA cone** of $C$).

A **face** of a polyhedral cone $P$ is $P$ itself or a set $P \cap \{x : c \cdot x = 0\}$ for a vector $c$ with $c \cdot x \ge 0$ for all $x \in P$. A **fan** is a family $\mathcal{F}$ of cones such that every nonempty face of a cone in $\mathcal{F}$ is in $\mathcal{F}$, and the intersection of two cones in $\mathcal{F}$ is a face of each of them. The UPGMA cones form a fan when the family made of the cones $\mathcal{P}(C)$, over all maximal chains $C$ of $\Pi_n$, together with all their nonempty faces is a fan; this holds exactly when any two UPGMA cones $\mathcal{P}(C_1)$, $\mathcal{P}(C_2)$ meet in a set that is a face of $\mathcal{P}(C_1)$ and a face of $\mathcal{P}(C_2)$.

**Proposition.** Let $n \ge 4$. Taken over all maximal chains $C$ of $\Pi_n$, the UPGMA cones do not form a fan in $\mathbb{R}^{\binom{n}{2}}$ (Corollary 4.2): there are maximal chains $C_1$, $C_2$ of $\Pi_n$ such that $\mathcal{P}(C_1) \cap \mathcal{P}(C_2)$ is not a face of $\mathcal{P}(C_1)$ or is not a face of $\mathcal{P}(C_2)$.

## Depends on

- [Average linkage between clusters](../splits-compatibility-ultrametrics-and-upgma/avg-dist.md)

## Proof depends on

- [Extreme rays of UPGMA cones](extreme-rays-of-upgma-cones.md)

## Expansion

The failure of the fan property is shown by an explicit pair of maximal chains in $\Pi_4$ whose cones meet in a set that is not a common face.

## Sources

- Ruth Davidson, Seth Sullivant, Polyhedral combinatorics of UPGMA cones, arXiv:1206.1621 (2012). <https://doi.org/10.48550/arXiv.1206.1621>. Published version: Advances in Applied Mathematics 50(2) (2013), 327–338, <https://doi.org/10.1016/j.aam.2012.10.002>; the result is stated in Corollary 4.2 of the arXiv version.
