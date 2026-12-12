# Bordewich-Semple NP-hardness of the hybridization number

Computing the hybridization number of two rooted binary phylogenetic trees, the minimum number of reticulations in a network displaying both, is NP-hard and APX-hard, although it equals the size of a maximum acyclic agreement forest minus one.

Let $T_1,T_2$ be rooted binary phylogenetic trees on the same leaf set $X$, each regarded as having its root joined to an extra leaf $\rho$. For a rooted phylogenetic network $N$ on $X$ with root $r$, its reticulation number is $r(N)=\sum_{v\ne r}(\deg^-(v)-1)$, and $h(T_1,T_2)$ is the minimum of $r(N)$ over networks displaying both trees. An agreement forest of $T_1,T_2$ is a partition of $X\cup\{\rho\}$ whose blocks induce identical, vertex-disjoint subtrees in both trees; it is acyclic if the inheritance digraph on the blocks, with an arc from a block $B$ to a different block $B'$ whenever the root of the subtree of $B$ is an ancestor of the root of the subtree of $B'$ in $T_1$ or in $T_2$ (no self-arcs), has no directed cycle. Let $m_a(T_1,T_2)$ be the minimum number of blocks of an acyclic agreement forest.

**Theorem (Bordewich–Semple, 2007).** Under the hypotheses above, computing $h(T_1,T_2)$ from $(T_1,T_2)$ is NP-hard and APX-hard, both results being proved in the cited paper; there $h(T_1,T_2)=m_a(T_1,T_2)-1$ by the acyclic agreement forest characterization:

$$
h(T_1,T_2)=\min_{N\ \text{displays}\ T_1,T_2} r(N)=m_a(T_1,T_2)-1 .
$$

The characterization by acyclic agreement forests is due to Baroni, Grünewald, Moulton and Semple (Bounding the number of hybridisation events for a consistent evolutionary history, Journal of Mathematical Biology 51 (2005)). Acyclic agreement forests differ from the plain maximum agreement forests that characterize rooted subtree-prune-and-regraft distance.

## Depends on

- [Agreement forests](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/rearrangement-and-tree-distances/is-agreement-forest.md)

## Proof depends on

- [Agreement forests](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/rearrangement-and-tree-distances/is-agreement-forest.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Hybridization number and its acyclic agreement forest characterization.
2. Reduction from rSPR distance / exact cover establishing NP-hardness.
3. Kernelization giving fixed-parameter tractability.

## Sources

- [M. Bordewich and C. Semple, *Computing the minimum number of hybridization events for a consistent evolutionary history*, Discrete Applied Mathematics (2007)](https://doi.org/10.1016/j.dam.2006.08.008)
