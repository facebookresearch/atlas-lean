# D-separation in a structured belief network

Let $(V,E,F)$ be a structured belief network, with deterministic nodes $F$. Let $X,Y,Z$ be
arbitrary subsets of $V$, possibly empty or overlapping. Write $D_Z$ for the nodes determined
by $Z$.

A simple trail from $X$ to $Y$ is a sequence of distinct nodes starting in $X$ and ending in
$Y$, with an edge in either direction between consecutive nodes. It is **active** given $Z$
when both conditions hold:

- At each collider, where the two trail edges point into the same node $v$, either $v \in Z$ or a directed path of positive length leads from $v$ to a node in $Z$.
- All other nodes, including both endpoints, lie outside $D_Z$.

A single node of $X \cap Y$ counts as a trail and is active precisely when it lies outside
$D_Z$. The set $Z$ **D-separates** $X$ from $Y$ if there is no active trail between them.

When $F = \varnothing$ and $X$, $Y$, $Z$ are pairwise disjoint, $D_Z = Z$ and D-separation is
[d-separation](../causal-bayesian-networks/dseparated.md).

## Depends on

- [Acyclic directed graph](../../../graph-algorithms/traversal-and-connectivity/topological-sorting/is-acyclic.md)
- [Directed paths](../../../../GraphTheory/directed-graphs/connectivity-of-directed-graphs/is-directed-path.md)
- [Functional determination in a belief network](functional-determination.md)

## Sources

- R. D. Shachter, [*Bayes-Ball: The Rational Pastime (for Determining Irrelevance and Requisite Information in Belief Networks and Influence Diagrams)*](https://arxiv.org/pdf/1301.7412v1), UAI 1998, §2.2, p. 481 and §2.4, p. 482 (active paths and D-separation, including coincident endpoints).
- D. Geiger, T. Verma and J. Pearl, [*Identifying Independence in Bayesian Networks*](https://ftp.cs.ucla.edu/pub/stat_ser/r116-reprint.pdf), Networks 20 (1990), §3, pp. 513–514 (d-separation for disjoint sets).
