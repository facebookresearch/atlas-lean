# Running time of DTL reconciliation repair

This page asks how long the repair algorithm for DTL reconciliations can take in the worst case. The algorithm pulls gene nodes up in the species tree until a maximum parsimony reconciliation becomes temporally feasible.

**Setting.** Let $G$ (gene tree) and $S$ (species tree) be rooted binary trees with a leaf map from $G$ to $S$. $|G|$ and $|S|$ are their numbers of nodes. $h_S$ is the height of $S$, which is the number of edges on a longest path from its root to a leaf.

A *DTL-scenario* maps every node $g$ of $G$ to a node $\mathcal M(g)$ of $S$. It labels internal nodes as speciations, duplications or transfers, and a transfer also names a takeoff and landing location. The scenario is subject to the usual consistency constraints.

On an undated species tree, maximum parsimony reconciliations (MPRs) are computable in $O(|G||S|)$ time. But they may be *temporally infeasible*: no dating of $S$ makes every transfer join contemporaneous lineages.

The *temporal feasibility graph* $F$ has the internal nodes of $S$ and $G$ as vertices. It has arcs for ancestor-before-descendant constraints in each tree, for each gene node relative to its associated species nodes, and for the contemporaneity of each transfer's takeoff and landing sites.

**Repair algorithm.** Start from an MPR. Repeatedly pick a gene node $g$ on a cycle of $F$ such that no other gene node on a cycle is mapped below $\mathcal M(g)$, and pull it up in $S$. It goes to the parent of $\mathcal M(g)$ if $g$ is a duplication or transfer, or to the edge above $\mathcal M(g)$ if it is a speciation. Then recompute $F$. Stop when $F$ is acyclic.

**Theorem.** The repair algorithm's worst-case running time is $O(|G|^3 h_S + |G|^2|S|h_S)$.

## Depends on

None.

## Proof depends on

- [Correctness of DTL reconciliation repair](correctness-of-dtl-reconciliation-repair.md)

## Expansion

A node can move at most $h_S$ times. So the number of iterations is at most $|I(G)| h_S$, where $I(G)$ is the set of internal nodes of $G$. Each iteration costs $O(|G|^2 + |G||S|)$ for cycle detection.

## Sources

- W. Ma, D. Smirnov and R. Libeskind-Hadas, "DTL reconciliation repair", *BMC Bioinformatics* (2017), Theorem 2. <https://doi.org/10.1186/s12859-017-1463-9> (PMC5374596)
