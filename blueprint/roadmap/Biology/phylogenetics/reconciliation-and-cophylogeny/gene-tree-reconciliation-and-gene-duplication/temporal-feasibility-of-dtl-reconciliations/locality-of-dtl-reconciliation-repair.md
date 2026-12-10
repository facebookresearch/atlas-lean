# Locality of DTL reconciliation repair

This page asks which gene nodes the repair algorithm for DTL reconciliations can move. The algorithm pulls gene nodes up in the species tree until a maximum parsimony reconciliation becomes temporally feasible.

**Setting.** Let $G$ (gene tree) and $S$ (species tree) be rooted binary trees with a leaf map from $G$ to $S$. A *DTL-scenario* maps every node $g$ of $G$ to a node $\mathcal M(g)$ of $S$. It labels internal nodes as speciations, duplications or transfers, and a transfer also names a takeoff and landing location. The scenario is subject to the usual consistency constraints.

On an undated species tree, maximum parsimony reconciliations (MPRs) may be *temporally infeasible*: no dating of $S$ makes every transfer join contemporaneous lineages.

The *temporal feasibility graph* $F$ has the internal nodes of $S$ and $G$ as vertices. It has arcs for ancestor-before-descendant constraints in each tree, for each gene node relative to its associated species nodes, and for the contemporaneity of each transfer's takeoff and landing sites.

**Repair algorithm.** Start from an MPR. Repeatedly pick a gene node $g$ on a cycle of $F$ such that no other gene node on a cycle is mapped below $\mathcal M(g)$, and pull it up in $S$. It goes to the parent of $\mathcal M(g)$ if $g$ is a duplication or transfer, or to the edge above $\mathcal M(g)$ if it is a speciation. Then recompute $F$. Stop when $F$ is acyclic.

**Lemma.** Only transfer nodes and their ancestors are ever moved. That is, every gene node that the algorithm pulls up is a transfer node of the initial MPR or an ancestor of one in $G$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Every cycle of $F$ must use a contemporaneity arc of some transfer, because the tree-order arcs alone are acyclic. Hence the node chosen for repair lies above some transfer, so it is an ancestor of a transfer node.

## Sources

- W. Ma, D. Smirnov and R. Libeskind-Hadas, "DTL reconciliation repair", *BMC Bioinformatics* (2017), Lemma 5. <https://doi.org/10.1186/s12859-017-1463-9> (PMC5374596)
