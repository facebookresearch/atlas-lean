# Cost increase of DTL reconciliation repair

This page asks how much the repair algorithm for DTL reconciliations can add to the cost of a maximum parsimony reconciliation. The algorithm pulls gene nodes up in the species tree until the reconciliation becomes temporally feasible.

**Setting.** Let $G$ (gene tree) and $S$ (species tree) be rooted binary trees with a leaf map from $G$ to $S$. $h_G$ and $h_S$ are their heights, which is the number of edges on a longest path from the root to a leaf.

A *DTL-scenario* maps every node $g$ of $G$ to a node $\mathcal M(g)$ of $S$. It labels internal nodes as speciations, duplications or transfers, subject to the usual consistency constraints. A transfer $g$ also names a landing site $\tau(g)$ in $S$.

The cost of a scenario is $C_\Delta|\Delta| + C_\Theta|\Theta| + C_\Lambda\cdot\mathrm{Loss}$ for the duplications $\Delta$, transfers $\Theta$ and losses. Write $d_S(x,y)$ for the number of edges on the path from $x$ to $y$ in $S$, and $g_\ell, g_r$ for the children of $g$. Then $\mathrm{Loss}$ is the sum, over internal gene nodes $g$, of these terms:

- $(d_S(\mathcal M(g),\mathcal M(g_\ell))-1)+(d_S(\mathcal M(g),\mathcal M(g_r))-1)$ for a speciation.
- $d_S(\mathcal M(g),\mathcal M(g_\ell))+d_S(\mathcal M(g),\mathcal M(g_r))$ for a duplication.
- $d_S(\mathcal M(g),\mathcal M(g_r))+d_S(\tau(g),\mathcal M(g_\ell))$ for a transfer whose transferred child is $g_\ell$.

On an undated species tree, maximum parsimony reconciliations (MPRs) may be *temporally infeasible*: no dating of $S$ makes every transfer join contemporaneous lineages.

The *temporal feasibility graph* $F$ has the internal nodes of $S$ and $G$ as vertices. It has arcs for ancestor-before-descendant constraints in each tree, for each gene node relative to its associated species nodes, and for the contemporaneity of each transfer's takeoff and landing sites.

**Repair algorithm.** Start from an MPR. Repeatedly pick a gene node $g$ on a cycle of $F$ such that no other gene node on a cycle is mapped below $\mathcal M(g)$, and pull it up in $S$. It goes to the parent of $\mathcal M(g)$ if $g$ is a duplication or transfer, or to the edge above $\mathcal M(g)$ if it is a speciation. Then recompute $F$. Stop when $F$ is acyclic.

**Theorem.** Let $k$ be the number of transfers in the initial MPR. Then the repair introduces at most $k h_G$ new duplications and at most $k h_G h_S$ new losses. This bounds the cost increase over the (possibly infeasible) optimum.

## Depends on

None.

## Proof depends on

- [Locality of DTL reconciliation repair](locality-of-dtl-reconciliation-repair.md)

## Expansion

The cost bound follows by charging new duplications to ancestors of transfers, with fewer than $h_G$ per transfer. New losses are charged to the at most $h_S$ steps that each such node can move.

## Sources

- W. Ma, D. Smirnov and R. Libeskind-Hadas, "DTL reconciliation repair", *BMC Bioinformatics* (2017), Theorem 3. <https://doi.org/10.1186/s12859-017-1463-9> (PMC5374596)
