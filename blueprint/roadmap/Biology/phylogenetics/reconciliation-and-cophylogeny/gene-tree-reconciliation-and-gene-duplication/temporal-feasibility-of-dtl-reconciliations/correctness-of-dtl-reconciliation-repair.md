# Correctness of DTL reconciliation repair

This page asks what the repair algorithm for DTL reconciliations delivers. The algorithm starts from a maximum parsimony reconciliation that may be temporally infeasible, and it pulls gene nodes up in the species tree until no cycle remains in the temporal feasibility graph.

**Setting.** Let $G$ (gene tree) and $S$ (species tree) be rooted binary trees with a leaf map from $G$ to $S$. A *DTL-scenario* maps every node $g$ of $G$ to a node $\mathcal M(g)$ of $S$. It labels internal nodes as speciations, duplications or transfers, and a transfer also names a takeoff and landing location. The scenario is *valid* when it satisfies the usual consistency constraints of a DTL-scenario.

On an undated species tree, maximum parsimony reconciliations (MPRs) are computable in $O(|G||S|)$ time. But they may be *temporally infeasible*: no dating of $S$ makes every transfer join contemporaneous lineages. A scenario is *temporally consistent* when such a dating exists.

The *temporal feasibility graph* $F$ has the internal nodes of $S$ and $G$ as vertices. It has arcs for ancestor-before-descendant constraints in each tree, for each gene node relative to its associated species nodes, and for the contemporaneity of each transfer's takeoff and landing sites.

**Criterion.** A DTL-scenario admits a temporally consistent dating if and only if $F$ is acyclic. A topological order of $F$ then gives a feasible dating of $S$.

**Repair algorithm.** Start from an MPR. Repeatedly pick a gene node $g$ on a cycle of $F$ such that no other gene node on a cycle is mapped below $\mathcal M(g)$, and pull it up in $S$. It goes to the parent of $\mathcal M(g)$ if $g$ is a duplication or transfer, or to the edge above $\mathcal M(g)$ if it is a speciation. Then recompute $F$. Stop when $F$ is acyclic.

**Theorem.** The algorithm terminates and returns a valid, temporally consistent DTL-scenario.

## Depends on

- [Topological order](../../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/topological-sorting/is-topological-order.md)

## Proof depends on

- [Topological order](../../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/topological-sorting/is-topological-order.md)

## Expansion

Pulling a lowest such node up removes the offending order constraint while keeping the scenario valid. A node can move at most $h_S$ times, where $h_S$ is the height of $S$. So the number of iterations is at most $|I(G)| h_S$, where $I(G)$ is the set of internal nodes of $G$. When the loop stops, $F$ is acyclic, so the criterion gives a feasible dating.

## Sources

- W. Ma, D. Smirnov and R. Libeskind-Hadas, "DTL reconciliation repair", *BMC Bioinformatics* (2017), Lemma 1, Lemma 3 and Theorem 1. <https://doi.org/10.1186/s12859-017-1463-9> (PMC5374596)
