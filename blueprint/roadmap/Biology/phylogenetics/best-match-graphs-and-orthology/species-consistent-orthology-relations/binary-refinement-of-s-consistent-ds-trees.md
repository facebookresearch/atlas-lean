# Binary refinement of S-consistent DS-trees

This page asks whether a non-binary event-labelled gene tree that agrees with a binary species tree can be resolved into a binary one. The resolved tree must still agree with the species tree and keep every orthology and paralogy relation between genes.

**Setting.** A gene family is a set $\Gamma$ of genes with a species map $s:\Gamma \to \Sigma$; a species tree $S$ has leaf set $\Sigma$. A tree is *binary* if every internal node has exactly two children. A *DS-tree* for $\Gamma$ is a rooted tree $G$ with leaf set $\Gamma$ whose internal nodes are labelled $\mathrm{Spec}$ (speciation) or $\mathrm{Dup}$ (duplication). Write $\mathrm{lca}$ for the lowest common ancestor and $L(G_v)$ for the leaf set of the subtree of $G$ rooted at $v$. The LCA-mapping sends a leaf $g$ to $s(g)$ and an internal node $v$ to $s_G(v) = \mathrm{lca}_S\{s(g) : g \in L(G_v)\}$. Two genes $x,y$ are *orthologous* in $G$ if $\mathrm{lca}_G(x,y)$ is a speciation and *paralogous* otherwise; $O(G)$ and $P(G)$ denote these sets of pairs. Two nodes of $S$ are *separated* if neither is an ancestor of the other.

**Definition 1 (S-consistency).** A speciation node $v$ of $G$ is $S$-consistent if for any two distinct children $v_1,v_2$ of $v$, the species $s_G(v_1)$ and $s_G(v_2)$ are separated in $S$ (neither is an ancestor of the other). $G$ is $S$-consistent if all its speciation nodes are.

**Lemma.** If $S$ is binary and $G$ is an $S$-consistent DS-tree, there is a binary $S$-consistent DS-tree $G'$ with $O(G') = O(G)$ and $P(G') = P(G)$.

## Depends on

- [Is LCAReconciliation](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/is-lcareconciliation.md)

## Proof depends on

None.

## Expansion

The lemma refines non-binary nodes along $S$, so results on $S$-consistency hold for binary and non-binary gene trees alike.

## Sources

- M. Lafond, R. Dondi, N. El-Mabrouk, "The link between orthology relations and gene trees: a correction perspective", Algorithms for Molecular Biology 11 (2016) 4, Lemma 1, <https://doi.org/10.1186/s13015-016-0067-7>, PMCID PMC4833969.
