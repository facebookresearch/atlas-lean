# TRACTION-MT solves RF-OTR-MT

This page concerns gene-family trees in which one species can label several leaves (MUL-trees). It asks how to refine such a tree into a binary tree that is closest in RF distance to a singly-labelled species tree, after the species tree is extended to the same label multiplicities. It also asks how fast this can be done.

**Setting.** A MUL-tree is a tree in which a species can label more than one leaf. Let $R$ be a gene-family MUL-tree and let $T$ be a singly-labelled species tree, both leaf-labelled by the species set $S$. $|R|$ is the number of leaves of $R$. A tree refines $R$ if $R$ is obtained from it by contracting a set of edges. For two trees with the same number of copies of each species, the RF distance is the minimum number of edge contractions and refinements that transform one tree into the other, where each operation changes the number of edges by exactly one.

**Extension and relabelling.** The extension $\mathrm{Ext}(T,R)$ is built from $T$ by replacing each leaf labelled $s$ with a node attached to $k$ leaves labelled $s$, where $k$ is the number of leaves of $R$ labelled $s$. Consistent relabelling replaces, in both trees, the $k$ leaves labelled $s$ by $s_1,\dots,s_k$. This makes both trees singly-labelled on the same leaf set. The refinement step is TRACTION's first step: it refines the relabelled gene tree to a binary tree that contains every bipartition of the relabelled species tree compatible with it.

**Theorem.** For a gene-family MUL-tree $R$ and a singly-labelled species tree $T$, replace each leaf $s$ of $T$ by a star with as many copies of $s$ as $R$ has (the extension $\mathrm{Ext}(T,R)$), relabel the copies consistently in both trees, apply the refinement step and drop the indices. This returns a binary refinement of $R$ of minimum RF distance to $\mathrm{Ext}(T,R)$ in $O(|R|^{1.5}\log|R|)$ time.

## Depends on

- [RF-optimal refinement adds all compatible bipartitions](rf-optimal-refinement-adds-all-compatible-bipartitions.md)
- [Robinson–Foulds distance](../splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Proof depends on

- [RF-optimal refinement adds all compatible bipartitions](rf-optimal-refinement-adds-all-compatible-bipartitions.md)
- [TRACTION solves RF-OTRC](traction-solves-rf-otrc.md)

## Expansion

For MUL-trees, consistent full differentiation preserves RF distance, which reduces the problem to the singly-labelled case.

## Sources

- S. Christensen, E. K. Molloy, P. Vachaspati, A. Yammanuru, T. Warnow, "Non-parametric correction of estimated gene trees using TRACTION", Algorithms for Molecular Biology 15:1 (2020), Definitions 2–3 and Theorem 4, <https://doi.org/10.1186/s13015-019-0161-8>, PMCID: PMC6942343.
