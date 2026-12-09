# Constrained k-Dollo phylogeny

This page defines a tree model of tumour evolution for single cells that have already been grouped into copy-number clones, where the clones restrict where mutations may be lost.

Let $A \in \{0,1\}^{n\times m}$ be a cell-by-mutation matrix over somatic SNVs and germline SNPs. Each column $j \in \{1,\dots,m\}$ is one mutation, either an SNV or an SNP. Here $a_{i,j} = 1$ if cell $i$ contains mutation $j$ and $a_{i,j} = 0$ otherwise, and $a_i$ is the row of $A$ for cell $i$. Let $k \ge 0$ be an integer, and let $\sigma : \{1,\dots,n\} \to \{1,\dots,p\}$ be a clustering of cells into $p$ copy-number clones. An edge $(v,w)$ of a rooted tree, with $v$ the parent of $w$, gains mutation $j$ if $a_{v,j} = 0$ and $a_{w,j} = 1$. The edge loses mutation $j$ if $a_{v,j} = 1$ and $a_{w,j} = 0$.

**Definition.** A **constrained $k$-Dollo phylogeny** for $(A, \sigma)$ is a rooted tree $T$ with $n$ leaves labelled by the rows of $A$ and their clones, each node $v$ labelled by $a_v \in \{0,1\}^m$ and a clone $\sigma(v)$, such that (1) the root $r$ has $a_{r,j} = 0$ for SNVs and $a_{r,j} = 1$ for SNPs; (2) each mutation is gained ($0 \to 1$) on at most one edge; (3) each mutation is lost ($1 \to 0$) on at most $k$ edges; (4) every loss edge $(v,w)$ joins different clones, $\sigma(v) \ne \sigma(w)$ (losses are caused by copy-number aberrations); (5) the nodes of each clone form a connected subtree.

For $p = 1$ this is the infinite-sites model; for $p = n$ it is the unconstrained $k$-Dollo model.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, "ConDoR: tumor phylogeny inference with a copy-number constrained mutation loss model", Genome Biology 24 (2023), Results, Definition 1, <https://doi.org/10.1186/s13059-023-03106-5>, PMCID: PMC10688497.
