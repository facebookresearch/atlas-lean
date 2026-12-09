# Constrained k-Dollo characterization for SNVs

This page asks when a matrix of somatic SNVs over single cells admits a constrained $k$-Dollo phylogeny for a given clustering of the cells into copy-number clones. It also asks how such a tree is built from a completion of the matrix that respects the clones.

Let $A \in \{0,1\}^{n\times m}$ be a cell-by-mutation matrix over somatic SNVs and germline SNPs. Here $a_{i,j} = 1$ if cell $i$ contains mutation $j$ and $a_{i,j} = 0$ otherwise. Let $k \ge 0$ be an integer, and let $\sigma : \{1,\dots,n\} \to \{1,\dots,p\}$ be a clustering of cells into $p$ copy-number clones $\ell \in \{1,\dots,p\}$.

A constrained $k$-Dollo phylogeny for $(A,\sigma)$ is a rooted tree whose $n$ leaves are labelled by the rows of $A$ and their clones, as defined in [Constrained k-Dollo phylogeny](constrained-k-dollo-phylogeny.md). In such a tree, SNVs are absent and SNPs are present at the root. Each mutation is gained on at most one edge and lost on at most $k$ edges, every loss edge joins different clones, and the nodes of each clone form a connected subtree. $A$ is a **constrained $k$-Dollo phylogeny matrix** for $\sigma$ if some constrained $k$-Dollo phylogeny for $(A,\sigma)$ exists.

A $k$-Dollo completion of $A$ is a matrix $B \in \{0,\dots,k+1\}^{n\times m}$ that satisfies the $k$-Dollo completion conditions (the forbidden submatrices) of [k-Dollo completions characterize k-Dollo phylogeny matrices](k-dollo-completions-characterize-k-dollo-phylogeny-matrices.md). Its entries $b_{i,j}$ follow $A$: $b_{i,j} = 1$ where $a_{i,j} = 1$, and $b_{i,j} \in \{0, 2, \dots, k+1\}$ where $a_{i,j} = 0$. A value of $0$ means that cell $i$ never gained mutation $j$. A value $s \in \{2,\dots,k+1\}$ means that cell $i$ gained mutation $j$ and then lost it in the $(s-1)$-th of its at most $k$ losses.

A $k$-Dollo completion $B$ of $A$ is **consistent** with $\sigma$ if, for every mutation $j$: at most one clone $\ell$ contains cells $i, i'$ with $b_{i,j} = 0$ and $b_{i',j} = 1$ (the gain happens inside at most one clone), and if some cell of clone $\ell$ has loss state $b_{i,j} = s \in \{2, \dots, k+1\}$ then every cell of $\ell$ has $b_{i',j} = s$; and $b_{i,j} \ge 1$ for every cell $i$ and every SNP column $j$.

**Theorem.** Suppose every column of $A$ is an SNV. Then $A$ is a constrained $k$-Dollo phylogeny matrix for $\sigma$ if and only if it has a $k$-Dollo completion consistent with $\sigma$; given such a completion, a constrained $k$-Dollo phylogeny is constructed in $O(nmk)$ time.

The source states the characterization for SNVs and SNPs together, but its proof treats SNVs only, and with SNP columns the "if" direction fails for $k \ge 1$: for $k = 1$, $p = 1$, one cell and one SNP column with $A = (0)$, the completion $B = (2)$ is consistent with $\sigma$, but every node carries clone 1, so condition 4 of [Constrained k-Dollo phylogeny](constrained-k-dollo-phylogeny.md) (every loss edge joins different clones) forbids any loss and the leaf keeps the root's state 1.

## Depends on

- [k-Dollo completions characterize k-Dollo phylogeny matrices](k-dollo-completions-characterize-k-dollo-phylogeny-matrices.md)
- [Constrained k-Dollo phylogeny](constrained-k-dollo-phylogeny.md)

## Proof depends on

None.

## Expansion

Consistency translates conditions 4 and 5 into the completion: a loss inside a clone would put a loss edge between same-clone nodes, and a clone split across a loss state could not be connected. The characterization lets the method encode the search as a mixed-integer linear program over completion entries with the forbidden-submatrix and consistency constraints, maximizing a beta-binomial likelihood of variant and total read counts.

## Sources

- P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, "ConDoR: tumor phylogeny inference with a copy-number constrained mutation loss model", Genome Biology 24 (2023), Methods, Theorem 2, <https://doi.org/10.1186/s13059-023-03106-5>, PMCID: PMC10688497.
