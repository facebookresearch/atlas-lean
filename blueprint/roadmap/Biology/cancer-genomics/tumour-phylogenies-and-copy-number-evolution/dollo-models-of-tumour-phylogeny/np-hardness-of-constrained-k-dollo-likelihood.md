# NP-hardness of constrained k-Dollo likelihood

This page concerns inference from sequencing reads rather than from an observed mutation matrix. Given variant and total read counts for single cells and a clustering of the cells into copy-number clones, the task is to find a mutation matrix and a constrained $k$-Dollo phylogeny that best explain the reads. The page asks how hard that task is computationally.

Let $A \in \{0,1\}^{n\times m}$ be a cell-by-mutation matrix over somatic SNVs and germline SNPs. Here $a_{i,j} = 1$ if cell $i$ contains mutation $j$ and $a_{i,j} = 0$ otherwise. Let $k \ge 0$ be an integer, and let $\sigma : \{1,\dots,n\} \to \{1,\dots,p\}$ be a clustering of cells into copy-number clones. A constrained $k$-Dollo phylogeny $T$ for $(A,\sigma)$ is a rooted tree whose $n$ leaves are labelled by the rows of $A$ and their clones, as defined in [Constrained k-Dollo phylogeny](constrained-k-dollo-phylogeny.md). In such a tree, each mutation is gained on at most one edge and lost on at most $k$ edges, every loss edge joins different clones, and the nodes of each clone form a connected subtree.

**Read-count likelihood.** The data are a variant read count matrix $Q \in \mathbb Z_{\ge 0}^{n\times m}$, where $q_{i,j}$ is the number of reads carrying the variant allele of mutation $j$ in cell $i$, and a total read count matrix $R \in \mathbb Z_{\ge 0}^{n\times m}$, where $r_{i,j}$ is the total number of reads covering mutation $j$ in cell $i$. Cells and mutations are sequenced independently, so

$$\Pr(Q \mid R, A) = \prod_{i=1}^n \prod_{j=1}^m \Pr(q_{i,j} \mid r_{i,j}, a_{i,j}),$$

where each factor is a beta-binomial probability: given $a_{i,j}$, $q_{i,j}$ is binomial with $r_{i,j}$ trials and a beta-distributed success probability whose mean is the probability of reading the variant allele, accounting for sequencing error and allelic imbalance.

**Theorem.** Finding $A$ and $T$ that maximize $\Pr(Q \mid R, A)$ subject to $T$ being a constrained $k$-Dollo phylogeny for $(A,\sigma)$ is NP-hard, even for $k = 0$.

## Depends on

- [Constrained k-Dollo phylogeny](constrained-k-dollo-phylogeny.md)

## Proof depends on

None.

## Sources

- P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, "ConDoR: tumor phylogeny inference with a copy-number constrained mutation loss model", Genome Biology 24 (2023), Methods, Theorem 3, <https://doi.org/10.1186/s13059-023-03106-5>, PMCID: PMC10688497.
