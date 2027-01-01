# NP-completeness of the ENPPM decision problem

This page is about the computational complexity of one decision problem. The problem asks whether a matrix of mitochondrial mutation frequencies from single cells has an exact factorization into a mixture of mitochondrial clones whose clone tree is concordant with a cell lineage tree. The page also covers the case of only two cells.

**Setting.** Let $F \in [0,1]^{n \times m}$ give, for each of $n$ cells, the fraction $f_{i,j}$ of its mitochondrial genomes carrying mitochondrial mutation $j$. Mitochondrial mutations obey the infinite-sites assumption; each cell carries several mitochondrial clones; a clone, once it arises in a cell, is never lost and is inherited by both daughters at division. A binary matrix is a **perfect phylogeny matrix** when its rows give the presence ($1$) or absence ($0$) of each character (column) at the vertices of a rooted tree in which each character arises on exactly one edge and is never lost. Then a factorization $F = UB$ into a mixture matrix $U$ (clone proportions per cell: nonnegative entries, each row summing to at most $1$, the remainder being wild-type genomes) and a clone matrix $B$ (a perfect phylogeny matrix for a **mitochondrial clone tree** $S$, with $b_{\ell,j} = 1$ iff mutation $j$ is present in clone $\ell$) must satisfy two further constraints: the binarization $U'$ of $U$ ($u'_{i,\ell} = 1$ iff $u_{i,\ell} > 0$) is itself a perfect phylogeny matrix, defining a **cell lineage tree** $T$ whose edges are labelled by the clones arising on them; and $T$ and $S$ are **concordant**, i.e. the partial order on clones induced by $T$ extends the one induced by $S$ (a clone can only arise in a cell already containing its parent clone). Here $\ell \preceq_S \ell'$ when $\ell$ is $\ell'$ or an ancestor of $\ell'$ in $S$. Also $\ell \preceq_T \ell'$ when the edge of $T$ labelled $\ell$ is the edge labelled $\ell'$ or an ancestor of it in $T$. The order induced by $T$ extends the order induced by $S$ when $\ell \preceq_S \ell'$ implies $\ell \preceq_T \ell'$. The **exact nested perfect phylogeny mixture (ENPPM) problem** asks for such a factorization.

**Theorem.** The decision version of the ENPPM problem (given $F$, with rational entries written in binary, decide whether an ENPPM factorization exists) is NP-complete, even with $n = 2$ cells.

## Depends on

None.

## Proof depends on

- [Characterization of ENPPM solutions](characterization-of-enppm-solutions.md)

## Expansion

By the [characterization of ENPPM solutions](characterization-of-enppm-solutions.md), one condition for a solution is that the binarization of $F$ is a perfect phylogeny matrix. This condition can be checked in polynomial time, so the hardness lies in finding an arborescence of the ancestry graph that meets the strict sum condition. Membership in NP is immediate (a candidate arborescence is checked in polynomial time); NP-hardness is proved by a reduction from Subset Sum, the strict sum condition making the choice of children for a vertex behave like the choice of a subset with a prescribed total.

## Sources

- P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of cell lineage and mitochondrial evolution from single-cell sequencing data", *Bioinformatics* (2024), Section 2, Definition 1 and Problem 2.2; Section 3, Theorem 3, <https://doi.org/10.1093/bioinformatics/btae231> (PMC11211840).
