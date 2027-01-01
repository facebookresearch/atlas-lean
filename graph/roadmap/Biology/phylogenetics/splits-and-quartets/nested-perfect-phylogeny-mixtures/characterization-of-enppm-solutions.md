# Characterization of ENPPM solutions

This page asks which matrices of mitochondrial mutation frequencies, measured in single cells, can be factored exactly into mixtures of mitochondrial clones. The clone tree of such a factorization must be nested in, and concordant with, a cell lineage tree. The page gives conditions on the frequency matrix and its ancestry graph that decide this.

**Setting.** Let $F \in [0,1]^{n \times m}$ give, for each of $n$ cells, the fraction $f_{i,j}$ of its mitochondrial genomes carrying mitochondrial mutation $j$. Mitochondrial mutations obey the infinite-sites assumption; each cell carries several mitochondrial clones; a clone, once it arises in a cell, is never lost and is inherited by both daughters at division. The **binarization** $X'$ of a matrix $X$ has entries $x'_{i,j} = 1$ if $x_{i,j} > 0$ and $x'_{i,j} = 0$ if $x_{i,j} = 0$. A binary matrix is a **perfect phylogeny matrix** when its rows give the presence ($1$) or absence ($0$) of each character (column) at the vertices of a rooted tree in which each character arises on exactly one edge and is never lost. Then a factorization $F = UB$ into a mixture matrix $U$ (clone proportions per cell: nonnegative entries, each row summing to at most $1$, the remainder being wild-type genomes) and a clone matrix $B$ (a perfect phylogeny matrix for a **mitochondrial clone tree** $S$, with $b_{\ell,j} = 1$ iff mutation $j$ is present in clone $\ell$) must satisfy two further constraints: the binarization $U'$ of $U$ ($u'_{i,\ell} = 1$ iff $u_{i,\ell} > 0$) is itself a perfect phylogeny matrix, defining a **cell lineage tree** $T$ whose edges are labelled by the clones arising on them; and $T$ and $S$ are **concordant**, i.e. the partial order on clones induced by $T$ extends the one induced by $S$ (a clone can only arise in a cell already containing its parent clone). Here $\ell \preceq_S \ell'$ when $\ell$ is $\ell'$ or an ancestor of $\ell'$ in $S$. Also $\ell \preceq_T \ell'$ when the edge of $T$ labelled $\ell$ is the edge labelled $\ell'$ or an ancestor of it in $T$. The order induced by $T$ extends the order induced by $S$ when $\ell \preceq_S \ell'$ implies $\ell \preceq_T \ell'$. The **exact nested perfect phylogeny mixture (ENPPM) problem** asks for such a factorization.

Let $G$ be the ancestry graph of $F$ (vertices $0,\dots,m$; edge $(j,j')$ iff $j = 0$ or $f_{i,j} \ge f_{i,j'}$ for all $i$). A spanning arborescence $H$ of $G$ rooted at $0$ is a set of edges of $G$ in which every vertex $j \in \{1,\dots,m\}$ has exactly one incoming edge and is reachable from $0$. If the incoming edge of each vertex $j$ is labelled by mutation $j$, $H$ becomes a candidate clone tree. Let $\delta^+_H(j)$ be the children of $j$ in $H$, that is, the targets of the edges of $H$ that leave $j$.

**Theorem.** $F$ admits a solution to the ENPPM problem if and only if (i) the binarization $F'$ of $F$ is a perfect phylogeny matrix, and (ii) $G$ has a spanning arborescence $H$ rooted at $0$ such that for all cells $i$ and clones $j$,

$$f_{i,j} > \sum_{j' \in \delta^+_H(j)} f_{i,j'} \ \text{ if } f_{i,j} > 0, \qquad \sum_{j' \in \delta^+_H(j)} f_{i,j'} = 0 \ \text{ if } f_{i,j} = 0.$$

## Depends on

- [Perfect phylogeny mixture and the sum condition](perfect-phylogeny-mixture-and-the-sum-condition.md)

## Proof depends on

- [Perfect phylogeny mixture and the sum condition](perfect-phylogeny-mixture-and-the-sum-condition.md)

## Expansion

Compared with the plain perfect phylogeny mixture condition $f_{i,j} \ge \sum_{\delta^+_H(j)} f_{i,j'}$, nesting forces every mutation present in a cell to be carried by a clone with positive proportion in that cell ($u_{i,j} > 0$ whenever $f_{i,j} > 0$), which turns the sum condition strict; it also forces the support pattern of $U$, hence of $F$, to be laminar, which is condition (i). Concordance follows because the clone present in a cell, together with all its ancestors, appears along the cell's lineage.

## Remarks

The source's claims beyond the statement above. The nested structure parallels gene trees nested in species trees under the multispecies coalescent, with mitochondrial clones playing the role of alleles and cells the role of species (Section 2). Noisy data are handled by minimizing $\|F - UB\|_1$ under the same constraints with a mixed integer linear program (Problem 2.3 and Section 4).

## Sources

- P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of cell lineage and mitochondrial evolution from single-cell sequencing data", *Bioinformatics* (2024), Section 2, Definition 1 and Problem 2.2; Section 3, Theorem 2, <https://doi.org/10.1093/bioinformatics/btae231> (PMC11211840).
