# Triangle inequality for RNA alignment scores

This page concerns two RNA regions with fixed secondary structures. It compares their optimal alignment score with the score obtained when both regions are cut at one split point each and the two parts are aligned separately.

**Setting.** RNAs $A$ and $B$ carry fixed non-crossing secondary structures $P_A,P_B$. An alignment is a one-to-one relation $\mathcal A\subseteq P_A\times P_B$ preserving enclosure ($<_I$) and juxtaposition ($<_J$) between matched pairs; matched pairs cut both sequences into loop regions. Here $p<_I q$ means that $p$ is enclosed by $q$, and $p<_J q$ means that $p$ lies side by side with $q$, wholly before it. The score of an alignment is

$$M=w_1\sum_{(p^A,p^B)\in\mathcal A}S_{str}(p^A,p^B)+w_2\sum S_{seq}(\mathcal L^A_{\mathcal A},\mathcal L^B_{\mathcal A}),$$

with base-pair substitution scores $S_{str}$, affine-gap sequence alignment scores $S_{seq}$ on corresponding loops, and no penalty for unmatched base pairs. Here $\mathcal L^A_{\mathcal A},\mathcal L^B_{\mathcal A}$ are the loop regions into which the matched pairs cut $A$ and $B$. $S_{seq}$ uses a nucleotide substitution matrix $D$, a gap opening penalty $g$ and a gap extension penalty $e$, and $w_1,w_2$ are weights that balance structure and sequence. Write $A[i..j]$ for the region of $A$ from position $i$ to position $j$ (likewise in $B$). Write $M[i,j;i',j']$ for the optimal alignment score between the regions $A[i..j]$ and $B[i'..j']$.

**Lemma.** For regions $A[i..j]$, $B[i'..j']$ and split points $i\le k<j$, $i'\le k'<j'$, $M[i,j;i',j']\ge M[i,k;i',k']+M[k+1,j;k'+1,j']$.

## Depends on

- [RNA secondary structure](../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)

## Proof depends on

None.

## Expansion

Splitting a region and aligning the parts separately can only lose score, which is the triangle inequality.

## Sources

- C. Zhong, S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14:269 (2013), Methods, section "Triangular inequality and optimal pair matchings", Observation 1, <https://doi.org/10.1186/1471-2105-14-269>, PMCID: PMC3871798.
