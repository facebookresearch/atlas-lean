# Detection rule for optimal pair matchings

This page concerns the alignment of two RNAs with fixed secondary structures. It gives the test that the alignment dynamic program uses to decide, from two scores it computes, whether a match between a base pair of one RNA and a base pair of the other is recorded as an optimal pair matching.

**Setting.** RNAs $A$ and $B$ carry fixed non-crossing secondary structures $P_A,P_B$. An alignment is a one-to-one relation $\mathcal A\subseteq P_A\times P_B$ preserving enclosure ($<_I$) and juxtaposition ($<_J$) between matched pairs; matched pairs cut both sequences into loop regions. Here $p<_I q$ means that $p$ is enclosed by $q$, and $p<_J q$ means that $p$ lies side by side with $q$, wholly before it. The score of an alignment is

$$M=w_1\sum_{(p^A,p^B)\in\mathcal A}S_{str}(p^A,p^B)+w_2\sum S_{seq}(\mathcal L^A_{\mathcal A},\mathcal L^B_{\mathcal A}),$$

with base-pair substitution scores $S_{str}$, affine-gap sequence alignment scores $S_{seq}$ on corresponding loops, and no penalty for unmatched base pairs. Here $\mathcal L^A_{\mathcal A},\mathcal L^B_{\mathcal A}$ are the loop regions into which the matched pairs cut $A$ and $B$, and $w_1,w_2$ are weights. Let $M[p^A,p^B]$ be the optimum for the regions enclosed by $p^A,p^B$ given that they are matched.

Write $l(p)$ and $r(p)$ for the left and right positions of a pair $p$. A pseudo pair $(i,j)$ is a void pair that marks the region from position $i$ to position $j$. $S_{str}$ of two pseudo pairs is $0$, and for pseudo pairs $M[p^A,p^B]$ is the optimal alignment score of the two marked regions. For a pair $p$, the pseudo pair one position outside $p$ is $\bar p=(l(p)-1,\,r(p)+1)$. So $M[\bar p^A,\bar p^B]$ is the optimal alignment score between the regions $A[l(p^A)..r(p^A)]$ and $B[l(p^B)..r(p^B)]$ without any restriction on whether $p^A$ is matched with $p^B$. An optimal pair matching (OPM) is a matching $(p^A,p^B)$ that is not dominated in the sense of Lemma 1, and $\mathcal O$ is the list of OPMs kept by the dynamic program.

**Proposition.** For base pairs $p^A\in P_A$ and $p^B\in P_B$, if $M[p^A,p^B]\ge M[\bar p^A,\bar p^B]$, where $\bar p$ are the pseudo pairs one position outside $p$, then the matching $(p^A,p^B)$ is considered an OPM and is added to the OPM list $\mathcal O$.

## Depends on

- [RNA secondary structure](../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)
- [Dominated pair matchings in RNA alignment](dominated-pair-matchings-in-rna-alignment.md)

## Proof depends on

- [Dominated pair matchings in RNA alignment](dominated-pair-matchings-in-rna-alignment.md)

## Sources

- C. Zhong, S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14:269 (2013), Methods, section "Detection of optimal pair matchings", <https://doi.org/10.1186/1471-2105-14-269>, PMCID: PMC3871798.
