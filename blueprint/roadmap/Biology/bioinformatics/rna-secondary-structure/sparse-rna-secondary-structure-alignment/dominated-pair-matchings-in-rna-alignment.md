# Dominated pair matchings in RNA alignment

This page concerns the alignment of two RNAs with fixed secondary structures. It asks when every enclosing pair in the alignment dynamic program can ignore a match between a base pair of one RNA and a base pair of the other. This question leads to the notion of optimal pair matchings.

**Setting.** RNAs $A$ and $B$ carry fixed non-crossing secondary structures $P_A,P_B$. An alignment is a one-to-one relation $\mathcal A\subseteq P_A\times P_B$ preserving enclosure ($<_I$) and juxtaposition ($<_J$) between matched pairs; matched pairs cut both sequences into loop regions. Here $p<_I q$ means that $p$ is enclosed by $q$, and $p<_J q$ means that $p$ lies side by side with $q$, wholly before it. The score of an alignment is

$$M=w_1\sum_{(p^A,p^B)\in\mathcal A}S_{str}(p^A,p^B)+w_2\sum S_{seq}(\mathcal L^A_{\mathcal A},\mathcal L^B_{\mathcal A}),$$

with base-pair substitution scores $S_{str}$, affine-gap sequence alignment scores $S_{seq}$ on corresponding loops, and no penalty for unmatched base pairs. Here $\mathcal L^A_{\mathcal A},\mathcal L^B_{\mathcal A}$ are the loop regions into which the matched pairs cut $A$ and $B$, and $w_1,w_2$ are weights. Let $M[p^A,p^B]$ be the optimum for the regions enclosed by $p^A,p^B$ given that they are matched.

Write $l(p)$ and $r(p)$ for the left and right positions of a pair $p$. A pseudo pair $(i,j)$ is a void pair that marks the region from position $i$ to position $j$. $S_{str}$ of two pseudo pairs is $0$, and for pseudo pairs $M[p^A,p^B]$ is the optimal alignment score of the two marked regions.

In $A$, take an inner pair $p^\chi_A$ (also written $p^\chi$, and possibly a pseudo pair, so that it can mark any subregion enclosed by $p^A$), the pair $p^A$, and an enclosing pair $p^*$ (also written $p^*_A$), so that $p^\chi_A<_I p^A<_I p^*_A$. In $B$, take the counterparts $p^\chi_B$, $p^B$ and an enclosing pair $p^*_B$. The flanking regions are marked by these pseudo pairs in $A$:

- $p^\beta_A=(l(p^A),\,l(p^\chi_A)-1)$ and $p^\delta_A=(r(p^\chi_A)+1,\,r(p^A))$, between $p^A$ and $p^\chi_A$;
- $p^\alpha_A=(l(p^*_A),\,l(p^A)-1)$ and $p^\varepsilon_A=(r(p^A)+1,\,r(p^*_A))$, between $p^*_A$ and $p^A$;
- $p^\lambda_A=(l(p^*_A),\,l(p^\chi_A)-1)$ and $p^\theta_A=(r(p^\chi_A)+1,\,r(p^*_A))$, between $p^*_A$ and $p^\chi_A$.

The pseudo pairs $p^\beta_B,p^\delta_B,p^\alpha_B,p^\varepsilon_B,p^\lambda_B,p^\theta_B$ are defined the same way in $B$.

**Lemma.** Let $p^\chi\,{<_I}\,p^A\,{<_I}\,p^*$ in $A$ (similarly in $B$), with pseudo pairs for the flanking regions. If $M[p^\beta_A,p^\beta_B]+M[p^\chi_A,p^\chi_B]+M[p^\delta_A,p^\delta_B]\ge M[p^A,p^B]$ for some inner $p^\chi$, then for every enclosing $p^*$ the alignment avoiding the match $(p^A,p^B)$ scores at least as well as any using it: $M[p^\lambda_A,p^\lambda_B]+M[p^\chi_A,p^\chi_B]+M[p^\theta_A,p^\theta_B]\ge M[p^\alpha_A,p^\alpha_B]+M[p^A,p^B]+M[p^\varepsilon_A,p^\varepsilon_B]$. Matchings not dominated in this way, that is, those for which no inner $p^\chi$ satisfies the condition, are **optimal pair matchings (OPMs)**.

## Depends on

- [RNA secondary structure](../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)

## Proof depends on

- [Triangle inequality for RNA alignment scores](triangle-inequality-for-rna-alignment-scores.md)

## Expansion

If an inner split already matches the score obtained by matching $p^A$ with $p^B$, then the split alignment dominates inside any larger enclosing context, because it is compatible with more matchings outside. So only non-dominated matchings need to be referenced by enclosing pairs.

## Sources

- C. Zhong, S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14:269 (2013), Methods, Lemma 1 (section "Triangular inequality and optimal pair matchings"), <https://doi.org/10.1186/1471-2105-14-269>, PMCID: PMC3871798.
