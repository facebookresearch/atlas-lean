# Sparse OPM recursion for RNA alignment

This page concerns the dynamic program that aligns two RNAs with fixed secondary structures when its recursions refer only to optimal pair matchings. It asks whether this restriction keeps the optimum and how fast the resulting algorithm runs.

**Setting.** RNAs $A$ and $B$ (average length $l$) carry fixed non-crossing secondary structures $P_A,P_B$ with on average $n$ base pairs. An alignment is a one-to-one relation $\mathcal A\subseteq P_A\times P_B$ preserving enclosure ($<_I$) and juxtaposition ($<_J$) between matched pairs; matched pairs cut both sequences into loop regions. Here $p<_I q$ means that $p$ is enclosed by $q$, and $p<_J q$ means that $p$ lies side by side with $q$, wholly before it. The score of an alignment is

$$M=w_1\sum_{(p^A,p^B)\in\mathcal A}S_{str}(p^A,p^B)+w_2\sum S_{seq}(\mathcal L^A_{\mathcal A},\mathcal L^B_{\mathcal A}),$$

with base-pair substitution scores $S_{str}$, affine-gap sequence alignment scores $S_{seq}$ on corresponding loops, and no penalty for unmatched base pairs. Here $\mathcal L^A_{\mathcal A},\mathcal L^B_{\mathcal A}$ are the loop regions into which the matched pairs cut $A$ and $B$. $S_{seq}$ uses a nucleotide substitution matrix $D$, a gap opening penalty $g$ and a gap extension penalty $e$, and $w_1,w_2$ are weights. Let $M[p^A,p^B]$ be the optimum for the regions enclosed by $p^A,p^B$ given that they are matched.

The recursions take $M[p^A,p^B]=\max\{M_h[p^A,p^B],M_l[p^A,p^B]\}$. The hairpin term $M_h[p^A,p^B]=S_{str}(p^A,p^B)+S_{seq}(L(p^A),L(p^B))$ covers a match that closes a hairpin loop, where $L(p)$ is the unpaired loop region enclosed by $p$. The term $M_l[p^A,p^B]$ is the optimum when the match closes an internal, bulge or multi loop. $M_c[p_i^A,p_{i'}^B]$ is the optimal score between juxtaposed base-pair chains (each with at least one pair) that end with $p_i^A$ and $p_{i'}^B$. $L_r(p_i^A,p^A)$ is the unpaired region between the right end of $p_i^A$ and the right end of $p^A$ (likewise in $B$). The standard recursions over enclosed pairs and juxtaposed chains cost $O(n^4+n^2l^2)$.

$\mathcal O$ is the list of optimal pair matchings (OPMs), and $o_{i,i'}$ is the OPM formed by $p_i^A$ and $p_{i'}^B$. In the restricted chain term, the maximization runs over the OPMs directly before the current OPM. The upper bound on the hairpin term is $\hat M_h[p^A,p^B]=S_{str}(p^A,p^B)+\min(|L(p^A)|,|L(p^B)|)\,d_{max}+I\,g+\big||L(p^A)|-|L(p^B)|\big|\,e$. Here $d_{max}$ is the highest entry of $D$, and $I$ is $1$ if $|L(p^A)|\ne|L(p^B)|$ and $0$ otherwise. The polymer-zeta property is an assumption about RNA molecules that the source takes from earlier sparse RNA folding work.

**Theorem.** Restricting the maximization in the multiloop/interior term and in the chain term to OPMs gives $M_l[p^A,p^B]=S_{str}(p^A,p^B)+\max_{o_{i,i'}\in\mathcal O}\{M_c[p_i^A,p_{i'}^B]+S_{seq}(L_r(p_i^A,p^A),L_r(p_{i'}^B,p^B))\}$, still exact, with running time $O\big(z\,(n^2+l^2)\big)$, where $z=|\mathcal O|$ and $n<z\ll n^2$. Under the polymer-zeta property one expects $z=O(n)$, and with $n=O(l)$ the expected time is cubic, $O(zl^2)$. A unit-time upper bound $\hat M_h$ on the hairpin term lets the $O(l^2)$ hairpin alignment be skipped whenever $M_l>\hat M_h$.

## Depends on

- [RNA secondary structure](../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)
- [Dominated pair matchings in RNA alignment](dominated-pair-matchings-in-rna-alignment.md)

## Proof depends on

- [Dominated pair matchings in RNA alignment](dominated-pair-matchings-in-rna-alignment.md)

## Expansion

With this restriction, each DP cell scans $O(z)$ OPMs instead of $O(n^2)$ pairs, and loop alignments are needed only for loops bounded by OPMs. The expected sparsity $z=O(n)$ rests on the polymer-zeta assumption about RNA, not on a proof.

## Sources

- C. Zhong, S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14:269 (2013), Methods, section "A new algorithm with cubic time complexity", Equations (6)–(10), <https://doi.org/10.1186/1471-2105-14-269>, PMCID: PMC3871798.
