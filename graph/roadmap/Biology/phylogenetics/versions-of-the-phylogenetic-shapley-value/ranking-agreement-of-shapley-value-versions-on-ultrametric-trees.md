# Rankings from versions of the phylogenetic Shapley value agree on ultrametric trees

Let $T^r$ be a rooted phylogenetic tree with leaf set $X$, $|X|=n$, and edge lengths $\lambda_e\ge0$ (the source takes them positive; the statement below holds with zero lengths too). The rooted phylogenetic diversity $PD^r(S)$ of $S\subseteq X$ is the total length of the smallest subtree containing $S$ and the root, so $PD^r(\{a\})$ is the root-to-leaf distance of $a$. Two versions of the Shapley value of a taxon $a$ are used to rank species for conservation:

- the **original Shapley value** of the cooperative game $PD^r$,

$$SV_{T^r}(a)=\frac1{n!}\sum_{S\ni a}(|S|-1)!\,(n-|S|)!\,\bigl(PD^r(S)-PD^r(S\setminus\{a\})\bigr);$$

- the **modified Shapley value** $\widetilde{SV}_{T^r}(a)$, the same sum restricted to coalitions with $|S|\ge2$.

**Proposition.** If $T^r$ is a rooted binary ultrametric tree (all leaves at the same distance $h$ from the root), then the rankings of the taxa induced by $SV_{T^r}$ and by $\widetilde{SV}_{T^r}$ are identical.

## Expansion

The only coalition counted in $SV$ but not in $\widetilde{SV}$ is $S=\{a\}$, which carries weight $0!\,(n-1)!/n!=1/n$ and marginal contribution $PD^r(\{a\})-PD^r(\emptyset)=PD^r(\{a\})$. Hence

$$SV_{T^r}(a)-\widetilde{SV}_{T^r}(a)=\frac{PD^r(\{a\})}{n},$$

the root-to-leaf distance of $a$ divided by $n$. On an ultrametric tree this equals $h/n$ for every taxon, so $\widetilde{SV}$ is $SV$ shifted by a constant and the two rankings coincide, ties included. On non-ultrametric trees the shift varies across taxa, so taxa on long root-to-leaf paths are favored more by $SV$ than by $\widetilde{SV}$, which can reorder them.

## Sources

- Kristina Wicke, Mareike Fischer, "Comparing the rankings obtained from two biodiversity indices: the Fair Proportion Index and the Shapley Value", Journal of Theoretical Biology 430 (2017), 207–214, <https://doi.org/10.1016/j.jtbi.2017.07.010>; numbering as in arXiv:1507.08620v4 (2017), <https://arxiv.org/abs/1507.08620v4>: Definitions 1, 3 and 4 and Proposition 1.
