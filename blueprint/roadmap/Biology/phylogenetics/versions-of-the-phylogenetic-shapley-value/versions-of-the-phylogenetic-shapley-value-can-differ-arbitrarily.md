# Versions of the phylogenetic Shapley value can differ arbitrarily

Let $T^r$ be a rooted phylogenetic tree with leaf set $X$ and positive edge lengths, and $T^u$ its unrooted version. Besides the original Shapley value $SV_{T^r}$ and the modified Shapley value $\widetilde{SV}_{T^r}$ of the rooted phylogenetic-diversity game $PD^r$ (the latter summing only over coalitions with $|S|\ge2$), the **unrooted Shapley value on rooted trees** is $\widehat{SV}_{T^r}(a)=SV_{T^u}(a)$, the original Shapley value of the unrooted phylogenetic-diversity game $PD^u$, where $PD^u(S)$ is the total length of the smallest subtree of $T^u$ connecting $S$ and $PD^u(\{a\})=0$.

The differences between these versions can be made arbitrarily large and arbitrarily small: on a four-taxon tree $T^r_\varepsilon$ with a parameter $\varepsilon>0$, for one of its taxa $A$,

$$SV_{T^r_\varepsilon}(A)-\widetilde{SV}_{T^r_\varepsilon}(A)=\frac1{4\varepsilon}+\frac\varepsilon4\to\infty,\qquad \widehat{SV}_{T^r_\varepsilon}(A)-\widetilde{SV}_{T^r_\varepsilon}(A)=\frac\varepsilon2\to0\qquad(\varepsilon\to0).$$

## Sources

- Kristina Wicke, Mareike Fischer, "Comparing the rankings obtained from two biodiversity indices: the Fair Proportion Index and the Shapley Value", Journal of Theoretical Biology 430 (2017), 207–214, <https://doi.org/10.1016/j.jtbi.2017.07.010>; numbering as in arXiv:1507.08620v4 (2017), <https://arxiv.org/abs/1507.08620v4>: Definitions 1, 3, 4 and 5, and the Remark after Example 5 (Figure 2).
