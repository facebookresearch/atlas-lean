# Reference taxa recover absolute fold changes from relative abundances

Sequencing measures only the relative abundances of taxa, but differential abundance concerns their absolute abundances. This page asks how the absolute fold change of a taxon between two conditions can be computed from relative abundances when a set of taxa that do not change is known.

**Setting.** Let $A_j^{(g)} > 0$ be the absolute abundance of taxon $j \in \{1, \dots, P\}$ in condition $g \in \{1,2\}$, and $R_j^{(g)} = A_j^{(g)} / \sum_{j'} A_{j'}^{(g)}$ its relative abundance, the only quantity sequencing measures. Here $\sum_{j'}$ is the sum over all taxa $j' = 1, \dots, P$. For any taxon $k \in \{1, \dots, P\}$, $A_k^{(g)}$ is its absolute abundance and $R_k^{(g)} = A_k^{(g)} / \sum_{j'} A_{j'}^{(g)}$ its relative abundance in condition $g$, defined in the same way. Taxon $j$ is **differentially abundant (DA)** if $A_j^{(2)} \ne A_j^{(1)}$. For a set $T_0$ of taxa, $\sum_{k \in T_0} R_k^{(g)}$ is the sum of the relative abundances $R_k^{(g)}$ in condition $g$ over all taxa $k$ in $T_0$. The ratio $A_j^{(2)}/A_j^{(1)}$ is the absolute fold change of taxon $j$.

**Proposition (reference set).** If $T_0 \subseteq \{1, \dots, P\}$ is any nonempty set of non-DA taxa, then for every taxon $j$,

$$\frac{R_j^{(2)} \big/ \sum_{k \in T_0} R_k^{(2)}}{R_j^{(1)} \big/ \sum_{k \in T_0} R_k^{(1)}} = \frac{A_j^{(2)}}{A_j^{(1)}}.$$

## Expansion

The statement follows from $R_j^{(2)}/R_j^{(1)} = (A_j^{(2)}/A_j^{(1)}) \cdot (\sum_{j'} A_{j'}^{(1)} / \sum_{j'} A_{j'}^{(2)})$: compositional closure multiplies every absolute fold change by the same unknown factor, the ratio of total abundances. Dividing by the summed relative abundance of non-DA taxa cancels that factor. In practice this fact drives a differential-abundance procedure: DA taxa are called by Tobit regression of log count ratios against the reference sum.

## Sources

- M. Wang, S. Fontaine, H. Jiang, G. Li, "ADAPT: Analysis of Microbiome Differential Abundance by Pooling Tobit Models", Bioinformatics (2024) btae661, Section 2.2, Proposition 1 (Reference taxa), <https://doi.org/10.1093/bioinformatics/btae661>, PMCID PMC11959182.
