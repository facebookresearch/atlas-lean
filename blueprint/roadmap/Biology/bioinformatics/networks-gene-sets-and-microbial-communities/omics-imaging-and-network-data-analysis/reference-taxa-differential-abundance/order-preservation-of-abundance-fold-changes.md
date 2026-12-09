# Order preservation of abundance fold changes

Sequencing measures only the relative abundances of taxa, so the fold change of a relative abundance between two conditions differs from the fold change of the absolute abundance. This page compares how the two kinds of fold change rank any two taxa.

**Setting.** Let $A_j^{(g)} > 0$ be the absolute abundance of taxon $j \in \{1, \dots, P\}$ in condition $g \in \{1,2\}$, and $R_j^{(g)} = A_j^{(g)} / \sum_{j'} A_{j'}^{(g)}$ its relative abundance, the only quantity sequencing measures. Here $\sum_{j'}$ is the sum over all taxa $j' = 1, \dots, P$. For a second taxon $k \in \{1, \dots, P\}$, $A_k^{(g)} > 0$ is its absolute abundance and $R_k^{(g)} = A_k^{(g)} / \sum_{j'} A_{j'}^{(g)}$ its relative abundance in condition $g$, defined in the same way. The ratio $R_j^{(2)}/R_j^{(1)}$ is the relative fold change of taxon $j$, and $A_j^{(2)}/A_j^{(1)}$ is its absolute fold change; $R_k^{(2)}/R_k^{(1)}$ and $A_k^{(2)}/A_k^{(1)}$ are those of taxon $k$.

**Proposition (order preservation).** For any taxa $j, k$,

$$\frac{R_j^{(2)}}{R_j^{(1)}} \le \frac{R_k^{(2)}}{R_k^{(1)}} \iff \frac{A_j^{(2)}}{A_j^{(1)}} \le \frac{A_k^{(2)}}{A_k^{(1)}}.$$

## Expansion

The statement follows from $R_j^{(2)}/R_j^{(1)} = (A_j^{(2)}/A_j^{(1)}) \cdot (\sum_{j'} A_{j'}^{(1)} / \sum_{j'} A_{j'}^{(2)})$: compositional closure multiplies every absolute fold change by the same unknown factor, the ratio of total abundances, and monotone rescaling preserves order.

## Sources

- M. Wang, S. Fontaine, H. Jiang, G. Li, "ADAPT: Analysis of Microbiome Differential Abundance by Pooling Tobit Models", Bioinformatics (2024) btae661, Section 2.2, Proposition 3 (Order preservation for abundance fold changes), <https://doi.org/10.1093/bioinformatics/btae661>, PMCID PMC11959182.
