# Median rule for non-DA taxa

Sequencing measures only the relative abundances of taxa, but differential abundance concerns their absolute abundances. This page asks how taxa that do not change in absolute abundance can be recognized from their relative fold changes when only a minority of taxa change.

**Setting.** Let $A_j^{(g)} > 0$ be the absolute abundance of taxon $j \in \{1, \dots, P\}$ in condition $g \in \{1,2\}$, and $R_j^{(g)} = A_j^{(g)} / \sum_{j'} A_{j'}^{(g)}$ its relative abundance, the only quantity sequencing measures. Here $\sum_{j'}$ is the sum over all taxa $j' = 1, \dots, P$. Taxon $j$ is **differentially abundant (DA)** if $A_j^{(2)} \ne A_j^{(1)}$, and non-DA otherwise. The ratio $R_j^{(2)}/R_j^{(1)}$ is the relative fold change of taxon $j$. $\mathrm{Median}_{j'}\{R_{j'}^{(2)}/R_{j'}^{(1)}\}$ is the median of the relative fold changes $R_{j'}^{(2)}/R_{j'}^{(1)}$ of all taxa $j' = 1, \dots, P$.

**Proposition (median rule).** If fewer than half of the taxa are DA, then taxon $j$ is non-DA if and only if its relative fold change equals the median, $R_j^{(2)}/R_j^{(1)} = \mathrm{Median}_{j'}\{R_{j'}^{(2)}/R_{j'}^{(1)}\}$.

## Expansion

The statement follows from $R_j^{(2)}/R_j^{(1)} = (A_j^{(2)}/A_j^{(1)}) \cdot (\sum_{j'} A_{j'}^{(1)} / \sum_{j'} A_{j'}^{(2)})$: compositional closure multiplies every absolute fold change by the same unknown factor, the ratio of total abundances, and when non-DA taxa (all with absolute fold change $1$) are a majority they occupy the middle of the ordered list. In practice this fact drives a differential-abundance procedure: taxa with fold-change estimates nearest the median form the reference set.

## Sources

- M. Wang, S. Fontaine, H. Jiang, G. Li, "ADAPT: Analysis of Microbiome Differential Abundance by Pooling Tobit Models", Bioinformatics (2024) btae661, Section 2.2, Proposition 4 (Relative abundance fold change of non-DA taxa), <https://doi.org/10.1093/bioinformatics/btae661>, PMCID PMC11959182.
