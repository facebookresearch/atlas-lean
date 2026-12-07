# Null case of differential abundance

Sequencing measures only the relative abundances of taxa, but differential abundance concerns their absolute abundances. This page asks what the relative abundances show when no taxon changes in absolute abundance between two conditions, and what unchanged relative abundances say about the absolute abundances.

**Setting.** Let $A_j^{(g)} > 0$ be the absolute abundance of taxon $j \in \{1, \dots, P\}$ in condition $g \in \{1,2\}$, and $R_j^{(g)} = A_j^{(g)} / \sum_{j'} A_{j'}^{(g)}$ its relative abundance, the only quantity sequencing measures. Here $\sum_{j'}$ is the sum over all taxa $j' = 1, \dots, P$. Taxon $j$ is **differentially abundant (DA)** if $A_j^{(2)} \ne A_j^{(1)}$. The ratio $A_j^{(2)}/A_j^{(1)}$ is the absolute fold change of taxon $j$.

**Proposition (null case).** If no taxon is DA then $R_j^{(2)} = R_j^{(1)}$ for all $j$; conversely, if all relative abundances are unchanged then all absolute fold changes $A_j^{(2)}/A_j^{(1)}$ are equal.

## Expansion

The statement follows from $R_j^{(2)}/R_j^{(1)} = (A_j^{(2)}/A_j^{(1)}) \cdot (\sum_{j'} A_{j'}^{(1)} / \sum_{j'} A_{j'}^{(2)})$: compositional closure multiplies every absolute fold change by the same unknown factor, the ratio of total abundances. In practice this fact drives a differential-abundance procedure: zero counts are treated as left-censored at the detection limit and log relative abundances are fit by Tobit (censored normal) regression; a beta-uniform mixture test on the pooled $p$-values decides whether any DA taxa exist.

## Sources

- M. Wang, S. Fontaine, H. Jiang, G. Li, "ADAPT: Analysis of Microbiome Differential Abundance by Pooling Tobit Models", Bioinformatics (2024) btae661, Section 2.2, Proposition 2 (Null Case), <https://doi.org/10.1093/bioinformatics/btae661>, PMCID PMC11959182.
