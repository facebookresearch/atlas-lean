# treeWAS terminal score equals a leaf state count

This page is about the terminal score of treeWAS. This score measures the association between one biallelic locus and a phenotype, and it uses only the states at the leaves of a phylogeny. The page asks how the summand of the score simplifies and what the score counts when the data are binary.

**Setting.** Let a rooted phylogeny of $n$ sampled genomes have $n$ leaves. For a biallelic locus, let $g \in [0,1]$ be the genotype state (presence of the allele, or its posterior probability from ancestral reconstruction) and for the phenotype let $p \in [0,1]$ (binary, or a continuous phenotype rescaled to $[0,1]$). For leaf $i$ write $g_i^{\mathrm{des}}, p_i^{\mathrm{des}}$ for the states at the lower (descendant) node of its branch; at leaves, the descendant states are the observed data. Write $p_i = p_i^{\mathrm{des}}$ and $g_i = g_i^{\mathrm{des}}$. For binary data, let $n_{ab}$ be the number of leaves with phenotype state $a$ and genotype state $b$, for $a, b \in \{0, 1\}$. These are the four leaf state combinations.

The terminal score is

$$\text{Score}_1 = \left|\frac1n \sum_{i=1}^{n} \Big[p_i^{\mathrm{des}} g_i^{\mathrm{des}} + (1 - p_i^{\mathrm{des}})(1 - g_i^{\mathrm{des}}) - (1 - p_i^{\mathrm{des}}) g_i^{\mathrm{des}} - p_i^{\mathrm{des}}(1 - g_i^{\mathrm{des}})\Big]\right| \quad (\text{sum over leaves}).$$

**Proposition.** The bracket in $\text{Score}_1$ equals $(2p - 1)(2g - 1)$, so $\text{Score}_1 = \big|\frac1n\sum_{\text{leaves}} (2p_i - 1)(2g_i - 1)\big|$; for binary data it is $|n_{11} + n_{00} - n_{10} - n_{01}|/n$ in terms of the four leaf state combinations. It ignores ancestral reconstruction and is robust to errors in the tree.

## Expansion

The identity is the expansion $(2p-1)(2g-1) = 4pg - 2p - 2g + 1 = pg + (1-p)(1-g) - (1-p)g - p(1-g)$.

## Sources

- Collins C, Didelot X, "A phylogenetic method to perform genome-wide association studies in microbes that accounts for population structure and recombination" (2018), Methods, Tests of association, Equation (1), <https://doi.org/10.1371/journal.pcbi.1005958>, PMCID PMC5814097.
