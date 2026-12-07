# treeWAS subsequent score as a branch integral

This page is about the subsequent score of treeWAS. This score measures the association between one biallelic locus and a phenotype, and it sums a polynomial term over the branches of a phylogeny. The page asks how this branch term relates to the leaf association term when the states vary continuously along a branch.

**Setting.** Let a rooted phylogeny of $n$ sampled genomes have $n_b$ branches. For a biallelic locus, let $g \in [0,1]$ be the genotype state (presence of the allele, or its posterior probability from ancestral reconstruction) and for the phenotype let $p \in [0,1]$ (binary, or a continuous phenotype rescaled to $[0,1]$). For branch $i$ write $g_i^{\mathrm{anc}}, p_i^{\mathrm{anc}}$ for the reconstructed states at its upper (ancestral) node and $g_i^{\mathrm{des}}, p_i^{\mathrm{des}}$ for its lower (descendant) node; at leaves, the descendant states are the observed data. On a fixed branch $i$ the subscript is dropped, and $p^{a}, g^{a}, p^{d}, g^{d}$ are short for $p_i^{\mathrm{anc}}, g_i^{\mathrm{anc}}, p_i^{\mathrm{des}}, g_i^{\mathrm{des}}$. The leaf-style association of states $p, g$ is the term $(2p - 1)(2g - 1)$, which is the summand of the treeWAS terminal score over the leaves. The branch term of branch $i$ is its summand in

$$\text{Score}_3 = \left|\sum_{i=1}^{n_b} \Big[\tfrac43 p_i^{\mathrm{anc}} g_i^{\mathrm{anc}} + \tfrac23 p_i^{\mathrm{anc}} g_i^{\mathrm{des}} + \tfrac23 p_i^{\mathrm{des}} g_i^{\mathrm{anc}} + \tfrac43 p_i^{\mathrm{des}} g_i^{\mathrm{des}} - p_i^{\mathrm{anc}} - p_i^{\mathrm{des}} - g_i^{\mathrm{anc}} - g_i^{\mathrm{des}} + 1\Big]\right| .$$

**Proposition.** If $p$ and $g$ are interpolated linearly along branch $i$, $P(s) = p^{\mathrm{anc}} + s(p^{\mathrm{des}} - p^{\mathrm{anc}})$, $G(s)$ likewise, $s \in [0,1]$, then the branch term equals $\int_0^1 \big(2P(s) - 1\big)\big(2G(s) - 1\big)\, ds$, so $\text{Score}_3$ integrates the leaf-style association over the whole tree; it rewards association maintained across branches even when the genotype and phenotype changed on different, successive branches.

## Expansion

For the branch term, $\int_0^1 P G\, ds = \tfrac13 p^{a}g^{a} + \tfrac16 p^{a}g^{d} + \tfrac16 p^{d}g^{a} + \tfrac13 p^{d}g^{d}$ and $\int_0^1 2P\,ds = p^{a} + p^{d}$; substituting into $4PG - 2P - 2G + 1$ gives the summand of $\text{Score}_3$.

## Sources

- Collins C, Didelot X, "A phylogenetic method to perform genome-wide association studies in microbes that accounts for population structure and recombination" (2018), Methods, Tests of association, Equation (3) and S3 Appendix, <https://doi.org/10.1371/journal.pcbi.1005958>, PMCID PMC5814097.
