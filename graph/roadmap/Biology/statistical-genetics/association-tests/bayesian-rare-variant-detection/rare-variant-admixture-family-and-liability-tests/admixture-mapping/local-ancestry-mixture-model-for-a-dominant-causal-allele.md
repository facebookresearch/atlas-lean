# Local-ancestry mixture model for a dominant causal allele

**Model.** An individual of a two-way admixed population has $k \in \{0, 1, 2\}$ haplotypes of ancestry $E$ at a locus and $2 - k$ of ancestry $A$. A biallelic causal variant has allele $H$ with probability $P_E \in [0, 1]$ on a haplotype of ancestry $E$ and $P_A \in [0, 1]$ on one of ancestry $A$, and the two haplotypes carry $H$ independently. Given the alleles, the phenotype $Y$ is normal with mean $\mu_H \in \mathbb R$ and standard deviation $\sigma_H > 0$ in carriers of at least one $H$ allele (dominance), and normal with mean $\mu_L \in \mathbb R$ and standard deviation $\sigma_L > 0$ in non-carriers. Write $\varphi(\cdot\,; \mu, \sigma)$ for the normal density with mean $\mu$ and standard deviation $\sigma$.

**Proposition.** For local ancestry $k$, the probability that at least one of the two haplotypes carries $H$ is

$$c_k = 1 - (1 - P_E)^{k}(1 - P_A)^{2-k},$$

and $Y$ has the two-component normal mixture density

$$g_k(y) = c_k\,\varphi(y; \mu_H, \sigma_H) + (1 - c_k)\,\varphi(y; \mu_L, \sigma_L).$$

For independent individuals $n = 1, \dots, N$ with local ancestries $k_n$, the phenotypes $(y_1, \dots, y_N)$ have the density $\prod_n g_{k_n}(y_n)$ with respect to Lebesgue measure on $\mathbb R^N$. So at observed $(k_n, y_n)$ this product is the likelihood of the six parameters $(P_E, P_A, \mu_H, \sigma_H, \mu_L, \sigma_L)$. The mean phenotypes at local ancestries $2$ and $0$ satisfy

$$\mathbb E[Y \mid k = 2] - \mathbb E[Y \mid k = 0] = (\mu_H - \mu_L)\bigl[(1 - P_A)^2 - (1 - P_E)^2\bigr] = (\mu_H - \mu_L)(P_E - P_A)(2 - P_E - P_A),$$

and this difference is at most $2\,|\mu_H - \mu_L|\,|P_E - P_A|$ in absolute value.

## Remarks

The source's claims beyond the statement above. Reich et al. maximize the likelihood over the other parameters on a grid of values of $P_A$ or $P_E$, which gives marginal likelihood curves and bounds on the frequencies of the causal allele in the two source populations. For neutrophil counts in African Americans, with local ancestry at chromosome 1q23, they obtain a frequency of the allele that raises the count below $4.9\%$ in Africans and above $95.2\%$ in Europeans, a differentiation above $91.9\%$. Only a handful of known variants in the admixture peak are that differentiated, which gave priority to the Duffy-null variant (Results and Figure 1) (not read; unverified).

## Sources

- D. Reich, M. A. Nalls, W. H. L. Kao, E. L. Akylbekova, A. Tandon, N. Patterson, J. Mullikin, W.-C. Hsueh, C.-Y. Cheng, J. Coresh, E. Boerwinkle, et al., *Reduced neutrophil count in people of African descent is due to a regulatory variant in the Duffy antigen receptor for chemokines gene*, PLoS Genetics 5 (2009), e1000360, <https://doi.org/10.1371/journal.pgen.1000360>, PMCID PMC2628742. Results, "The Causal Allele must be >91% Differentiated between Africans and Europeans" (six-parameter model, likelihood over 6,005 individuals, bounds $P_A < 4.9\%$, $P_E > 95.2\%$), and Figure 1. The carrier probability and mean-difference identity are derived here from the stated model.
