# Asymptotic conservativeness of the JLIM p-value

This page asks how the JLIM test behaves when the two traits have distinct causal variants in the same locus. Its p-value is calibrated against the null of no secondary-trait causal variant, so the question is how that p-value relates to the null of distinct causal variants.

Two traits are measured in non-overlapping samples: a primary trait with z-scores $Z = (z_i)$ and a secondary trait with z-scores $W = (w_i)$ at the same $M$ SNPs. Each trait is assumed to have at most one causal variant in the locus. Fix a resolution $\theta \in (0,1)$ and let $N^1_\theta(i)$ and $N^2_\theta(i)$ be the sets of SNPs $j$ with $r^2_{ij} > \theta$ in the LD panels of the two studies. Here $r_{ij}$ is the Pearson correlation between the genotypes of SNPs $i$ and $j$. Let $L_1(i)$ and $L_2(i)$ be the likelihoods that SNP $i$ is the causal variant for the primary and secondary trait, and let $m^*$ be the SNP most associated with the primary trait. The [JLIM statistic](jlim-statistic-for-a-shared-causal-variant.md) is
$$\Lambda = \sum_{i \in N^1_\theta(m^*)} L_1(i)\left(\log L_2(i) - \max_{j \notin N^2_\theta(i)} \log L_2(j)\right).$$

When SNP $c$ is the only causal variant for a trait, the z-score of each SNP $i$ is normally distributed with mean $r_{ic}\lambda_c$ and variance $1$. The number $\lambda_c$ is the non-centrality of the causal variant. $H_0$ is the hypothesis that the secondary trait has no causal variant in the locus. $H_2$ is the hypothesis that both traits have a causal variant and the two are distinct, that is, $r^2 < \theta$ between them. For a threshold $l$, the observed value of $\Lambda$, $P(\Lambda \ge l \mid H)$ is the probability that $\Lambda$ is at least $l$ when the data follow hypothesis $H$, and $P_{\mathrm{JLIM}}$ is the JLIM p-value.

**Theorem.** The p-value is computed by permuting secondary-trait phenotypes, i.e. under $H_0$: no causal variant for the secondary trait. Under $H_2$: distinct causal variants, the paper shows that, as the non-centrality of the causal variants grows, $P_{\mathrm{JLIM}} = P(\Lambda \ge l \mid H_0) \ge P(\Lambda \ge l \mid H_2)$, so a test calibrated under $H_0$ is asymptotically conservative against $H_2$.

## Depends on

- [JLIM statistic for a shared causal variant](jlim-statistic-for-a-shared-causal-variant.md)

## Proof depends on

- [JLIM statistic for a shared causal variant](jlim-statistic-for-a-shared-causal-variant.md)

## Sources

- S. Chun, A. Casparino, N. A. Patsopoulos et al., "Limited statistical evidence for shared genetic effects of eQTLs and autoimmune-disease-associated loci in three major immune-cell types", Nature Genetics (2017), Online Methods, "Joint likelihood mapping (JLIM)" (proof in the Supplementary Notes), <https://doi.org/10.1038/ng.3795> (PMC5374036).
