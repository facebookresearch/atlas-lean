# ENLOC enrichment parameterization of colocalization priors

For a variant let $d \in \{0,1\}$ indicate a causal effect on a molecular trait (for example expression of a gene) and $\gamma \in \{0,1\}$ a causal effect on a complex trait.

**Enrichment parameterization.** Write $\Pr(\gamma = 1, d = 1) = \Pr(\gamma = 1 \mid d = 1)\, p_d$ with $p_d = \Pr(d = 1)$, and

$$\operatorname{logit} \Pr(\gamma = 1 \mid d) = \alpha_0 + \alpha_1 d,$$

so $\alpha_1$ is the log odds ratio of molecular QTLs among complex-trait causal variants. The triple $(p_d, \alpha_0, \alpha_1)$ determines $p_\gamma = \Pr(\gamma = 1)$.

**Equivalence with other methods.** With coloc's per-SNP priors $p_{12} = \Pr(\gamma=1, d=1)$, $p_{\mathrm{mol}} = \Pr(\gamma=0, d=1)$ and $p_{\mathrm{cx}} = \Pr(\gamma=1, d=0)$, and $p_{00} = 1 - p_{\mathrm{mol}} - p_{\mathrm{cx}} - p_{12}$,

$$p_d = p_{\mathrm{mol}} + p_{12}, \qquad \alpha_0 = \log\frac{p_{\mathrm{cx}}}{p_{00}}, \qquad \alpha_1 = \log\frac{p_{12}\, p_{00}}{p_{\mathrm{mol}}\, p_{\mathrm{cx}}}.$$

eCAVIAR's prior independence of $\gamma$ and $d$ is the case $\alpha_1 = 0$, that is $\Pr(\gamma=1, d=1) = p_\gamma p_d$.

## Remarks

The source's claims beyond the statement above.

- "All known probabilistic colocalization approaches aim to compute Equation 1, which is carried out by applying the Bayes rule" (Hukku et al. 2021, Material and methods, "Statistical framework of probabilistic colocalization analysis", Equations 1 and 2).
- "In the current practice, eQTL and GWAS data are typically obtained from non-overlapping cohorts, and all methods compute the likelihood by" (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity", Equation 5).
- "Based on our real data analysis of 4,091 GWAS traits and the eQTL data from the GTEx project (Figure 5), we consider" $\alpha_1 \in [0, 5]$ "a meaningful range in practical colocalization analysis. Within this range, SNP-level colocalization probabilities are generally sensitive to the enrichment prior specification." (Hukku et al. 2021, Results, "Specification of enrichment prior").
- "Specifically, when the eQTL and GWAS association evidence are both strong or weak, the resulting colocalization probabilities are relatively stable with respect to the changes of the enrichment prior." (Hukku et al. 2021, Results, "Specification of enrichment prior").
- "On the other hand, SNPs with modest association evidence from either GWAS or eQTL analysis are most sensitive to the prior specification, as a strong enrichment assumption can significantly increase the corresponding probability of colocalization." (Hukku et al. 2021, Results, "Specification of enrichment prior", Figure 1).
- "From the numerical experiment, we observe that aggressively setting a high enrichment value tends to flag many more colocalization sites than setting a conservative value. However, this is also dangerous for inflating false-positive colocalization findings." (Hukku et al. 2021, Results, "Specification of enrichment prior").
- "Nevertheless, simply setting" $\alpha_1 = 0$ "in all circumstances can be too conservative and lead to a severe loss of power." (Hukku et al. 2021, Results, "Specification of enrichment prior").
- "In the case that such historical information is unavailable, we recommend to estimate required hyper-parameters from the observed data. One of the established estimation procedures is implemented in ENLOC/fastENLOC, where … are estimated by jointly analyzing the eQTL and GWAS data via a multiple imputation procedure" (Hukku et al. 2021, Results, "Specification of enrichment prior").
- "The second strategy, used by coloc, directly computes each trait’s marginal likelihood from summary statistics under a simplifying assumption of no allelic heterogeneity." (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity").
- "Under the assumption of no AH, there is, at most, one causal SNP within a locus for a given trait." (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity").
- "The primary rationale for the OCV assumption is computational (rather than biological): if the assumption holds, the LD information within the locus of interest becomes obsolete for likelihood evaluation, and the computation can be carried out analytically based on single-variant association test statistics." (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity").
- "We provide the true priors for coloc analysis, and the fastENLOC analysis estimates the enrichment prior directly from the data." (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity").
- "In all of our simulated scenarios, we find that both types of approaches control the false discovery rate (FDR). However, when AH is presented, the power of coloc is approximately half of the power of fastENLOC." (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity", Table 1).

## Sources

- A. Hukku, M. Pividori, F. Luca, R. Pique-Regi, H. K. Im and X. Wen, "Probabilistic colocalization of genetic variants from complex and molecular traits: promise and limitations", *American Journal of Human Genetics* 108 (2021), 25–35, <https://doi.org/10.1016/j.ajhg.2020.11.012> (PMC7820626; Equations 1–5, sections "Statistical framework of probabilistic colocalization analysis" and "Specification of enrichment prior"; the coloc parameter conversion is rederived from Equation 4).
