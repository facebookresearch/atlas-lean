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

- Each currently known probabilistic colocalization method aims at Equation 1 and computes it through Bayes' rule (Hukku et al. 2021, Material and methods, "Statistical framework of probabilistic colocalization analysis", Equations 1 and 2).
- In current practice the eQTL and the GWAS data usually come from cohorts that do not overlap, and every method computes the likelihood by the same formula (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity", Equation 5).
- From their analysis of real data, 4,091 GWAS traits with the GTEx project's eQTL data (Figure 5), the authors regard $\alpha_1 \in [0, 5]$ as a sensible range for colocalization analysis in practice, a range in which the SNP-level colocalization probabilities generally respond to how the enrichment prior is specified (Hukku et al. 2021, Results, "Specification of enrichment prior").
- When the eQTL and the GWAS evidence of association are both strong, or both weak, the colocalization probabilities that result change comparatively little as the enrichment prior changes (Hukku et al. 2021, Results, "Specification of enrichment prior").
- By contrast, SNPs whose association evidence is modest, in the GWAS or in the eQTL analysis, react most to how the prior is specified, since assuming strong enrichment can raise their colocalization probability considerably (Hukku et al. 2021, Results, "Specification of enrichment prior", Figure 1).
- In the authors' numerical test, picking an enrichment value that is high, aggressively, tends to flag colocalization at far more sites than a conservative choice does, with the attendant risk of inflating the false-positive findings of colocalization (Hukku et al. 2021, Results, "Specification of enrichment prior").
- Yet fixing $\alpha_1 = 0$ whatever the situation can be overly conservative and cost a great deal of power (Hukku et al. 2021, Results, "Specification of enrichment prior").
- When no earlier information of this kind is available, the authors recommend estimating the needed hyper-parameters on the data at hand; ENLOC/fastENLOC implements one established procedure, estimating its parameters by a joint analysis of both data sets, eQTL and GWAS, through multiple imputation (Hukku et al. 2021, Results, "Specification of enrichment prior").
- The second approach, taken by coloc, obtains the marginal likelihood of each trait directly from summary statistics, on the simplifying premise that there is no allelic heterogeneity (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity").
- Assuming no AH means that a locus holds no more than one causal SNP for a given trait (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity").
- The OCV assumption serves mainly computation, not biology: when it holds, the likelihood no longer needs the LD information inside the locus under study, and it can be computed analytically from the test statistics of single-variant association (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity").
- The authors give coloc the true priors, while fastENLOC infers its enrichment prior from the data themselves (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity").
- In every scenario they simulate, both kinds of approach keep the false discovery rate (FDR) under control, but in the presence of AH coloc's power is roughly half that of fastENLOC (Hukku et al. 2021, Results, "Likelihood computation and accounting for allelic heterogeneity", Table 1).

## Sources

- A. Hukku, M. Pividori, F. Luca, R. Pique-Regi, H. K. Im and X. Wen, "Probabilistic colocalization of genetic variants from complex and molecular traits: promise and limitations", *American Journal of Human Genetics* 108 (2021), 25–35, <https://doi.org/10.1016/j.ajhg.2020.11.012> (PMC7820626; Equations 1–5, sections "Statistical framework of probabilistic colocalization analysis" and "Specification of enrichment prior"; the coloc parameter conversion is rederived from Equation 4).
