# RDR covariance model

This page gives the model for the covariance matrix of a vector of phenotypes that relatedness disequilibrium regression (RDR) fits. The model is written with the variance components of the RDR variance decomposition and three relatedness matrices built from probands and their parents.

Let $\mathbf Y$ be a vector of observations of a quantitative phenotype $Y$ on individuals from a population whose members have both parents genotyped. Assume direct genetic effects are additive and there is no gene-by-environment interaction. As in [RDR variance decomposition of a phenotype](rdr-variance-decomposition-of-a-phenotype.md), $v_g$ is the variance explained by direct genetic effects, $v_{e\sim g}$ is the variance of the environmental component correlated with parental genotype (including parental genetic nurture), $c_{g,e}$ is twice the covariance between the direct genetic component and that environmental component, and $\epsilon$ is the component of the phenotype uncorrelated with both proband and parental genotypes; $\operatorname{Cov}(\epsilon)$ is the covariance matrix of the vector of these components.

Let $[R]_{ij}$ be the realized (identity-by-descent) relatedness of $i$ and $j$, the fraction of the genome they share in segments inherited from a common ancestor; $[R_{\mathrm{par}}]_{ij}$ the relatedness of the parents of $i$ with the parents of $j$; and $[R_{o,\mathrm{par}}]_{ij}$ the relatedness of each of $i, j$ with the parents of the other.

**Proposition.** For a vector $\mathbf Y$ of phenotypes,

$$\operatorname{Cov}(\mathbf Y) = v_g R + v_{e\sim g} R_{\mathrm{par}} + c_{g,e} R_{o,\mathrm{par}} + \operatorname{Cov}(\epsilon).$$

RDR fits this model with the working assumption $\operatorname{Cov}(\epsilon) = \sigma^2 I$, where $\sigma^2$ is a residual variance and $I$ is the identity matrix.

The factor two in $c_{g,e}$ matches the source's calibration. With $l$ SNPs, the source standardises the $n \times l$ offspring genotype matrix $G$ to variance one and the parental genotype matrix $G_{par}$ (the sum of the maternal and paternal genotype matrices) to "mean zero and variance two", and builds $R_{o,par}^{snp} = (2l)^{-1}(G G_{par}^T + G_{par} G^T)$, "calculated in this way to ensure estimates of vg, ve~g, and cg,e are properly calibrated". Then $[R_{o,\mathrm{par}}]_{ii} \approx 1$, and since $\operatorname{Var}(D + E + \epsilon) = \operatorname{Var} D + \operatorname{Var} E + 2\operatorname{Cov}(D, E) + \operatorname{Var}\epsilon$, with $D$ and $E$ the direct genetic and parentally correlated environmental components, the diagonal of the covariance model reproduces the decomposition only when $c_{g,e} = 2\operatorname{Cov}(D, E)$.

## Depends on

- [GREML covariance matrix](../../greml-and-haseman-elston-estimation-of-snp-herit/greml-cov.md)
- [RDR variance decomposition of a phenotype](rdr-variance-decomposition-of-a-phenotype.md)

## Proof depends on

- [RDR variance decomposition of a phenotype](rdr-variance-decomposition-of-a-phenotype.md)

## Expansion

The model reduces to GREML (with $R$ in place of the SNP relationship matrix) when the parental terms are dropped. Replacing all three matrices by SNP-based estimates gives RDR-SNP.

## Sources

- A. I. Young, M. L. Frigge, D. F. Gudbjartsson, et al., "Relatedness disequilibrium regression estimates heritability without environmental bias", *Nature Genetics* (2018), <https://doi.org/10.1038/s41588-018-0178-9> (PMC6130754; Equation (2), section "RDR covariance model").
