# REML removes PCs from the random effect

This page asks how PC-Select estimates its variance components when the same principal components could enter a mixed model twice: once as fixed effects and once implicitly through the random effect built from the genotypes.

**Setting.** PC-Select, as defined in [PC-Select method](pc-select-method.md), models the phenotype $y \in \mathbb{R}^n$ of $n$ individuals as $y = X\alpha + u + \varepsilon$, with $u \sim N(0, \sigma_g^2 K)$ and $\varepsilon \sim N(0, \sigma_e^2 I)$. The matrix $X$ holds the covariates together with the top $k$ principal components of the genotype matrix $W$, which are the $k$ leading eigenvectors of $WW^\top$. The vector $\alpha$ holds their weights. The genetic relationship matrix $K$ is formed from the genotypes $W$ of the selected background SNPs, $\sigma_g^2$ and $\sigma_e^2$ are the variance components, and $I$ is the $n \times n$ identity. The fixed-effect space is the column space of $X$. Projecting the genotype matrix onto its orthogonal complement means replacing $W$ by $(I - X(X^\top X)^{-1}X^\top)W$.

**Lemma.** In PC-Select, the variance components $\sigma_g^2$ and $\sigma_e^2$ are estimated by restricted maximum likelihood, which projects the genotype matrix onto the orthogonal complement of the fixed-effect space, so the principal components do not simultaneously enter the model as fixed effects and through the random effect.

## Depends on

- [PC-Select method](pc-select-method.md)
- [Residual as projection onto the orthogonal complement](../adjusted-eq-star-projection-orthogonal.md)
- [Variance components of the linear mixed model](../../bolt-lmm-mixed-model-association/model.md): the mixed model with a random effect of covariance proportional to the GRM
- [REML projection matrix](../../../greml-and-haseman-elston-estimation-of-snp-herit/reml-proj.md): restricted maximum likelihood on error contrasts orthogonal to the fixed effects

## Proof depends on

None.

## Expansion

Including the components as fixed effects removes the ancestry signal from both the phenotype and the genotypes. Restricted maximum likelihood makes this removal exact for the variance-component estimate because it works in the orthogonal complement of the fixed-effect space, which avoids the ill-posedness that arises when structure is modeled twice.

## Sources

- G. Tucker, A. L. Price and B. Berger, "Improving the power of GWAS and avoiding confounding from population stratification with PC-Select", Genetics 197 (2014), 1045–1049, main text (paragraph discussing Janss et al. 2012), <https://doi.org/10.1534/genetics.114.164285>, PMCID PMC4096359.
