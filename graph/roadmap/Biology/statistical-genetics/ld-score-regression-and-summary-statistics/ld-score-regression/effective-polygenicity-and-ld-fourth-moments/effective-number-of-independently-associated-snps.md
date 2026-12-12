# Effective number of independently associated SNPs

Let $M$ SNPs have causal effects $\beta = (\beta_1, \dots, \beta_M)$ in standardized units (phenotypic standard deviations per standard deviation of genotype), drawn from a law $P$, and let $R$ be the LD matrix, with marginal effects $\alpha = R\beta$. Write $\mathbb E$ for the average, over a uniformly random SNP $i$, of the expectation under $P$. The **effective number of independently associated SNPs** is

$$M_e = \frac{3M}{\kappa_e}, \qquad \kappa_e = \frac{3\,\mathbb E(\alpha^2\beta^2) - 2\,\mathbb E(\beta^4)}{\mathbb E(\alpha\beta)^2}.$$

With no LD ($R = I$) this is $M_e = 3M/\kappa$ with $\kappa = \mathbb E[\beta^4]/\mathbb E[\beta^2]^2$, scaled so that a Gaussian (infinitesimal) architecture with independent SNPs gives $M_e = M$.

**Random-effects model.** Suppose $R$ is fixed and the effects are independent with $\beta_i \sim \mathcal N(0, \sigma_i^2)$, $\Sigma = \operatorname{diag}(\sigma_1^2, \dots, \sigma_M^2)$ and $h^2 = \operatorname{Tr}(\Sigma)$. The heritability-weighted average $\mathbb E_{h^2}$ picks SNP $i$ with probability $\sigma_i^2/h^2$. Then $M\,\mathbb E(\alpha\beta) = h^2$, and normality ($\mathbb E(\beta_i^4) = 3\sigma_i^4$) gives $M_e = h^2/\mathbb E_{h^2}(\alpha^2)$, where $\mathbb E_{h^2}(\alpha^2) = h^{-2}\sum_i \sigma_i^2\, \mathbb E(\alpha_i^2)$ is the "average unit of heritability"; when $R = I$ this is

$$M_e = \frac{\left(\sum_i \sigma_i^2\right)^2}{\sum_i \sigma_i^4}.$$

Further properties in this model:

1. **Bound on discoverable heritability.** For any threshold $T > 0$ on the squared marginal effect, the fraction of heritability explained by SNPs with $\alpha^2 > T$ satisfies

$$P_{h^2}(\alpha^2 > T) \le \frac{\mathbb E_{h^2}(\alpha^2)}{T} = \frac{h^2}{M_e\, T}.$$

2. **Infinitesimal limit.** In the homogeneous infinitesimal model, where every SNP is causal with independent normal effects of a common variance ($\beta \sim \mathcal N(0, \sigma^2 I_M)$), $M_e$ equals the effective number of independent SNPs $M_{\mathrm{indep}}$ (the number of SNPs divided by the mean LD score). Normality alone is not enough: with $R = I$ and two independent normal effects with variances proportional to $1$ and $4$, the random-effects formula gives $M_e = 25/17$, while $M_{\mathrm{indep}} = 2$.

## Remarks

The source's claims beyond the statement above. "In these units, the squared effect size of a SNP is equal to the heritability it explains, and the kurtosis describes how evenly heritability is spread across SNPs." (Material and Methods, after Equation 1) "The fourth moment heavily weights SNPs with the largest effects, such that if m large-effect SNPs explain most heritability, then $M_e$ will be close to m, irrespective of how many other SNPs may have small nonzero effects." (Material and Methods, before Equation 1) "For example, if 4 causal SNPs each contribute 1/6 of heritability (2/3 of heritability in total) and 96 other causal SNPs have much smaller effects (standardized causal effects drawn from a mixture of two Gaussian distributions), then the average unit of heritability is approximately (1/6 × 2/3 = 1/9), and $M_e \approx 9$ (Figure 2A bottom)." (Material and Methods, after Equation 1) "We note that if several causal SNPs are in very strong linkage disequilibrium (LD) […], then $M_e$ counts them as a single associated SNP, hence our use of the term 'independently associated'" (Material and Methods, before Equation 1) "When T is a significance threshold (for example, T = (30/N) corresponds to genome-wide significance), this bound is most relevant at low sample size." (Appendix A, "Properties of $M_e$", Missing Heritability) "If Σ is given, there is a simple expression for the optimal risk prediction accuracy; this expression provides an upper bound on prediction accuracy in the case that Σ is not given: $E(r^2) = h^2 E_{h^2}\bigl(\frac{\alpha^2}{\alpha^2 + 1/N}\bigr)$. (Equation A8)" "At large N, prediction accuracy converges to $h^2$. At small N, it is approximately a linear function of sample size with slope inversely proportional to $M_e$: $E(r^2) \approx N h^2 E_{h^2}(\alpha^2) = N h^4/M_e$. (Equation A9)" (Appendix A, "Properties of $M_e$", Polygenic Prediction Accuracy) "Under an infinitesimal model, where every SNP is causal with a normally distributed causal effect size, $M_e$ is equal to the effective number of independent SNPs ($M_{indep}$). $M_{indep}$ is defined as the number of SNPs divided by the average LD score, or in notation similar to Equation A6, as $M_{indep} = \frac{\operatorname{Tr}(R)^2}{\operatorname{Tr}(R^2)}$. (Equation A10)" (Appendix A, "Properties of $M_e$", Effective Number of Independent SNPs) "If there are two SNPs in perfect LD, there is no way to tell based on GWAS data whether one or both of them are causal. […] However, because both SNPs have identical values of $E(\alpha^2)$, the value of $E_{h^2}(\alpha^2)$ (and therefore $M_e$) is unaffected." (Appendix A, "Properties of $M_e$", Identifiability) "We compared per-SNP $M_e$ estimates for common and low-frequency SNPs across 15 well-powered traits (Figure 4A and Table 1). Polygenicity was 3.9× (95% CI: 2.9–5.2×), smaller for low-frequency SNPs than for common SNPs on average, with substantial variation across traits." (Results, "Unequal Polygenicity of Common and Low-Frequency SNPs across 33 Complex Traits") "Here, we investigate the hypothesis that negative selection flattens the distribution of heritability across the genome, explaining the extreme polygenicity of complex traits." (Introduction)

## Depends on

- [Mean LD score](../mean-ldscore.md)

## Sources

- L. J. O'Connor, A. P. Schoech, F. Hormozdiari, S. Gazal, N. Patterson and A. L. Price, "Extreme polygenicity of complex traits is explained by negative selection", The American Journal of Human Genetics 105 (2019), 456–476, Material and Methods (Equation 1) and Appendix A ("Definitions of $M_e$", "Properties of $M_e$", Equations A3–A10, with Equations A3–A6 and A10 for the infinitesimal limit; "Equivalence of $M_e$ Definitions" and "Polygenic Prediction Accuracy", Equations A21–A31), <https://doi.org/10.1016/j.ajhg.2019.07.003> (PMC6732528).
