# Heritability explained by local ancestry in a two-way admixed population

Let two ancestral populations $P_0, P_1$ have allele frequencies $p_{s,0}, p_{s,1} \in (0,1)$ at biallelic SNPs $s = 1, \dots, N$. An admixed diploid individual $i$ draws a global ancestry proportion $\theta_i$ from a distribution with mean $\theta \in (0,1)$. Given $\theta_i$, its maternal and paternal local ancestries $\gamma_{i,s,M}, \gamma_{i,s,P} \in \{0,1\}$ (number of copies from $P_1$) are independent $\mathrm{Ber}(\theta_i)$, and each haplotype carries the allele $g_{i,s,M} = \gamma_{i,s,M} Z_{i,s,1} + (1 - \gamma_{i,s,M}) Z_{i,s,0}$ with $Z_{i,s,k} \sim \mathrm{Ber}(p_{s,k})$ (similarly for $P$, with its own draws), the four allele draws at each SNP independent of each other and of the global ancestry and all local ancestries. Put $g_{i,s} = g_{i,s,M} + g_{i,s,P}$ and $\gamma_{i,s} = \gamma_{i,s,M} + \gamma_{i,s,P}$. Then $\mu_{g,s} = \mathbb{E}[g_{i,s}] = 2\big(\theta p_{s,1} + (1 - \theta) p_{s,0}\big)$ and $\mu_\gamma = 2\theta$, and by the law of total variance

$$\sigma_\gamma^2 = \operatorname{Var}(\gamma_{i,s}) = 2\theta(1-\theta) + 2\operatorname{Var}(\theta_i),$$

$$\sigma_{g,s}^2 = \operatorname{Var}(g_{i,s}) = 2\Big[\theta(1-\theta)(p_{s,1} - p_{s,0})^2 + \theta p_{s,1}(1 - p_{s,1}) + (1-\theta) p_{s,0}(1 - p_{s,0})\Big] + 2\operatorname{Var}(\theta_i)\,(p_{s,1} - p_{s,0})^2.$$

**Constant global ancestry.** Assume from here on that $\theta_i \equiv \theta$. Then $\sigma_\gamma^2 = 2\theta(1-\theta)$ and

$$\sigma_{g,s}^2 = \operatorname{Var}(g_{i,s}) = 2\Big[\theta(1-\theta)(p_{s,1} - p_{s,0})^2 + \theta p_{s,1}(1 - p_{s,1}) + (1-\theta) p_{s,0}(1 - p_{s,0})\Big].$$

Let the standardized phenotype follow the additive model

$$y_i = \sum_{s} \beta_s \bar g_{i,s} + \varepsilon_i, \qquad \bar g_{i,s} = \frac{g_{i,s} - \mu_{g,s}}{\sigma_{g,s}}, \qquad \operatorname{Var} y_i = 1, \qquad h^2 = \sum_s \beta_s^2,$$

with $\varepsilon_i$ independent of genotype and ancestry. Define the heritability explained by local ancestry as $h_\gamma^2 = \operatorname{Var}\big(\mathbb{E}[y_i \mid \gamma_{i,1}, \dots, \gamma_{i,N}]\big)$ and the causal-variant differentiation

$$F_{STC} = \sum_s \frac{\beta_s^2}{h^2} \, \frac{(p_{s,1} - p_{s,0})^2}{\sigma_{g,s}^2}.$$

If in addition the local ancestries $\gamma_{i,s}$ at distinct causal SNPs are uncorrelated, then exactly

$$h_\gamma^2 = 2\,\theta(1 - \theta)\, h^2\, F_{STC}.$$

## Remarks

The source's claims beyond the statement above.

- "Although though equation (4) may not be strictly true (e.g. in a population where all individuals have 1 European parent and 1 African parent), it is approximately true for African Americans. Furthermore, $\sigma_\gamma^2$ can be estimated empirically, and we do so in this work." (Online Methods, after Eq. (4))
- "We included genome-wide ancestry proportion $\theta$ and the top five principal components as fixed effects when fitting the mixed model (see Online Methods). The heritability explained by local ancestry is given by $h_\gamma^2 = \sigma_\gamma^2/(\sigma_\gamma^2+\sigma_\varepsilon^2)$." (main text, paragraph introducing the mixed model)
- "We then find the parameters $\sigma_\gamma^2$ and $\sigma_\varepsilon^2$ which maximize the likelihood of the mixed model $Y \sim N(0, K_\gamma\sigma_\gamma^2 + I\sigma_\varepsilon^2)$. […] Finally, we use the formula $h_\gamma^2 = h^2\, 2F_{STC}\,\theta(1-\theta)$ to estimate $h^2$." (Online Methods, first paragraph)

## Expansion

Under constant global ancestry, writing $\gamma_{i,s,M} - \theta$ for the centred local ancestry and $\bar\gamma_{i,s} = (\gamma_{i,s} - 2\theta)/\sigma_\gamma$, each haplotype allele decomposes as $(\gamma_{i,s,M} - \theta)(Z_{i,s,1} - Z_{i,s,0}) + \big[\theta(Z_{i,s,1} - p_{s,1}) + (1-\theta)(Z_{i,s,0} - p_{s,0})\big] + \text{const}$, so

$$\bar g_{i,s} = \frac{\sigma_\gamma}{\sigma_{g,s}} \bar\gamma_{i,s} (Z_{i,s,1} - Z_{i,s,0}) + \delta_{i,s},$$

where $\delta_{i,s}$ does not depend on local ancestry. Conditioning on all local ancestries replaces $Z_{i,s,1} - Z_{i,s,0}$ by $p_{s,1} - p_{s,0}$, giving $\mathbb{E}[y_i \mid \gamma] = \sum_s \beta_s (\sigma_\gamma/\sigma_{g,s}) \bar\gamma_{i,s} (p_{s,1} - p_{s,0})$; the source approximates its variance by $2\theta(1-\theta)\sum_s \beta_s^2 (p_{s,1}-p_{s,0})^2/\sigma_{g,s}^2$ (Eq. (8)). Local ancestry segments span megabases and tag every causal variant inside them, rare or poorly genotyped ones included, so $h_\gamma^2$ carries information on total narrow-sense $h^2$ rather than on SNP heritability; because the individuals are unrelated, the estimate is not inflated by shared environment or by epistasis as twin estimates can be. Restricting $K_\gamma$ to segments of one chromosome partitions $h^2$ along the genome.

Statement prerequisites:

- [GREML covariance matrix](../greml-cov.md)

## Sources

- N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to characterize the heritability of complex traits", Nature Genetics 46 (2014), <https://doi.org/10.1038/ng.3139> (PMC4244251). Online Methods, Equations (1)-(15), and Discussion; Eq. (4) is stated there as an approximation, with the variance of local ancestry estimated empirically. The source does not prove the variance formulas for varying global ancestry, and states Eqs. (8) and (10) as approximations without the hypothesis of uncorrelated local ancestries.
