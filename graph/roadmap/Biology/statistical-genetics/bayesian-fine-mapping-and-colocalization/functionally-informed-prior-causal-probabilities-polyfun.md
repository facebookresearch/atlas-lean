# Functionally informed prior causal probabilities (PolyFun)

**Model.** The SNPs $i = 1, \dots, M$ have random effects $\beta_i$ on a probability space. Functional annotations are fixed conditioning data: $p_i \in [0, 1]$ is the slab weight of SNP $i$ at its observed annotations, and the causal variance $\sigma^2_c > 0$ is shared by all SNPs. Each effect has the point-normal law

$$\beta_i \sim \begin{cases} N(0, \sigma^2_c) & \text{with probability } p_i,\\ 0 & \text{otherwise.}\end{cases}$$

Call $\operatorname{var}[\beta_i]$ the per-SNP heritability of SNP $i$.

**Proposition.** Under this model, for every SNP $i$, $\mathbb E[\beta_i] = 0$, $P(\beta_i \ne 0) = p_i$ and

$$P(\beta_i \ne 0) = \frac{\operatorname{var}[\beta_i]}{\sigma^2_c},$$

so prior causal probabilities are proportional to per-SNP heritabilities. For every finite set $L$ of SNPs with $\sum_{j \in L} P(\beta_j \ne 0) > 0$, the weights

$$w_i = \frac{P(\beta_i \ne 0)}{\sum_{j \in L} P(\beta_j \ne 0)} = \frac{\operatorname{var}[\beta_i]}{\sum_{j \in L} \operatorname{var}[\beta_j]} \qquad (i \in L)$$

are non-negative and sum to one, and for all real numbers $\mathrm{BF}_j$ ($j \in L$) the single-effect posterior inclusion probabilities they give satisfy

$$\frac{w_i\,\mathrm{BF}_i}{\sum_{j \in L} w_j\,\mathrm{BF}_j} = \frac{\operatorname{var}[\beta_i]\,\mathrm{BF}_i}{\sum_{j \in L} \operatorname{var}[\beta_j]\,\mathrm{BF}_j},$$

where a quotient with denominator $0$ is read as $0$. In every stratified LD-score model whose effects are these $\beta_i$, the per-SNP effect variance (raw second moment) $\sigma^2_i$ equals the per-SNP heritability $\operatorname{var}[\beta_i]$.

## Remarks

The source's claims beyond the statement above. Weissbrod et al. (2020), Online Methods, "PolyFun fine-mapping method": "We model standardized phenotypes $y$ using the linear model $y=\sum_i x_i\beta_i+\epsilon$, where $x_i$ denotes standardized SNP genotypes, $\beta_i$ denotes effect size, and $\epsilon$ is a residual term." Same section: "(we refer to this quantity as per-SNP heritability because the total SNP-heritability $\operatorname{var}[\sum_i x_i\beta_i \mid \mathbf a]$ is equal to $\sum_i \operatorname{var}[\beta_i \mid \mathbf a_i]$, assuming that causal SNP effects have zero mean and are uncorrelated with other SNP effects and with other SNPs conditional on $\mathbf a$)". Same section: "PolyFun avoids directly estimating the proportionality factor $1/\operatorname{var}[\beta_i \mid \beta_i \ne 0]$ by constraining the prior causal probabilities $P(\beta_i \ne 0 \mid \mathbf a_i)$ in each tested locus to sum to 1.0. This constraints implies that each locus is a-priori expected to harbor one causal SNP, consistent with previous fine-mapping methods (this constraint is ignored by PolyFun + SuSiE because it is invariant to scaling of prior causal probabilities)." Same section: "S-LDSC uses the linear model $\operatorname{var}[\beta_i \mid \mathbf a_i]=\sum_c\tau_c a_{ic}$ and jointly estimates all $\tau_c$ parameters by minimizing the term $\sum_i(\chi_i^2-n\sum_c\tau_c l(i,c)-nb-1)^2$, where $c$ are functional annotations, $\tau_c$ is the coefficient of annotation $c$, $\chi_i^2$ is the $\chi^2$ statistic of SNP $i$, $n$ is the sample size, $b$ measures the contribution of confounding biases, and $l(i,c)=\sum_j r_{ij}^2 a_{jc}$." Same section: "The key idea is to approximate arbitrary complex functional forms of $\operatorname{var}[\beta_i \mid \mathbf a_i]$ via a piecewise-constant function. To do this, PolyFun partitions SNPs with similar estimated values of $\operatorname{var}[\beta_i \mid \mathbf a_i]$ (estimated via a possibly misspecified model) into non-overlapping bins; estimates the SNP-heritability causally explained by each bin $b$; and specifies $\operatorname{var}[\beta_i \mid \mathbf a_i]$ for SNPs in bin $b$ as the SNP-heritability causally explained by bin $b$ divided by the number of SNPs in bin $b$. PolyFun avoids winner's curse by using different data for partitioning SNPs and for per-bin heritability estimation." Results, "Overview of methods": "The L2 regularization in step 1 improves the accuracy of per-SNP heritability estimation; the partitioning into odd and even chromosomes in steps 1–2 and the exclusion of the target chromosome in step 4 prevents winner's curse; and the re-estimation of per-SNP heritabilities in step 4 ensures robustness to model misspecification." Same section: "A key distinction between PolyFun and previous functionally-informed fine-mapping methods is the use of the entire genome and a large number of functional annotations to estimate prior causal probabilities." Abstract: "In analyses of 49 UK Biobank traits (average $N$=318K), PolyFun+SuSiE identified 3,025 fine-mapped variant-trait pairs with posterior causal probability >0.95, a >32% improvement vs. SuSiE."

## Expansion

Statement prerequisites:

- [Stratified LD-score regression](../ld-score-regression-and-summary-statistics/stratified-ld-score-regression/integral-chi-sq-of-annot.md)
- [Posterior inclusion probability](pip.md)

## Sources

- O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and polygenic localization of complex trait heritability", Nature Genetics (2020), Results Eq. (1) and Online Methods ("PolyFun fine-mapping method", Eq. (2)), <https://doi.org/10.1038/s41588-020-00735-5>.
