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

## Expansion

Statement prerequisites:

- [Stratified LD-score regression](../ld-score-regression-and-summary-statistics/stratified-ld-score-regression/integral-chi-sq-of-annot.md)
- [Posterior inclusion probability](pip.md)

## Sources

- O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and polygenic localization of complex trait heritability", Nature Genetics (2020), Results Eq. (1) and Online Methods ("PolyFun fine-mapping method", Eq. (2)), <https://doi.org/10.1038/s41588-020-00735-5>.
