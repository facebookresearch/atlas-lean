# Combining sequenced and imputed association statistics: effective sample size $n + r^2 m$

Suppose a variant is tested in $n$ sequenced individuals and, separately, in $m$ individuals whose genotypes are imputed with squared correlation $r^2 \in (0, 1]$ between imputed dosage and true genotype. Assume the two statistics are independent with

$$Z_n^{\mathrm{seq}} \sim N(\eta \sqrt n, 1), \qquad Z_m^{\mathrm{imp}} \sim N(\eta \sqrt{r^2 m}, 1),$$

where $\eta$ is an effect-size parameter. Define the sample-size weighted meta-analysis statistic

$$Z_{nm} = c_{nm}^{1/2} Z_n^{\mathrm{seq}} + (1 - c_{nm})^{1/2} Z_m^{\mathrm{imp}}, \qquad c_{nm} = \frac{n}{n + r^2 m},$$

with $c_{nm} = 0$ when $n = m = 0$.

Then $Z_{nm} \sim N\bigl(\eta \sqrt{n + r^2 m}, 1\bigr)$. For $\eta > 0$ this choice maximizes the mean among all $a Z_n^{\mathrm{seq}} + b Z_m^{\mathrm{imp}}$ with $a^2 + b^2 = 1$; for every $\eta$ it maximizes the absolute value of the mean. For $0 < \alpha < 1$, the two-sided level-$\alpha$ power is

$$1 - \int_{-z_{1-\alpha/2}}^{z_{1-\alpha/2}} \phi\bigl(u - \eta\sqrt{n + r^2 m}\bigr)\, du,$$

where $\phi$ is the standard normal density and $z_{1-\alpha/2}$ its $1 - \alpha/2$ quantile.

## Sources

- C. Quick, P. Anugu, S. Musani et al., "Sequencing and imputation in GWAS: cost-effective strategies to increase power and genomic coverage across diverse populations", *Genetic Epidemiology* 44 (2020), <https://doi.org/10.1002/gepi.22326> (PMC7449570). Section 2.3, the combined statistic $Z_{nm}$ and the power formula.
