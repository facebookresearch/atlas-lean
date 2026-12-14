# Joint analysis test for two-stage association designs

In a two-stage case–control design for $M$ markers, a fraction $\pi \in (0, 1)$ of the cases and controls is genotyped at all markers in stage 1, and only markers whose stage-1 allele-frequency statistic satisfies $|Z_1| > c_1$ are genotyped on the remaining fraction $1 - \pi$ in stage 2, giving an independent statistic $Z_2$. For equal per-individual information, the joint statistic is

$$Z_{\mathrm{joint}} = \sqrt{\pi}\,Z_1 + \sqrt{1 - \pi}\,Z_2 .$$

Take $c_1, c_2 \ge 0$. Under the null hypothesis of no association at a marker, suppose that at each sample size the two stage statistics are measurable and independent, and that their marginal laws tend to the standard normal ($Z_2$ is the statistic on the remaining sample, observed only after stage-1 selection). Then $(Z_1, Z_{\mathrm{joint}})$ converges in law to the bivariate standard normal law with correlation $\sqrt{\pi}$, and the probability that a marker is declared significant, $|Z_1| > c_1$ and $|Z_{\mathrm{joint}}| > c_2$, converges to

$$\alpha = P\bigl(|Z_1| > c_1,\ |Z_{\mathrm{joint}}| > c_2\bigr)$$

under that law. No independence between markers is assumed. The expected genotyping cost is $M\,n_1\kappa_1 + E[\#\{\text{markers passing stage 1}\}]\,n_2\kappa_2$, where $n_1, n_2$ are nonnegative integer stage sizes and $\kappa_1, \kappa_2 \ge 0$ are per-genotype costs; stage-1 passes are counted from the measurable first-stage statistics of all $M$ markers, including associated markers.

## Related topics

- [Calibrated thresholds](calibrated-thresholds.md): the joint thresholds $c_2 \ge 0$ with $P(|Z_1| > c_1, |Z| > c_2) = \alpha$ for $(Z_1, Z)$ bivariate standard normal with correlation $\sqrt{\pi}$; the set may be empty.
- [Minimum cost designs](minimum-cost-designs.md): the feasible designs with power at least a required level whose expected cost is least; such a design need not exist.
- [Maximum power designs](maximum-power-designs.md): the feasible designs with expected cost within a budget whose power is greatest; such a design need not exist.

## Sources

- S. A. Stanhope and A. D. Skol, "Improved minimum cost and maximum power two stage genome-wide association study designs", PLoS ONE 7 (2012) e42367, <https://doi.org/10.1371/journal.pone.0042367>, PMCID PMC3435377. Methods: stage-1 and stage-2 statistics, the joint test statistic, critical values, and the constrained cost and power optimization.
- A. D. Skol, L. J. Scott, G. R. Abecasis and M. Boehnke, "Joint analysis is more efficient than replication-based analysis for two-stage genome-wide association studies", Nature Genetics 38 (2006) 209–213, <https://doi.org/10.1038/ng1706>.
