# Reference-panel LD error in summary-statistic fine-mapping

Consider two variants, one causal ($C$) and one non-causal ($N$), with population correlation $\rho$ with $|\rho| < 1$, standardized genotypes, fixed causal effect $\lambda_C$ and a GWAS of size $n$, with the analysis run at the deterministic signal surrogate $\mathbf z = \sqrt n\, R (\lambda_C, 0)$. Fine-mapping uses the FINEMAP-type Bayes factors with positive prior effect variance $s_\lambda^2$, equal prior probabilities $1/3$ on the configurations "only $C$ causal" ($\gamma_{10}$), "only $N$ causal" ($\gamma_{01}$) and "both causal" ($\gamma_{11}$), and an LD correlation $\tilde\rho = \rho + \varepsilon/\sqrt d$ estimated from a reference panel of $d$ individuals, where $\varepsilon \sim N(0, 1 - \rho^2)$.

**Exact posterior odds.**

$$\frac{\Pr(\gamma_{10} \mid D)}{\Pr(\gamma_{11} \mid D)} = \frac{N(\hat z_C \mid 0, 1 + n s_\lambda^2)\,/\,N(\hat z_C \mid 0, 1)}{N(\hat{\mathbf z} \mid \mathbf 0, \tilde R + n s_\lambda^2 \tilde R \tilde R)\,/\,N(\hat{\mathbf z} \mid \mathbf 0, \tilde R)},$$

with $\tilde R$ the $2 \times 2$ correlation matrix built from $\tilde\rho$, whenever $|\tilde\rho| < 1$ (sample sizes positive).

**Asymptotics.** Let $n, d \to \infty$ with $n = O(d^{3/2})$. Then, for fixed $\varepsilon$, for which $\tilde\rho$ is eventually valid,

$$2\log \frac{\Pr(\gamma_{10} \mid D)}{\Pr(\gamma_{11} \mid D)} \approx \log n - \frac{n}{d}\, \frac{\lambda_C^2\, \varepsilon^2}{1 - \rho^2},$$

and the expectation of the right-hand side over $\varepsilon \sim N(0, 1 - \rho^2)$, which is integrable, is exactly

$$\log n - \frac{n}{d}\lambda_C^2 .$$

Here $\approx$ means equality up to terms that stay bounded as $n$ and $d$ grow, which need not vanish.

The factor $2$ follows the source's Equations A1–A3 and corrects its omission in the printed A4–A5.

Hence, within this regime, for fixed $\lambda_C \ne 0$, if $(n/d)/\log n \to \infty$, so that $(n/d)\lambda_C^2$ grows faster than $\log n$, the false configuration with two causal variants is on average favoured, while if $d$ grows proportionally to $n$ the evidence for the true configuration grows like $\log n$ (its ratio to $\log n$ tends to $1$), as does the exact twice log odds at fixed reference error. At zero reference error ($\tilde\rho=\rho$), the log posterior odds divided by $\log n$ tend to $\tfrac12$, and $\log n$ minus the log odds tends to $+\infty$.

## Remarks

The source's claims beyond the statement above. Benner et al. write in their abstract that "a reference panel of 1,000 individuals from the target population is adequate for a GWAS cohort of up to 10,000 individuals, whereas smaller panels, such as those from the 1000 Genomes Project, should be avoided." They also write that "the size of the reference panel needs to scale with the GWAS sample size". On the step from Equation A3 to Equation A4, they write: "For a large GWAS sample size *n* and reference-panel size *d*, we drop those terms in Equation A3 that remain bounded by a constant independent of *n* and *d* as *n* and *d* grow".

## Sources

- C. Benner, A. S. Havulinna, M.-R. Järvelin, et al., "Prospects of Fine-Mapping Trait-Associated Genomic Regions by Using Summary Statistics from Genome-wide Association Studies", *American Journal of Human Genetics* (2017), <https://doi.org/10.1016/j.ajhg.2017.08.012> (PMC5630179; Appendix A, Equations A1–A5).
