# Reference-panel LD error in summary-statistic fine-mapping

Consider two variants, one causal ($C$) and one non-causal ($N$), with population correlation $\rho$, $|\rho| < 1$, standardized genotypes, causal effect $\lambda_C$ and a GWAS of size $n > 0$, so that the $z$-scores satisfy $\hat{\mathbf z} \approx \sqrt n\, R \boldsymbol\lambda$, where $R$ is the $2 \times 2$ correlation matrix built from $\rho$. Fine-mapping uses the FINEMAP-type Bayes factors with prior effect variance $s_\lambda^2 > 0$, equal prior probabilities $1/3$ on the configurations "only $C$ causal" ($\gamma_{10}$), "only $N$ causal" ($\gamma_{01}$) and "both causal" ($\gamma_{11}$), and an LD correlation $\tilde\rho = \rho + \varepsilon/\sqrt d$ estimated from a reference panel of $d > 0$ individuals, where $\varepsilon \sim N(0, 1 - \rho^2)$.

**Exact posterior odds.** Whenever $|\tilde\rho| < 1$,

$$\frac{\Pr(\gamma_{10} \mid D)}{\Pr(\gamma_{11} \mid D)} = \frac{N(\hat z_C \mid 0, 1 + n s_\lambda^2)\,/\,N(\hat z_C \mid 0, 1)}{N(\hat{\mathbf z} \mid \mathbf 0, \tilde R + n s_\lambda^2 \tilde R \tilde R)\,/\,N(\hat{\mathbf z} \mid \mathbf 0, \tilde R)},$$

with $\tilde R$ the $2 \times 2$ correlation matrix built from $\tilde\rho$.

**Asymptotics.** Let $n, d \to \infty$ with $n = O(d^{3/2})$. Then, for fixed $\varepsilon$, $|\tilde\rho| < 1$ for all large $d$, and at $\hat{\mathbf z} = \sqrt n\, R\,(\lambda_C, 0)^{\mathsf T}$, dropping terms that stay bounded,

$$2\log \frac{\Pr(\gamma_{10} \mid D)}{\Pr(\gamma_{11} \mid D)} \approx \log n - \frac{n}{d}\, \frac{\lambda_C^2\, \varepsilon^2}{1 - \rho^2},$$

and the expectation of the right-hand side over $\varepsilon \sim N(0, 1 - \rho^2)$, which is integrable, is exactly

$$\log n - \frac{n}{d}\lambda_C^2 .$$

The factor $2$ follows the source's Equations A1–A3 and corrects its omission in the printed A4–A5.

Hence, within this regime: if $\lambda_C \ne 0$ and $(n/d)/\log n \to \infty$, the expectation above tends to $-\infty$, so the approximation on average favours the false configuration with two causal variants; if $d/n \to c$ for some $c > 0$, the expectation divided by $\log n$ tends to $1$ (so the expectation tends to $+\infty$), and so does twice the exact log posterior odds divided by $\log n$, for every fixed $\varepsilon$. At zero reference error ($\tilde\rho=\rho$), the log posterior odds divided by $\log n$ tend to $\tfrac12$, and $\log n$ minus the log odds tends to $+\infty$.

## Remarks

The source's claims beyond the statement above. Benner et al. write in their abstract that, for GWAS cohorts with at most 10,000 individuals, a 1,000-person reference panel from the population being studied is enough, while smaller panels, for example those of the 1000 Genomes Project, are to be avoided. They also write that the reference panel must grow in step with the size of the GWAS sample.

Benner et al. describe the step from Equation A3 to Equation A4 as dropping, for large *n* (the GWAS sample size) and large *d* (the reference-panel size), the terms of Equation A3 that stay bounded, as *n* and *d* grow, by a constant that does not depend on *n* or *d*.

## Sources

- C. Benner, A. S. Havulinna, M.-R. Järvelin, et al., "Prospects of Fine-Mapping Trait-Associated Genomic Regions by Using Summary Statistics from Genome-wide Association Studies", *American Journal of Human Genetics* (2017), <https://doi.org/10.1016/j.ajhg.2017.08.012> (PMC5630179; Appendix A, Equations A1–A5).
