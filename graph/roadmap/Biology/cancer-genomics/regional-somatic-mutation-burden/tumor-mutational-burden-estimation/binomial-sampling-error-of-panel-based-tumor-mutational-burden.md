# Binomial sampling error of panel-based tumor mutational burden

Let $\tau$, with $0 < \tau \le 10^{6}$, be a tumor's true tumor mutational burden (TMB) in mutations per megabase, and let a panel examine $n = 10^{6} m$ bases, where $n$ is a natural number and $m > 0$ is the panel size in megabases. Let $(\Omega, P)$ be a probability space and let the mutation count $M : \Omega \to \mathbb{N}$ be a measurable random variable with the binomial law $\operatorname{Bin}(n, \tau / 10^{6})$:

$$P(M = k) = \binom{n}{k} \left(\frac{\tau}{10^{6}}\right)^{k} \left(1 - \frac{\tau}{10^{6}}\right)^{n - k} \quad \text{for every } k \in \mathbb{N},$$

the [binomial probability mass function](../../detection-power-for-somatic-mutations/binom-pmf.md). Here $n - k$ is truncated subtraction, equal to $0$ when $k > n$, and $\binom{n}{k} = 0$ for $k > n$, so the right-hand side is $0$ for every $k > n$ (also when $\tau = 10^{6}$, where $1 - \tau / 10^{6} = 0$). This is the law of the number of mutated bases when each of the $n$ bases is mutated independently with probability $\tau / 10^{6}$, one binomial trial per base examined. Let $\hat{\tau} = M / m$ be the panel estimate of TMB. Then the expected count is $\mathbb{E}[M] = \tau m$, the estimate is unbiased, $\mathbb{E}[\hat{\tau}] = \tau$, its variance is

$$\operatorname{Var}(\hat{\tau}) = \frac{\tau\,(1 - \tau / 10^{6})}{m},$$

and its coefficient of variation is

$$\frac{\sqrt{\operatorname{Var}(\hat{\tau})}}{\tau} = \frac{\sqrt{1 - \tau / 10^{6}}}{\sqrt{\tau m}} .$$

Moreover $\operatorname{Var}(\hat{\tau}) \le \tau / m$ and $\sqrt{\operatorname{Var}(\hat{\tau})} / \tau \le 1 / \sqrt{\tau m}$.

## Remarks

The source's claims beyond the statement above. Chalmers et al. define TMB as the number of somatic, coding base substitutions and indels per megabase of genome examined, with synonymous changes included because they lower the sampling noise, and compute it by dividing the number of counted mutations by the size of the coding region of the targeted territory (Methods, "Tumor mutational burden"). They simulated the observed number of mutations per megabase 1000 times with the binomial distribution, at whole-exome TMB of 100, 20 and 10 mutations per megabase and for 0 to 10 Mb of exome sequenced, without stating the binomial's parameters (Methods, "WES analysis of TCGA data"). In these simulations the percentage deviation from the whole-exome TMB was smaller at high TMB and, at intermediate TMB, began to grow, most of all below 0.5 Mb sequenced (Results, first subsection (accuracy of TMB from targeted comprehensive genomic profiling), Fig. 1c).

Another page states the small-probability approximations $\operatorname{Var}(\hat{\tau}) \approx \tau / m$ and $\sqrt{\operatorname{Var}(\hat{\tau})} / \tau \approx 1 / \sqrt{\tau m}$ as relative-error bounds: [binomial sampling error with relative-error bounds](../binomial-sampling-error-2.md).

## Sources

- Z. R. Chalmers et al., "Analysis of 100,000 human cancer genomes reveals the landscape of tumor mutational burden", Genome Medicine 9 (2017) 34, Methods, "Tumor mutational burden" and "WES analysis of TCGA data"; Results, first subsection (accuracy of TMB from targeted comprehensive genomic profiling), Fig. 1c. <https://doi.org/10.1186/s13073-017-0424-2> (PMC5395719)
