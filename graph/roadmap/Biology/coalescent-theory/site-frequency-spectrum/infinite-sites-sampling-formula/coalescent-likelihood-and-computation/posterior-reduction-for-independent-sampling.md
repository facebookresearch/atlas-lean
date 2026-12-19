# Posterior reduction when sampling is independent of population size

**Lemma (Karcher et al., Methods, “Phylodynamics with preferential sampling,” paragraph following the displayed posterior).** Let $g$ be an observed genealogy, $s$ its observed sampling times, $\gamma$ the gridded log effective population sizes, $\tau$ their prior precision, and $\beta$ the sampling parameters. Write $p(g\mid s,\gamma)$ for the conditional coalescent likelihood and $p(s\mid\gamma,\beta)$ for the sampling density. Let $\pi(\gamma\mid\tau)$ be the conditional log-population prior kernel, $\pi(\tau)$ the precision hyperprior, and $\pi(\beta)$ the prior density of $\beta$, taken independently of $(\gamma,\tau)$. Suppose the joint posterior for fixed $(g,s)$ has kernel

$$\pi(\gamma,\tau,\beta\mid g,s)\propto p(g\mid s,\gamma)\,p(s\mid\gamma,\beta)\,\pi(\gamma\mid\tau)\,\pi(\tau)\,\pi(\beta).$$

Assume $p(s\mid\gamma,\beta)=p(s\mid\beta)$ is independent of $(\gamma,\tau)$ and that the integral over the sampling parameters satisfies

$$0<\int p(s\mid\beta)\,\pi(\beta)\,d\beta<\infty.$$

Then the marginal posterior has the same kernel as the analysis that treats $s$ as fixed:

$$\pi(\gamma,\tau\mid g,s)\propto p(g\mid s,\gamma)\,\pi(\gamma\mid\tau)\,\pi(\tau),$$

with proportionality in $(\gamma,\tau)$ for fixed $(g,s)$. Integrating out $\beta$ multiplies this kernel by the positive finite integral above. That integral is constant in $(\gamma,\tau)$ and cancels upon normalization.

## Proof depends on

- [Posterior factorization under preferential sampling](preferential-sampling-posterior-factorization.md)

## Sources

- M. D. Karcher, J. A. Palacios, T. Bedford, M. A. Suchard and V. N. Minin, Quantifying and mitigating the effect of preferential sampling on phylodynamic inference, PLoS Comput. Biol. 12 (2016), e1004789, Methods, “Phylodynamics with preferential sampling,” displayed posterior and the immediately following paragraph on a sampling density functionally independent of the log population sizes. <https://doi.org/10.1371/journal.pcbi.1004789>
