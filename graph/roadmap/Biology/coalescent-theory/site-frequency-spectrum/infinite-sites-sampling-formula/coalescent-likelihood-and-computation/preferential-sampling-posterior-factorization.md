# Posterior factorization under preferential sampling

**Lemma (Karcher et al., Methods, “Phylodynamics with preferential sampling,” displayed posterior).** Let $g$ be an observed heterochronous genealogy and $s$ its observed sampling times. Let $\gamma$ be the vector of log effective population sizes on the time grid, $\tau$ the precision of its intrinsic random-walk prior, and $\beta=(\beta_0,\beta_1)$ the parameters of the Poisson sampling intensity. Write $p(g\mid s,\gamma)$ for the coalescent likelihood conditional on the sampling times and $p(s\mid\gamma,\beta)$ for the Poisson sampling likelihood. Suppose

$$p(g\mid s,\gamma,\tau,\beta)=p(g\mid s,\gamma),\qquad p(s\mid\gamma,\tau,\beta)=p(s\mid\gamma,\beta).$$

Take $\beta$ to be a priori independent of $(\gamma,\tau)$, so the joint prior kernel is

$$\pi(\gamma,\tau,\beta)=\pi(\gamma\mid\tau)\,\pi(\tau)\,\pi(\beta),$$

where $\pi(\gamma\mid\tau)$ is the conditional log-population prior kernel, $\pi(\tau)$ is the precision hyperprior, and $\pi(\beta)$ is the sampling-parameter prior. When the posterior can be normalized, it satisfies

$$\pi(\gamma,\tau,\beta\mid g,s)\propto p(g\mid s,\gamma)\,p(s\mid\gamma,\beta)\,\pi(\gamma\mid\tau)\,\pi(\tau)\,\pi(\beta),$$

with proportionality in $(\gamma,\tau,\beta)$ for fixed $(g,s)$. The chain rule gives the joint likelihood by multiplying the genealogy likelihood conditional on $s$ by the sampling likelihood. Bayes' rule then multiplies that product by the joint prior kernel.

## Depends on

- [Heterochronous Λ-coalescent likelihood with variable effective population size](../../../multiple-merger-coalescents/multiple-merger-coalescent-inference-of-effective-population-size/heterochronous-lambda-coalescent-likelihood-with-variable-effective-population-size.md)

## Sources

- M. D. Karcher, J. A. Palacios, T. Bedford, M. A. Suchard and V. N. Minin, Quantifying and mitigating the effect of preferential sampling on phylodynamic inference, PLoS Comput. Biol. 12 (2016), e1004789, Methods, “State-of-the-art phylodynamics,” Eq. (1) and intrinsic random-walk prior, and “Phylodynamics with preferential sampling,” displayed posterior and preceding prior specification. <https://doi.org/10.1371/journal.pcbi.1004789>
