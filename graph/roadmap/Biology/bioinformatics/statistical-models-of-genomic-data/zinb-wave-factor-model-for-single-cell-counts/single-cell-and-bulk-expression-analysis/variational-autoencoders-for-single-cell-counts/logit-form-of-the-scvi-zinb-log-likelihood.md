# Logit form of the log-likelihood of an scVI count

Let $F \in \mathbb{R}$, $\theta > 0$ and $\mu > 0$, let $\pi = 1/(1 + e^{-F})$ and let $\mathcal{S}(t) = \log(1 + e^t)$ be the softplus function. Let $p$ be the mass function on $\{0, 1, 2, \dots\}$ of the zero-inflated negative binomial law with zero-inflation probability $\pi$, inverse dispersion $\theta$ and negative binomial mean $\mu$:

$$p(0) = \pi + (1 - \pi)\Big(\frac{\theta}{\theta + \mu}\Big)^{\theta}, \qquad p(y) = (1 - \pi)\, \frac{\Gamma(y + \theta)}{\Gamma(y + 1)\, \Gamma(\theta)} \Big(\frac{\theta}{\theta + \mu}\Big)^{\theta} \Big(\frac{\mu}{\theta + \mu}\Big)^{y}, \qquad y \ge 1,$$

where $\mu$ is the mean of the negative binomial component, as in the [negative binomial mass function with size and mean](../../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/negative-binomial/neg-binomial-real.md) and the [zero-inflated negative binomial law](../../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/zinb-measure.md); the mean of the zero-inflated law itself is $(1 - \pi)\mu$ ([expectation of the zero-inflated negative binomial law](../../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/integral-zinb-measure.md)). Here $y$ is the datum, $(F, \theta, \mu)$ are the parameters and no variable is latent. Then

$$\log p(0) = \mathcal{S}\Big({-F} + \theta \log \frac{\theta}{\theta + \mu}\Big) - \mathcal{S}(-F),$$

and for every $y \ge 1$

$$\log p(y) = -F - \mathcal{S}(-F) + \theta \log \frac{\theta}{\theta + \mu} + y \log \frac{\mu}{\theta + \mu} + \log \frac{\Gamma(y + \theta)}{\Gamma(\theta)\, \Gamma(y + 1)}.$$

## Depends on

- [Negative binomial mass function with size and mean](../../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/negative-binomial/neg-binomial-real.md)
- [Zero-inflated negative binomial law](../../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/zinb-measure.md)

## Remarks

The source's claims beyond the statement above. In Supplementary Note 4 ("Numerical considerations") the neural network supplies the logit itself: its output $F_\pi^z$, taken before the non-linearity, is the $F$ of this page, $f_\pi(z) = \frac{1}{1 + e^{-F_\pi^z}}$ is its $\pi$, and the log-likelihood is written as a function of $F_\pi^z$. The number $\pi$ is the weight of the component concentrated at zero, not the probability of observing a zero. The negative binomial component has positive mass at zero too, so $p(0) > \pi$: for $F = 0$ and $\theta = \mu = 1$ the weight is $1/2$ and $p(0) = 3/4$. The displayed $\log p(y \mid z)$ also contains $f_\theta^z$ and $f_\mu^z$, which the note does not define separately. This page reads $f_\theta^z$ as the inverse dispersion $\theta$ and $f_\mu^z$ as the negative binomial mean $\mu$, the two parameters of the first parametrization, which the note keeps because it behaves better when the Poisson mean is scaled, as in library size normalization (Supplementary Note 4, "Negative binomial PMF parametrization"). The last term of the display has $\theta$ itself: $\log \frac{\Gamma(y + \theta)}{\Gamma(\theta)\Gamma(y + 1)}$. The note lets its $r$ be either the output of a neural network or a constant for each gene.

In the [conditional law of the counts](../../cond-distrib-counts-ae-eq.md) of a cell the formulas above hold for each gene with $\mu = \ell_n \rho_{ng}$, $\theta = \theta_g$ and $F$ the logit of the inflation probability of the gene, if this probability lies strictly between $0$ and $1$. This $\mu$ is the mean before inflation (Supplementary Note 2). The mean of the observed count is $(1 - \pi)\mu$, although the Online Methods call $\ell_n \rho_{ng}$ the mean of the zero-inflated law ("Fast inference via stochastic optimization", first paragraph).

## Sources

- R. Lopez, J. Regier, M. B. Cole, M. I. Jordan and N. Yosef, "Deep generative modeling for single-cell transcriptomics", Nature Methods 15 (2018), 1053–1058, <https://doi.org/10.1038/s41592-018-0229-2>, Supplementary Information (<https://static-content.springer.com/esm/art%3A10.1038%2Fs41592-018-0229-2/MediaObjects/41592_2018_229_MOESM1_ESM.pdf>), Supplementary Note 2 and Supplementary Note 4, "Negative binomial parametrization" ("Negative binomial PMF parametrization", the mass function, and "Numerical considerations", the displayed $\log p(y \mid z)$); Online Methods, "Fast inference via stochastic optimization", first paragraph (PMCID: PMC6289068, author manuscript).
