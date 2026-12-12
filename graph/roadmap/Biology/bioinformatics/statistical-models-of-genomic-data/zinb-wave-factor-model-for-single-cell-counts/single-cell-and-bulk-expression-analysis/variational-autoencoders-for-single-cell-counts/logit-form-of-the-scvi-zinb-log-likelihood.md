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
- [Expectation of the zero-inflated negative binomial law](../../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/integral-zinb-measure.md)

## Remarks

The source's claims beyond the statement above. Supplementary Note 4 writes: "Instead of explicitly writing a sigmoid non-linearity, the probability of zero in the mixture is given by $f_\pi(z) = \frac{1}{1 + e^{-F_\pi^z}}$, where $F_\pi^z$ is the output of the neural network without non-linearity. We then write the log-likelihood as a function of $F_\pi^z$." (Supplementary Note 4, "Numerical considerations"). It then displays $\log p(y \mid z)$ in terms of $F_\pi^z$, $f_\theta^z$ and $f_\mu^z$, which it does not define separately; this page reads $f_\theta^z$ as the inverse dispersion $\theta$ and $f_\mu^z$ as the negative binomial mean $\mu$, the two parameters of the parametrization that the note retains; the last term of the same display is written with the plain symbol, $\log \frac{\Gamma(y + \theta)}{\Gamma(\theta)\Gamma(y + 1)}$ ("Because the first parametrization has better behavior when scaling the Poisson mean (as we do in library size normalization), this is the one we retain.", Supplementary Note 4, "Negative binomial PMF parametrization"). The note also says "The use of an $r$ can either be parametrized by a neural net or constant for each gene". The Online Methods write "the distribution $p(x_{ng} \mid z_n, s_n, \ell_n)$ is zero-inflated negative binomial (ZINB) [16] with mean $\ell_n \rho_{ng}$, gene-specific dispersion $\theta_g$ and zero-inflation probability $f_h^g(z_n, s_n)$" (Online Methods, "Fast inference via stochastic optimization", first paragraph); Supplementary Note 2 refers to "our definition of the negative binomial mean, which is the predicted frequency of expression $\rho_{gn}$ scaled by the respective library size $\ell_n$" (Supplementary Note 2).

## Sources

- R. Lopez, J. Regier, M. B. Cole, M. I. Jordan and N. Yosef, "Deep generative modeling for single-cell transcriptomics", Nature Methods 15 (2018), 1053–1058, <https://doi.org/10.1038/s41592-018-0229-2>, Supplementary Information (<https://static-content.springer.com/esm/art%3A10.1038%2Fs41592-018-0229-2/MediaObjects/41592_2018_229_MOESM1_ESM.pdf>), Supplementary Note 2 and Supplementary Note 4, "Negative binomial parametrization" ("Negative binomial PMF parametrization", the mass function, and "Numerical considerations", the displayed $\log p(y \mid z)$); Online Methods, "Fast inference via stochastic optimization", first paragraph (PMCID: PMC6289068, author manuscript).
