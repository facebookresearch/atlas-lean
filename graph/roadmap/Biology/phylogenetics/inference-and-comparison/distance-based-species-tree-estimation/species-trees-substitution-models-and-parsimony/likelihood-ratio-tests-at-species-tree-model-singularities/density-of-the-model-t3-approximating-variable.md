# Density of the model T3 approximating variable

This page concerns the random variable that approximates the likelihood ratio statistic for the three-taxon test of some rooted species tree against no species tree. It asks for the probability density of that variable.

**Setting.** In model T3 the sample consists of $n$ independent rooted gene trees, and the true point is $\theta_0 = (1 - \tfrac23\phi_0, \tfrac13\phi_0, \tfrac13\phi_0)$ with $\phi_0 = e^{-t} \in (0,1]$, where $t \ge 0$ is the internal branch length of the true rooted three-species tree. Let $Z \sim \mathcal{N}(0,1)$, $\bar Z \sim \mathcal{N}(\mu_0, 1)$ be independent with

$$\mu_0 = \sqrt{2n}\,\frac{1 - \phi_0}{\sqrt{\phi_0(3 - 2\phi_0)}}, \qquad \alpha_0 = \arctan\frac{1}{\sqrt{3(3 - 2\phi_0)}}, \qquad \beta_0 = \frac12\big(\frac\pi2 - \alpha_0\big),$$

and let

$$\widetilde\Lambda_n = \min\Big(Z^2 + \tfrac12\big(1 - \operatorname{sgn}\bar Z\big)\bar Z^2,\ \sin^2\alpha_0\big(Z + \cot\alpha_0\,\operatorname{sgn}(Z)\,\bar Z\big)^2\Big),$$

the random variable of the [Model T3 likelihood ratio approximation](model-t3-likelihood-ratio-approximation.md). Here $\operatorname{sgn}$ is the sign function and $\operatorname{erf}(x) = \frac{2}{\sqrt\pi}\int_0^x e^{-s^2}\,ds$ is the error function.

**Proposition.** The density of $\widetilde\Lambda_n$ for $\lambda > 0$ is

$$f(\lambda) = \frac{1}{2\sqrt{2\pi\lambda}}\Big[e^{-\lambda/2}\Big(1 - \operatorname{erf}\frac{\sqrt\lambda\tan\beta_0 - \mu_0}{\sqrt2}\Big) + e^{-\frac12(\sqrt\lambda - \mu_0\cos\alpha_0)^2}\Big(1 - \operatorname{erf}\frac{\sqrt\lambda\tan\beta_0 + \mu_0\sin\alpha_0}{\sqrt2}\Big) + e^{-\frac12(\sqrt\lambda + \mu_0\cos\alpha_0)^2}\Big(1 - \operatorname{erf}\frac{\sqrt\lambda\tan\alpha_0 + \mu_0\sin\alpha_0}{\sqrt2}\Big)\Big].$$

## Sources

- Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near singularities and boundaries", Electronic Journal of Statistics 13 (2019), 2150–2193, <https://doi.org/10.1214/19-ejs1576>. Published version of arXiv:1806.08458, cited next; locators there refer to the arXiv version.
- Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near singularities and boundaries", arXiv (2018). Examples (Models T1 and T3), Section 4, Proposition 4.2. <https://doi.org/10.48550/arXiv.1806.08458>
