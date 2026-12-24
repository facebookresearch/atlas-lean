# Density of the model T1 approximating variable

This page concerns the random variable that approximates the likelihood ratio statistic for the three-taxon test of one specific rooted species tree. It asks for the probability density of that variable and how it behaves for long and zero-length internal branches.

**Setting.** In model T1 the species tree is the rooted three-species tree $c|ab$ with internal branch length $t \ge 0$, the sample consists of $n$ independent rooted gene trees, and the true point is $\theta_0 = (1 - \tfrac23\phi_0, \tfrac13\phi_0, \tfrac13\phi_0)$ with $\phi_0 = e^{-t} \in (0,1]$. Let $Z \sim \mathcal{N}(0,1)$, $\bar Z \sim \mathcal{N}(\mu_0, 1)$ be independent with

$$\mu_0 = \sqrt{2n}\,\frac{1 - \phi_0}{\sqrt{\phi_0(3 - 2\phi_0)}} ,$$

and let $\widetilde\Lambda_n = Z^2 + \tfrac12\big(1 - \operatorname{sgn}\bar Z\big)\bar Z^2$, the random variable of the [Model T1 likelihood ratio approximation](model-t1-likelihood-ratio-approximation.md). Here $\operatorname{sgn}$ is the sign function, $\operatorname{erf}(x) = \frac{2}{\sqrt\pi}\int_0^x e^{-s^2}\,ds$ is the error function, $\chi^2_k$ is the chi-squared distribution with $k$ degrees of freedom, and $\tfrac12\chi^2_1 + \tfrac12\chi^2_2$ is the distribution that is $\chi^2_1$ or $\chi^2_2$ with probability $\tfrac12$ each.

**Proposition.** The density of $\widetilde\Lambda_n$ for $\lambda > 0$ is

$$f(\lambda) = \frac14 e^{-\lambda/2}\Big[\sqrt{\frac{2}{\pi\lambda}}\Big(1 + \operatorname{erf}\frac{\mu_0}{\sqrt2}\Big) - e^{-\mu_0^2/2}M_0(\mu_0\sqrt\lambda)\Big]$$

where $M_0(x) = -\frac{2}{\pi}\int_0^{\pi/2} e^{-x\cos\theta}\,d\theta$ (a modified Struve function). As $\mu_0 \to \infty$ (long internal branch) the T1 approximation tends to $\chi^2_1$, and at $\phi_0 = 1$ ($\mu_0 = 0$) to the mixture $\tfrac12\chi^2_1 + \tfrac12\chi^2_2$, interpolating between the regular and boundary limits.

## Sources

- Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near singularities and boundaries", Electronic Journal of Statistics 13 (2019), 2150–2193, <https://doi.org/10.1214/19-ejs1576>. Published version of arXiv:1806.08458, cited next; locators there refer to the arXiv version.
- Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near singularities and boundaries", arXiv (2018). Examples (Models T1 and T3), Section 5, Proposition 5.2. <https://doi.org/10.48550/arXiv.1806.08458>
