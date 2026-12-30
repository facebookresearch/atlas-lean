# Model T3 likelihood ratio approximation

This page concerns the likelihood ratio test that three species are related by some rooted species tree under the multispecies coalescent, against no species tree. It asks which random variable, built from two independent normal variables, approximates the test statistic at a given sample size when the true tree has a short internal branch.

**Setting.** Under the multispecies coalescent on a rooted three-species tree $c|ab$ with internal branch length $t \ge 0$, the rooted gene-tree topologies have probabilities $(p_{C|AB}, p_{B|CA}, p_{A|BC}) = (1 - \tfrac23 e^{-t}, \tfrac13 e^{-t}, \tfrac13 e^{-t})$. The data are $n$ independent rooted gene trees, so a trinomial sample with parameter in the open 2-simplex $\Delta^2$ of probability vectors $(p_1, p_2, p_3)$. In **model T3** the null is the union of the three such sets $\Theta_0 = \{p_1 \ge p_2 = p_3 > 0\} \cup \{p_2 \ge p_1 = p_3 > 0\} \cup \{p_3 \ge p_1 = p_2 > 0\}$ in $\Delta^2$ (some species tree), which is singular at $(\tfrac13,\tfrac13,\tfrac13)$, and the alternative is $\Delta^2 \setminus \Theta_0$. The likelihood ratio statistic $\Lambda_n$ is twice the difference between the maximum log-likelihood over $\Delta^2$ and that over $\Theta_0$. "Approximately distributed" is meant as in the [Finite-sample likelihood ratio approximation](finite-sample-likelihood-ratio-approximation.md). Write the true point as $\theta_0 = (1 - \tfrac23\phi_0, \tfrac13\phi_0, \tfrac13\phi_0)$ with $\phi_0 = e^{-t} \in (0,1]$, and let $Z \sim \mathcal{N}(0,1)$, $\bar Z \sim \mathcal{N}(\mu_0, 1)$ be independent with

$$\mu_0 = \sqrt{2n}\,\frac{1 - \phi_0}{\sqrt{\phi_0(3 - 2\phi_0)}}, \qquad \alpha_0 = \arctan\frac{1}{\sqrt{3(3 - 2\phi_0)}} .$$

Here $\operatorname{sgn}$ is the sign function, equal to $1$ for positive, $0$ at zero and $-1$ for negative arguments.

**Proposition.** (Model T3) $\Lambda_n$ is approximately distributed as

$$\widetilde\Lambda_n = \min\Big(Z^2 + \tfrac12\big(1 - \operatorname{sgn}\bar Z\big)\bar Z^2,\ \sin^2\alpha_0\big(Z + \cot\alpha_0\,\operatorname{sgn}(Z)\,\bar Z\big)^2\Big).$$

## Expansion

For T3 the null consists, after whitening, of three rays meeting at angles determined by $\alpha_0$, and the statistic is the squared distance to the nearest ray.

## Sources

- Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near singularities and boundaries", Electronic Journal of Statistics 13 (2019), 2150–2193, <https://doi.org/10.1214/19-ejs1576>. Published version of arXiv:1806.08458, cited next; locators there refer to the arXiv version.
- Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near singularities and boundaries", arXiv (2018). Examples (Models T1 and T3), Section 4, Proposition 4.1. <https://doi.org/10.48550/arXiv.1806.08458>
