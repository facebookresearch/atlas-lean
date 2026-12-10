# Finite-sample likelihood ratio approximation

This page concerns likelihood ratio tests of a null submodel against an alternative when the true parameter lies near a boundary or singularity of the null. It asks which distribution, depending on both the sample size and the true parameter, approximates the test statistic there.

**Setting.** Consider $n$ i.i.d. observations $x^{(1)},\dots,x^{(n)}$ from a model with open parameter space $\Theta \subset \mathbb{R}^k$, nested submodels $\Theta_0 \subset \widetilde\Theta \subseteq \Theta$, null $H_0 : \theta \in \Theta_0$ and alternative $\theta \in \widetilde\Theta \setminus \Theta_0$. The likelihood ratio statistic is $\Lambda_n = 2\big(\sup_{\theta \in \widetilde\Theta}\ell_n(\theta) - \sup_{\theta \in \Theta_0}\ell_n(\theta)\big)$, where $\ell_n(\theta) = \sum_{i=1}^n \log p(x^{(i)} \mid \theta)$ is the log-likelihood of the sample. Let $\theta_0 \in \Theta_0$ be the true parameter, with non-singular Fisher information $\mathcal{I}(\theta_0)$ for a sample of size one. Write $\mathcal{I}(\theta_0) = (\mathcal{I}^{1/2})^{\mathsf T}\mathcal{I}^{1/2}$ for a matrix $\mathcal{I}^{1/2}$, and let $Y \sim \mathcal{N}(\sqrt{n}\,\mathcal{I}^{1/2}\theta_0, I)$ be a normal vector with identity covariance $I$. For a set $S \subseteq \mathbb{R}^k$, $\sqrt{n}\,\mathcal{I}^{1/2}S$ is its image under the linear map $x \mapsto \sqrt{n}\,\mathcal{I}^{1/2}x$, and $\|\cdot\|$ is the Euclidean norm.

**Theorem.** Under the regularity conditions of the classical local asymptotic theory of likelihood ratio tests, the likelihood ratio statistic $\Lambda_n$ is approximately distributed as

$$W = \inf_{\tau \in \sqrt{n}\,\mathcal{I}^{1/2}\Theta_0}\|Y - \tau\|^2 - \inf_{\tau \in \sqrt{n}\,\mathcal{I}^{1/2}\widetilde\Theta}\|Y - \tau\|^2,$$

in the sense that $\Lambda_n$ and $W$ converge in distribution to the same limit as $n \to \infty$. Unlike the chi-squared limit, $W$ uses the actual shape of $\Theta_0$ at scale $\sqrt n$, not only its tangent cone at $\theta_0$. It is intended for use when $\theta_0$ is near (but not at) a boundary or singularity, but the theorem gives no guarantee on its accuracy at any finite sample size.

## Expansion

Local asymptotic normality makes the rescaled log-likelihood quadratic, so $\Lambda_n$ is close to the difference of squared distances from a Gaussian vector to the rescaled null and full parameter sets, which is the classical limit when the sets are replaced by tangent cones. Keeping the sets at the finite scale $\sqrt n\,\mathcal{I}^{1/2}\Theta_0$ changes nothing asymptotically but captures the geometry seen at the actual sample size.

## Sources

- Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near singularities and boundaries", Electronic Journal of Statistics 13 (2019), 2150–2193, <https://doi.org/10.1214/19-ejs1576>. Published version of arXiv:1806.08458, cited next; locators there refer to the arXiv version.
- Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near singularities and boundaries", arXiv (2018). Theorem 3.1. <https://doi.org/10.48550/arXiv.1806.08458>
