# Approximate codelength parameter is an MLE

This page asks what kind of estimate the approximate minimum-codelength parameter $\theta^{\ddagger}$ is. In this setting, each feature's statistic is coded under either the known null density or a common alternative density from a parametric family.

**Setting.** For $j = 1,\dots,N$, a function $T$ reduces the data vector $X_j$ of feature $j$ (a gene, protein or metabolite) to a scalar statistic $T(X_j)$. The observed values are $x_j$ and $t_j = T(x_j)$. The family $\{g_\theta : \theta\in\Theta\}$ is a parametric family of probability density functions of the statistic, indexed by the parameter of interest $\theta$ in the parameter space $\Theta$. The value $\theta_0\in\Theta$ is the known null value, and $\theta_{\rm alt}\in\Theta$, with $\theta_{\rm alt}\ne\theta_0$, is the unknown alternative value. The parameter $\theta_j$ of feature $j$ is its null/alternative label: $\theta_j = \theta_0$ for a null feature and $\theta_j = \theta_{\rm alt}$ for an affected one. Let $\theta^{\ddagger}$ minimize $\sum_{j=1}^N \min\big(-\log g_\theta(t_j), -\log g_{\theta_0}(t_j)\big)$ over $\theta\in\Theta$. The two terms are the codelengths of $t_j$ under $g_\theta$ and under $g_{\theta_0}$. The maximum-likelihood estimate jointly over $\theta$ and the labels is the $\theta\in\Theta$ that maximizes $\sup_{\boldsymbol\theta\in\{\theta_0,\theta\}^N}\prod_{j=1}^N g_{\theta_j}(t_j)$, where $\boldsymbol\theta = (\theta_1,\dots,\theta_N)$.

**Theorem.** If each $T(X_j)$ independently has density $g_{\theta_j}$ with $\theta_j \in \{\theta_0, \theta_{\rm alt}\}$, then $\theta^{\ddagger}$, when unique, is the maximum-likelihood estimate of $\theta_{\rm alt}$ jointly over $\theta$ and the null/alternative labels.

## Depends on

None.

## Proof depends on

None.

## Expansion

Replacing the min of codelengths by a max of log-likelihoods shows that $\theta^{\ddagger}$ maximizes the classification likelihood $\sup_{\boldsymbol\theta\in\{\theta_0,\theta\}^N}\prod_j g_{\theta_j}(t_j)$.

## Sources

- M. Padilla and D. R. Bickel, "Estimators of the local false discovery rate designed for small numbers of tests", *Statistical Applications in Genetics and Molecular Biology* 11(5) (2012), article 4, <https://doi.org/10.1515/1544-6115.1807>; preprint "Empirical Bayes methods corrected for small numbers of tests", arXiv:1009.5981 (2010), Appendix A, Theorem 1, <https://doi.org/10.48550/arXiv.1009.5981>.
