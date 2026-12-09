# MDL-corrected estimator of the local FDR

This page defines the minimum-description-length (MDL) corrected estimator of the local false discovery rate in a parametric two-groups model. In this estimator, the prior used for a feature is fitted without that feature's own statistic.

**Two-groups model.** Feature $i$ ($i = 1,\dots,N$; a gene, protein or metabolite) is summarized by a scalar statistic $t_i$. Its density is a mixture of a known null density $g_{\theta_0}$ and an unknown alternative $g_{\theta_{\rm alt}}$ from the same parametric family $\{g_\theta : \theta\in\Theta\}$, with null proportion $\pi_0$. Here $g_\theta$ is the probability density function of the statistic when the feature's parameter of interest equals $\theta$, and $\Theta$ is the parameter space. The value $\theta_0\in\Theta$ is the known no-effect value. The value $\theta_{\rm alt}\in\Theta$, with $\theta_{\rm alt}\ne\theta_0$, is unknown. The proportion $\pi_0\in[0,1]$ is the prior probability that a feature is null. The **local false discovery rate** of feature $i$ is the posterior null probability

$$\psi_i = \frac{\pi_0 g_{\theta_0}(t_i)}{\pi_0 g_{\theta_0}(t_i) + (1-\pi_0) g_{\theta_{\rm alt}}(t_i)} .$$

The likelihood of all $N$ features is $\prod_{j=1}^N\big(\pi_0 g_{\theta_0}(t_j) + (1-\pi_0)g_\theta(t_j)\big)$, a function of $(\theta,\pi_0)\in\Theta\times[0,1]$.

**Definition.** In the MDL-corrected estimator, for each $i$, $(\hat\theta_i, \hat\pi_{0i})$ maximize the same likelihood with the factor $j = i$ removed, and are then plugged into $\psi_i$ evaluated at $t_i$. That is, $(\hat\theta_i, \hat\pi_{0i})$ maximize $\prod_{j\ne i}\big(\pi_0 g_{\theta_0}(t_j) + (1-\pi_0)g_\theta(t_j)\big)$ over $\Theta\times[0,1]$, and $\hat\psi_i = \hat\pi_{0i} g_{\theta_0}(t_i)\big/\big(\hat\pi_{0i} g_{\theta_0}(t_i) + (1-\hat\pi_{0i}) g_{\hat\theta_i}(t_i)\big)$.

The correction removes the dependence of the fitted prior on the statistic $t_i$ at which the densities are evaluated. With L0O, a feature with an extreme $t_i$ pulls $\hat\theta$ toward itself and makes its own LFDR too small. This negative bias is severe for the tens of features typical of proteomics or metabolomics.

## Depends on

- [Local false discovery rate](../../../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/local-fdr.md)
- [Leave-zero-out estimator of the local FDR](leave-zero-out-estimator-of-the-local-fdr.md)

## Proof depends on

None.

## Expansion

The excluded-feature idea is inspired by minimum description length: a feature is coded with a distribution chosen without hindsight of its own data.

## Sources

- M. Padilla and D. R. Bickel, "Estimators of the local false discovery rate designed for small numbers of tests", *Statistical Applications in Genetics and Molecular Biology* 11(5) (2012), article 4, <https://doi.org/10.1515/1544-6115.1807>; preprint "Empirical Bayes methods corrected for small numbers of tests", arXiv:1009.5981 (2010), Section 3 (corrected MLEs: the MDL method), <https://doi.org/10.48550/arXiv.1009.5981>.
