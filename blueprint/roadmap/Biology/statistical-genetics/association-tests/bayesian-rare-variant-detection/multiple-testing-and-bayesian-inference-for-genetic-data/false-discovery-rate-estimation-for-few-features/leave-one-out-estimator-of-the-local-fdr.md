# Leave-one-out estimator of the local FDR

This page defines the leave-one-out (L1O) corrected estimator of the local false discovery rate in a parametric two-groups model. The estimator is a variant of the MDL-corrected estimator that refits only the alternative parameter without the feature at hand.

**Two-groups model.** Feature $i$ ($i = 1,\dots,N$; a gene, protein or metabolite) is summarized by a scalar statistic $t_i$. Its density is a mixture of a known null density $g_{\theta_0}$ and an unknown alternative $g_{\theta_{\rm alt}}$ from the same parametric family $\{g_\theta : \theta\in\Theta\}$, with null proportion $\pi_0$. Here $g_\theta$ is the probability density function of the statistic when the feature's parameter of interest equals $\theta$, and $\Theta$ is the parameter space. The value $\theta_0\in\Theta$ is the known no-effect value. The value $\theta_{\rm alt}\in\Theta$, with $\theta_{\rm alt}\ne\theta_0$, is unknown. The proportion $\pi_0\in[0,1]$ is the prior probability that a feature is null. The **local false discovery rate** of feature $i$ is the posterior null probability

$$\psi_i = \frac{\pi_0 g_{\theta_0}(t_i)}{\pi_0 g_{\theta_0}(t_i) + (1-\pi_0) g_{\theta_{\rm alt}}(t_i)} .$$

The L0O value $\hat\pi_0$ is the $\pi_0$-component of the maximizer of $\prod_{j=1}^N\big(\pi_0 g_{\theta_0}(t_j) + (1-\pi_0)g_\theta(t_j)\big)$ over $(\theta,\pi_0)\in\Theta\times[0,1]$. The MDL-corrected estimator re-estimates both $\theta$ and $\pi_0$ for each $i$ from that likelihood with the factor $j = i$ removed, and plugs them into $\psi_i$ at $t_i$.

**Definition.** The leave-one-out (L1O) estimator is as MDL, but $\pi_0$ is held at the L0O value and only $\theta$ is re-estimated without feature $i$. That is, $\hat\theta_i$ maximizes $\prod_{j\ne i}\big(\hat\pi_0 g_{\theta_0}(t_j) + (1-\hat\pi_0)g_\theta(t_j)\big)$ over $\theta\in\Theta$, and $\hat\psi_i = \hat\pi_0 g_{\theta_0}(t_i)\big/\big(\hat\pi_0 g_{\theta_0}(t_i) + (1-\hat\pi_0) g_{\hat\theta_i}(t_i)\big)$.

The correction removes the dependence of the fitted prior on the statistic $t_i$ at which the densities are evaluated. With L0O, a feature with an extreme $t_i$ pulls $\hat\theta$ toward itself and makes its own LFDR too small.

## Depends on

- [Local false discovery rate](../../../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/local-fdr.md)
- [Leave-zero-out estimator of the local FDR](leave-zero-out-estimator-of-the-local-fdr.md)
- [MDL-corrected estimator of the local FDR](mdl-corrected-estimator-of-the-local-fdr.md)

## Proof depends on

None.

## Sources

- M. Padilla and D. R. Bickel, "Estimators of the local false discovery rate designed for small numbers of tests", *Statistical Applications in Genetics and Molecular Biology* 11(5) (2012), article 4, <https://doi.org/10.1515/1544-6115.1807>; preprint "Empirical Bayes methods corrected for small numbers of tests", arXiv:1009.5981 (2010), Section 3 (corrected MLEs: the L1O method), <https://doi.org/10.48550/arXiv.1009.5981>.
