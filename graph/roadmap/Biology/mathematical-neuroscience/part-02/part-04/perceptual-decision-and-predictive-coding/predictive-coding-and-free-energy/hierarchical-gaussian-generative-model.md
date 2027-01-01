# Hierarchical Gaussian generative model for cortical predictive coding

A hierarchical Gaussian generative model links sensory observations to a cascade of latent neural causes through nonlinear top-down predictions and layerwise Gaussian noise.

**Definition.** Fix a hierarchy depth $L$, dimensions $d_0, d_1, \dots, d_L$, parameter sets $\Theta_1, \dots, \Theta_L$ with parameters $\theta_\ell \in \Theta_\ell$, top-down generative maps $g_\ell(\cdot; \theta_\ell) : \mathbb{R}^{d_\ell} \to \mathbb{R}^{d_{\ell-1}}$ ($\ell = 1, \dots, L$), covariance matrices $\Sigma_\ell \in \mathbb{R}^{d_\ell \times d_\ell}$ ($\ell = 0, \dots, L$) and a prior mean $\mu_p \in \mathbb{R}^{d_L}$. Denote the sensory input by $x_0 = y \in \mathbb{R}^{d_0}$ and the latent causes by $x = (x_1, \dots, x_L)$ with $x_\ell \in \mathbb{R}^{d_\ell}$ (the [hierarchy state](hierarchy-state.md)). The *joint density* of the hierarchical Gaussian generative model is

$$
p(y, x; \theta) = \mathcal{N}(x_L; \mu_p, \Sigma_L)\prod_{\ell=1}^L \mathcal{N}\big(x_{\ell-1}; g_\ell(x_\ell; \theta_\ell), \Sigma_{\ell-1}\big),
$$

where $\mathcal{N}(\cdot\,; m, \Sigma)$ is the multivariate Gaussian density with mean $m$ and covariance $\Sigma$, a probability density for positive definite $\Sigma$. The model takes $L \ge 1$, all $d_\ell \ge 1$, smooth maps $g_\ell(\cdot; \theta_\ell)$ and symmetric positive definite covariances $\Sigma_\ell$, with *precision matrices* $\Pi_\ell = \Sigma_\ell^{-1}$; the formula needs none of these.

## Remarks

The source's claims beyond the statement above.

- [Negative log joint density of the hierarchical Gaussian generative model](neg-log-joint-density-eq.md)

## Sources

- R. P. N. Rao and D. H. Ballard, "Predictive coding in the visual cortex: a functional interpretation of some extra-classical receptive-field effects," *Nature Neuroscience* 2(1) (1999), 79–87. <https://doi.org/10.1038/4580>
- K. Friston, "A theory of cortical responses," *Philosophical Transactions of the Royal Society B* 360(1456) (2005), 815–836, §3(e), Eqs. (3.8)–(3.10). <https://doi.org/10.1098/rstb.2005.1622>
- R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning," *Journal of Mathematical Psychology* 76 (2017), 198–211. <https://doi.org/10.1016/j.jmp.2015.11.003>
