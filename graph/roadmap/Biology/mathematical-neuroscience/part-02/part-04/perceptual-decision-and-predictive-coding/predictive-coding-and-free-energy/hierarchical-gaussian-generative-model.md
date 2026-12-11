# Hierarchical Gaussian generative model for cortical predictive coding

A hierarchical Gaussian generative model links sensory observations to a cascade of latent neural causes through nonlinear top-down predictions and layerwise symmetric positive definite precision matrices.

**Definition.** Fix hierarchy depth $L \ge 1$, dimensions $d_0, d_1, \dots, d_L \ge 1$, smooth top-down generative maps $g_\ell(\cdot; \theta_\ell)$ from $\mathbb{R}^{d_\ell}$ to $\mathbb{R}^{d_{\ell-1}}$ ($\ell = 1, \dots, L$), symmetric positive definite noise covariances $\Sigma_0, \dots, \Sigma_L$ (with *precision matrices* $\Pi_\ell = \Sigma_\ell^{-1} \succ 0$), and prior mean $\mu_p \in \mathbb{R}^{d_L}$. Denoting sensory input by $x_0 = y \in \mathbb{R}^{d_0}$ and latent causes by $x = (x_1, \dots, x_L)$, the *hierarchical Gaussian generative model* defines the joint density

$$
p(y, x; \theta) = p(x_L)\prod_{\ell=1}^L p(x_{\ell-1} \mid x_\ell; \theta_\ell),
$$

where $p(x_L) = \mathcal{N}(x_L; \mu_p, \Sigma_L)$ and each conditional $p(x_{\ell-1} \mid x_\ell; \theta_\ell)$ is Gaussian with mean $g_\ell(x_\ell; \theta_\ell)$ and covariance $\Sigma_{\ell-1}$. Up to constants independent of $x$, the negative log-joint energy is

$$
\mathcal{E}(x; y, \theta) = \frac{1}{2}\sum_{\ell=0}^L \bigl(x_\ell - \hat{x}_\ell\bigr)^\top \Pi_\ell \bigl(x_\ell - \hat{x}_\ell\bigr) + \frac{1}{2}\sum_{\ell=0}^L \ln\det(2\pi\Sigma_\ell),
$$

with $\hat{x}_{\ell-1} = g_\ell(x_\ell; \theta_\ell)$ for $1 \le \ell \le L$ and $\hat{x}_L = \mu_p$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. P. N. Rao and D. H. Ballard, "Predictive coding in the visual cortex: a functional interpretation of some extra-classical receptive-field effects," *Nature Neuroscience* 2(1) (1999), 79–87. <https://doi.org/10.1038/4580>
- K. Friston, "A theory of cortical responses," *Philosophical Transactions of the Royal Society B* 360(1456) (2005), 815–836, §3(e), Eqs. (3.8)–(3.10). <https://doi.org/10.1098/rstb.2005.1622>
- R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning," *Journal of Mathematical Psychology* 76 (2017), 198–211. <https://doi.org/10.1016/j.jmp.2015.11.003>
