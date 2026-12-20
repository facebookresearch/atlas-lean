# Negative log joint density of the hierarchical Gaussian generative model

For any depth $L \in \mathbb{N}$, any layer dimensions $d(\ell) \in \mathbb{N}$, arbitrary top-down maps $g_\ell(\cdot; \theta_\ell)$
with parameters $\theta_\ell$, a prior mean $\mu_p$ and symmetric positive definite covariances
$\Sigma$, the precisions $\Pi_\ell = \Sigma_\ell^{-1}$ are symmetric positive definite. For an
observation $y$ and latent states $x_\ell$, with $x_0 = y$, `jointDensity` is the prior
$N(x_L; \mu_p, \Sigma_L)$ times the conditionals
$N(x_\ell; g_{\ell+1}(x_{\ell+1}; \theta_{\ell+1}), \Sigma_\ell)$, where $N(\cdot; m, \Sigma)$ is
the multivariate Gaussian density. Its negative logarithm equals one half times the sum of the
prediction-error quadratic forms plus one half times the sum of the Gaussian log-determinant
normalizers. `layerPrediction` gives $\hat x_\ell = g_{\ell+1}(x_{\ell+1}; \theta_{\ell+1})$ below
the top and $\hat x_L = \mu_p$. Index $l \in \mathrm{Fin}\,L$ corresponds to hierarchy level
$\ell = l.\mathrm{val} + 1$; latent $x(l)$ is the state $x_{l.\mathrm{val} + 1}$ at that level.

The equality retains all normalization constants. The second sum is independent of the latent state,
so omitting it gives the energy up to constants independent of the latent states $x_\ell$.

## Sources

- R. P. N. Rao and D. H. Ballard, "Predictive coding in the visual cortex: a functional interpretation of some extra-classical receptive-field effects", Nature Neuroscience 2 (1999), 79–87, https://doi.org/10.1038/4580.
- K. Friston, "A theory of cortical responses", Philosophical Transactions of the Royal Society B 360 (2005), 815–836, §3(e), Eqs. (3.8)–(3.10), https://doi.org/10.1098/rstb.2005.1622. The source does not state the normalising constants.
- R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning", Journal of Mathematical Psychology 76 (2017), 198–211, https://doi.org/10.1016/j.jmp.2015.11.003.
