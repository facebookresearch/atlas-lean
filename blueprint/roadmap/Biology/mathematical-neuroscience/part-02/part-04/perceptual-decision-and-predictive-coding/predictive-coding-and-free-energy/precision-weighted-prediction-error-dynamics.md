# Precision-weighted prediction-error message passing as free-energy gradient flow

Gradient descent on the hierarchical Gaussian negative log-joint energy decomposes into local recurrent dynamics between representation units and precision-weighted prediction-error units.

**Theorem.** In a $C^1$ hierarchical Gaussian generative model with sensory input $\mu_0 = y$, latent estimates $\mu = (\mu_1, \dots, \mu_L)$, and positive definite precisions $\Pi_\ell = \Sigma_\ell^{-1} \succ 0$, define the *precision-weighted prediction errors*

$$
\varepsilon_\ell = \Pi_\ell\bigl(\mu_\ell - g_{\ell+1}(\mu_{\ell+1})\bigr) \quad (0 \le \ell \le L - 1), \qquad \varepsilon_L = \Pi_L(\mu_L - \mu_p).
$$

(Friston's errors are whitened, $\xi_\ell = \Sigma_\ell^{-1/2}(\mu_\ell - g_{\ell+1}(\mu_{\ell+1}))$, so that $\varepsilon_\ell = \Sigma_\ell^{-1/2}\xi_\ell$.) For every $\tau_\mu > 0$, the gradient-descent ODE $\tau_\mu \dot{\mu}_\ell = -\nabla_{\mu_\ell}\mathcal{E}$ takes the purely local bidirectional message-passing form

$$
\tau_\mu \frac{d\mu_\ell}{dt} = -\varepsilon_\ell + \bigl(D g_\ell(\mu_\ell)\bigr)^\top \varepsilon_{\ell-1} \qquad (\ell = 1, \dots, L),
$$

where top-down predictions $g_{\ell+1}(\mu_{\ell+1})$ enter $\varepsilon_\ell$ and bottom-up errors $\varepsilon_{\ell-1}$ drive $\mu_\ell$ through the transpose Jacobian.

**Derivation.** Because $\mu_\ell$ appears in exactly two quadratic terms of $\mathcal{E}$ (its own prior-prediction error at level $\ell$ and the predicted mean $g_\ell(\mu_\ell)$ at level $\ell - 1$), the chain rule and symmetry of $\Pi_\ell, \Pi_{\ell-1}$ give

$$
\nabla_{\mu_\ell}\mathcal{E} = \varepsilon_\ell - \bigl(D g_\ell(\mu_\ell)\bigr)^\top \varepsilon_{\ell-1}.
$$

*Derived, not stated in the cited sources:* taking the inner product with $\dot{\mu}$ shows that along every solution the energy decreases monotonically, $\frac{d}{dt}\mathcal{E}(\mu(t); y, \theta) = -\tau_\mu \sum_{\ell=1}^L \|\dot{\mu}_\ell(t)\|_2^2 \le 0$, with equality exactly at stationary points ($\varepsilon_\ell = (D g_\ell(\mu_\ell))^\top \varepsilon_{\ell-1}$ for all $\ell$).

## Depends on

- [Hierarchical Gaussian generative model for cortical predictive coding](hierarchical-gaussian-generative-model.md)
- [Laplace approximation to variational free energy and optimal posterior covariance](laplace-approximation-to-variational-free-energy.md)

## Proof depends on

- [Hierarchical Gaussian generative model for cortical predictive coding](hierarchical-gaussian-generative-model.md)
- [Laplace approximation to variational free energy and optimal posterior covariance](laplace-approximation-to-variational-free-energy.md)

## Sources

- R. P. N. Rao and D. H. Ballard, "Predictive coding in the visual cortex: a functional interpretation of some extra-classical receptive-field effects," *Nature Neuroscience* 2(1) (1999), 79–87, Eqs. (5)–(7). <https://doi.org/10.1038/4580>
- K. Friston, "A theory of cortical responses," *Philosophical Transactions of the Royal Society B* 360(1456) (2005), 815–836, §3, Eqs. (3.10)–(3.11). <https://doi.org/10.1098/rstb.2005.1622>
- R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning," *Journal of Mathematical Psychology* 76 (2017), 198–211, §4.2, Eqs. (53)–(54). <https://doi.org/10.1016/j.jmp.2015.11.003>
