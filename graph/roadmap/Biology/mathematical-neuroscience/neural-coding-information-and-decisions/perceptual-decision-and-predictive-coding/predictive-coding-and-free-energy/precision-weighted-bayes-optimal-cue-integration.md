# Precision-weighted Bayes-optimal cue integration via predictive coding

For a scalar stimulus observed through conditionally independent Gaussian sensory channels with a Gaussian prior, predictive-coding gradient flow converges exponentially to the exact precision-weighted Bayesian posterior mean.

**Theorem.** Let $x \sim \mathcal{N}(\mu_p, \pi_p^{-1})$ with prior precision $\pi_p > 0$, and let $K \ge 1$ conditionally independent sensory cues satisfy $y_k \mid x \sim \mathcal{N}(x, \pi_k^{-1})$ with positive cue precisions $\pi_k > 0$. Set $\pi_{\mathrm{tot}} = \pi_p + \sum_{k=1}^K \pi_k > 0$. Then the predictive-coding inference ODE ($\tau > 0$)

$$
\tau\,\frac{d\mu}{dt} = -\pi_p(\mu - \mu_p) + \sum_{k=1}^K \pi_k(y_k - \mu)
$$

has the unique globally exponentially stable equilibrium

$$
\mu^* = \frac{\pi_p \mu_p + \sum_{k=1}^K \pi_k y_k}{\pi_p + \sum_{k=1}^K \pi_k},
$$

with exact closed-form relaxation $\mu(t) = \mu^* + (\mu(0) - \mu^*)e^{-\pi_{\mathrm{tot}} t / \tau}$, matching the exact Bayesian posterior mean (and reducing to maximum-likelihood cue combination in the flat-prior limit $\pi_p \to 0^+$).

**Derivation.** Rewriting the linear scalar ODE as $\tau\,\dot{\mu} = -\pi_{\mathrm{tot}}(\mu - \mu^*)$ directly yields the unique fixed point and exponential decay at rate $\pi_{\mathrm{tot}}/\tau > 0$. By exactness of linear-Gaussian variational inference, $\mu^*$ equals $\mathbb{E}[x \mid y_1, \dots, y_K]$ with posterior precision $\pi_{\mathrm{tot}}$.

## Depends on

- [Precision-weighted prediction-error message passing as free-energy gradient flow](precision-weighted-prediction-error-dynamics.md)
- [Exactness of Gaussian variational free-energy minimization in linear-Gaussian models](linear-gaussian-exact-variational-posterior.md)
- [Maximum-likelihood combination of independent Gaussian cues](../../brain-and-cognitive-science/perception/maximum-likelihood-cue-combination.md)

## Proof depends on

- [Precision-weighted prediction-error message passing as free-energy gradient flow](precision-weighted-prediction-error-dynamics.md)
- [Exactness of Gaussian variational free-energy minimization in linear-Gaussian models](linear-gaussian-exact-variational-posterior.md)

## Sources

- R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning," *Journal of Mathematical Psychology* 76 (2017), 198–211, §2. <https://doi.org/10.1016/j.jmp.2015.11.003>
- M. O. Ernst and M. S. Banks, "Humans integrate visual and haptic information in a statistically optimal fashion," *Nature* 415 (2002), 429–433. <https://doi.org/10.1038/415429a>
