# Monotone free-energy descent of variational EM inference and learning

Alternating variational inference over recognition densities and parameter updates over generative weights monotonically decreases variational free energy while tightening a lower bound on sensory log-evidence.

**Theorem.** Let $p(y, x; \theta)$ be a parametric generative model with positive finite evidence $p(y; \theta) \in (0, \infty)$ for all $\theta \in \Theta$, and let $\mathcal{Q}$ be a nonempty family of recognition densities $q(x)$ with $F(q, y; \theta) < \infty$. Consider any alternating coordinate-descent sequence $(q^{(t)}, \theta^{(t)})$ satisfying:

1. *Variational E-step (perception):* $F(q^{(t+1)}, y; \theta^{(t)}) \le F(q^{(t)}, y; \theta^{(t)})$;
2. *Variational M-step (learning):* $F(q^{(t+1)}, y; \theta^{(t+1)}) \le F(q^{(t+1)}, y; \theta^{(t)})$.

Then for every $t \ge 0$:

$$
-\ln p(y; \theta^{(t+1)}) \le F(q^{(t+1)}, y; \theta^{(t+1)}) \le F(q^{(t+1)}, y; \theta^{(t)}) \le F(q^{(t)}, y; \theta^{(t)}).
$$

Moreover, if the E-step is exact ($q^{(t+1)} = p(\cdot \mid y; \theta^{(t)})$), then the marginal log-evidence itself is nondecreasing: $\ln p(y; \theta^{(t+1)}) \ge \ln p(y; \theta^{(t)})$.

**Derivation.** The chain of inequalities follows immediately from the two step conditions combined with the variational free-energy upper bound $-\ln p(y; \theta) \le F(q, y; \theta)$ (equivalently the evidence lower bound $\mathcal{L}(q, \theta) = -F(q, y; \theta) \le \ln p(y; \theta)$). When the E-step is exact, $D_{\mathrm{KL}}(q^{(t+1)} \,\|\, p(\cdot \mid y; \theta^{(t)})) = 0$ so $F(q^{(t+1)}, y; \theta^{(t)}) = -\ln p(y; \theta^{(t)})$, forcing $-\ln p(y; \theta^{(t+1)}) \le -\ln p(y; \theta^{(t)})$.

## Depends on

- [Hierarchical Gaussian generative model for cortical predictive coding](hierarchical-gaussian-generative-model.md)
- [Variational free energy as an upper bound on surprise](../../../../neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/free-energy-principle/variational-free-energy-bound-on-surprise.md)
- [The evidence lower bound](../../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/elbo-le-log-lik.md)

## Proof depends on

- [Hierarchical Gaussian generative model for cortical predictive coding](hierarchical-gaussian-generative-model.md)
- [Variational free energy as an upper bound on surprise](../../../../neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/free-energy-principle/variational-free-energy-bound-on-surprise.md)
- [The evidence lower bound](../../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/elbo-le-log-lik.md)

## Sources

- R. M. Neal and G. E. Hinton, "A view of the EM algorithm that justifies incremental, sparse, and other variants," in *Learning in Graphical Models*, Springer, 1998, pp. 355–368. <https://doi.org/10.1007/978-94-011-5014-9_12>
- K. Friston, "Hierarchical models in the brain," *PLoS Computational Biology* 4(11) (2008), e1000211. <https://doi.org/10.1371/journal.pcbi.1000211>
