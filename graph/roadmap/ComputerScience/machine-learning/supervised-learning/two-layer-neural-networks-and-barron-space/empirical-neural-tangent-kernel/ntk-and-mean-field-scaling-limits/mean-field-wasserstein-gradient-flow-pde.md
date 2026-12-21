# Mean-field Wasserstein gradient-flow PDE for two-layer networks

In mean-field scaling, rescaled gradient flow on neuron parameters induces a Wasserstein-2 gradient flow of the population risk governed by the nonlinear continuity PDE $\partial_t \mu_t = \nabla \cdot (\mu_t \nabla \Psi(\cdot; \mu_t))$.

Let $R(\mu)$ be the mean-field population risk functional on $\mathcal{P}_2(\Theta)$ with potential $V$ and symmetric interaction kernel $U$, and assume that $V$ is differentiable and $U$ is differentiable in its first argument, with $\nabla V$ and $\nabla_1 U$ bounded and Lipschitz continuous.

The **first variation** (effective potential) of $R$ at $\mu \in \mathcal{P}_2(\Theta)$ is the function $\Psi(\cdot; \mu) : \Theta \to \mathbb{R}$ given by

$$
\Psi(\theta; \mu) = \frac{\delta R}{\delta \mu}(\theta) = V(\theta) + \int_{\Theta} U(\theta, \theta')\, d\mu(\theta') = \mathbb{E}_{(x, y) \sim \mathcal{D}}\bigl[(f_\mu(x) - y) \Phi(\theta, x)\bigr].
$$

The **mean-field distributional PDE** (or McKean–Vlasov continuity equation) for a weakly continuous curve of probability measures $(\mu_t)_{t \ge 0}$ in $\mathcal{P}_2(\Theta)$ initialized at $\mu_0$ is

$$
\partial_t \mu_t = \nabla_\theta \cdot \bigl(\mu_t \, \nabla_\theta \Psi(\theta; \mu_t)\bigr),
$$

understood in the weak (distributional) sense: for every smooth compactly supported test function $\varphi \in C_c^\infty(\Theta)$ and every $t \ge 0$,

$$
\frac{d}{dt} \int_{\Theta} \varphi(\theta) \, d\mu_t(\theta) = -\int_{\Theta} \bigl\langle \nabla \varphi(\theta),\, \nabla_\theta \Psi(\theta; \mu_t) \bigr\rangle \, d\mu_t(\theta).
$$

If $m$ particles $\theta_1(t), \dots, \theta_m(t)$ solve the $m$-scaled gradient flow

$$
\dot{\theta}_j(t) = -m \nabla_{\theta_j} R(\mu_t) = -\nabla_\theta \Psi(\theta_j(t); \mu_t),
$$

then their empirical measure $\mu_t = \frac{1}{m} \sum_{j=1}^m \delta_{\theta_j(t)}$ solves this weak continuity PDE, allowing $O(1)$ feature movement unlike the lazy NTK limit.

## Depends on

- [Wasserstein distance of order $p$](../../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Mean-field representation of two-layer neural networks](mean-field-two-layer-network-representation.md)
- [Mean Field Risk](mean-field-risk.md)
- [Mean Field Potential](mean-field-potential.md)
- [Mean Field Interaction](mean-field-interaction.md)
- [Empirical law of the first n terms of a sequence](../../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/empirical-law.md)

## Proof depends on

- [Wasserstein distance of order $p$](../../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Mean-field representation of two-layer neural networks](mean-field-two-layer-network-representation.md)
- [Empirical law as an average of point masses](../../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/empirical-law-eq.md)
- [Mean-field risk of two-layer networks](mean-field-representation.md)

## Sources

- S. Mei, A. Montanari, and P.-M. Nguyen, *A mean field view of the landscape of two-layer neural networks*, Proceedings of the National Academy of Sciences 115(33) (2018), E7665–E7671, Section 2 (distributional dynamics PDE). <https://doi.org/10.1073/pnas.1806579115>
- L. Chizat and F. Bach, *On the global convergence of gradient descent for over-parameterized models using optimal transport*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), Section 2.2. <https://proceedings.neurips.cc/paper/2018/hash/a1afc58c6ca9540d057299ec3016d726-Abstract.html>
