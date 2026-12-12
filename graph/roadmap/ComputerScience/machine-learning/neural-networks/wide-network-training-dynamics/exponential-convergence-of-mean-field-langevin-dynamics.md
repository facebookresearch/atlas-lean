# Exponential convergence of mean-field Langevin dynamics

The entropy-regularized training dynamics of an infinitely wide two-layer network converge exponentially fast to the minimizer when its proximal Gibbs measures satisfy a uniform log-Sobolev inequality.

**Theorem (exponential convergence of mean-field Langevin dynamics).** Let $\mathcal{P}$ be the set of probability densities on $\mathbb{R}^p$ with finite entropy and second moment, let $F : \mathcal{P} \to \mathbb{R}$ be convex along linear interpolations, and let $\lambda > 0$ and $\mathcal{L}(q) = F(q) + \lambda \int q \log q$. Assume that the first variation $\frac{\delta F}{\delta q}(q)(\theta)$ exists and is smooth in $\theta$, that $\frac{\delta F}{\delta q}(q)(\theta) = O(1 + \|\theta\|_2^2)$ uniformly over $q \in \mathcal{P}$, and that the proximal Gibbs densities $p_q(\theta) \propto \exp\bigl( -\lambda^{-1} \frac{\delta F}{\delta q}(q)(\theta) \bigr)$ have finite normalizing constants and satisfy a logarithmic Sobolev inequality with a constant $\alpha > 0$ independent of $q$. Let $(q_t)_{t \ge 0}$ solve the mean-field Langevin equation

$$
\partial_t q_t = \nabla \cdot \Bigl( q_t \nabla \frac{\delta F}{\delta q}(q_t) \Bigr) + \lambda \Delta q_t .
$$

Then $\mathcal{L}$ has a minimizer $q_*$ and

$$
\mathcal{L}(q_t) - \mathcal{L}(q_*) \le e^{-2 \alpha \lambda t} \bigl( \mathcal{L}(q_0) - \mathcal{L}(q_*) \bigr) \quad \text{for all } t \ge 0.
$$

For two-layer networks, $F(q) = \mathbb{E}\, \ell\bigl( \int h_\theta(X) \, q(\theta) \, d\theta, Y \bigr) + \lambda' \int \|\theta\|_2^2 \, q(\theta) \, d\theta$ with a smooth loss $\ell$ convex in its first argument, neurons $h_\theta$ that are bounded and smooth with bounded derivatives, and $\lambda' > 0$. The interaction term then has bounded gradient while the quadratic confinement $\lambda' \|\theta\|^2$ makes $p_q$ a bounded perturbation of a Gaussian, so the uniform log-Sobolev inequality holds with $\alpha = \frac{2\lambda'}{\lambda} \exp(-O(\lambda^{-1}))$ by the Holley–Stroock perturbation lemma.

## Expansion

The key identity is that the objective gap is bounded by $\lambda$ times the relative entropy of $q_t$ with respect to $p_{q_t}$, by convexity of $F$; and the time derivative of $\mathcal{L}(q_t)$ is minus $\lambda^2$ times the relative Fisher information to $p_{q_t}$. The log-Sobolev inequality links the two, giving exponential decay by Grönwall. The confinement must come from the quadratic penalty: a first variation with bounded gradient alone cannot give a log-Sobolev inequality on all of $\mathbb{R}^p$, since $p_q$ would not even be normalizable. Pages needed: first variation and linear convexity of functionals on measures, the energy dissipation identity, the entropy sandwich from convexity, the log-Sobolev inequality and the Holley–Stroock perturbation lemma.

## Depends on

- [Mean-field Wasserstein gradient-flow PDE for two-layer networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/mean-field-wasserstein-gradient-flow-pde.md)

## Proof depends on

- [Mean-field Wasserstein gradient-flow PDE for two-layer networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/mean-field-wasserstein-gradient-flow-pde.md)

## Sources

- A. Nitanda, D. Wu and T. Suzuki, *Convex analysis of the mean field Langevin dynamics*, Proceedings of the 25th International Conference on Artificial Intelligence and Statistics (AISTATS 2022), PMLR 151, 9741-9757, 2022; numbering of arXiv:2201.10469v2, Assumptions 1 and 2, Theorem 1 and Section 2.3. <https://arxiv.org/abs/2201.10469v2>
- L. Chizat, *Mean-field Langevin dynamics: exponential convergence and annealing*, Transactions on Machine Learning Research, 2022; numbering of arXiv:2202.01009v3, Theorem 3.2. <https://arxiv.org/abs/2202.01009v3>
