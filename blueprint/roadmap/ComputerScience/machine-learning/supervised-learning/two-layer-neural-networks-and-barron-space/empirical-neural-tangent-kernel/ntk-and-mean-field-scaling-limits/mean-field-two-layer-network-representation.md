# Mean-field representation of two-layer neural networks

In mean-field ($1/m$) scaling, a width-$m$ two-layer network is written as the expectation $f_\mu(x) = \int \Phi(\theta, x)\, d\mu(\theta)$ under the empirical measure $\mu_m = \frac{1}{m}\sum_{j=1}^m \delta_{\theta_j}$, making the risk convex in $\mu$.

Let $\Theta \subseteq \mathbb{R}^p$ be a neuron parameter space (for instance, $\theta = (a, w) \in \mathbb{R} \times \mathbb{R}^d$), let $\mathcal{X}$ be an input space, and let $\Phi : \Theta \times \mathcal{X} \to \mathbb{R}$ be a measurable single-neuron feature map (such as $\Phi((a, w), x) = a \sigma(\langle w, x \rangle)$).

For any probability measure $\mu \in \mathcal{P}(\Theta)$ such that $\theta \mapsto \Phi(\theta, x)$ is $\mu$-integrable for $\mathcal{D}$-almost every $x$, the **mean-field two-layer network** associated with $\mu$ is

$$
f_\mu(x) = \int_{\Theta} \Phi(\theta, x) \, d\mu(\theta).
$$

A finite-width network with $m \ge 1$ hidden neurons and parameters $\theta_1, \dots, \theta_m \in \Theta$ in **mean-field ($1/m$) scaling** corresponds to the empirical probability measure $\mu_m = \frac{1}{m} \sum_{j=1}^m \delta_{\theta_j}$:

$$
f_{\mu_m}(x) = \frac{1}{m} \sum_{j=1}^{m} \Phi(\theta_j, x).
$$

Given a data distribution $\mathcal{D}$ on $\mathcal{X} \times \mathbb{R}$ and squared loss, the page assumes $\mathbb{E}[y^2] < \infty$ and defines the population risk functional for every $\mu$ with $\int_\Theta \mathbb{E}[\Phi(\theta, x)^2]\, d\mu(\theta) < \infty$ by

$$
R(\mu) = \frac{1}{2} \mathbb{E}_{(x, y) \sim \mathcal{D}}\bigl[(f_\mu(x) - y)^2\bigr] = \frac{1}{2} \mathbb{E}[y^2] + \int_{\Theta} V(\theta)\, d\mu(\theta) + \frac{1}{2} \int_{\Theta \times \Theta} U(\theta, \theta')\, d\mu(\theta)\, d\mu(\theta'),
$$

where $V(\theta) = -\mathbb{E}[y \Phi(\theta, x)]$ is the linear potential and $U(\theta, \theta') = \mathbb{E}[\Phi(\theta, x) \Phi(\theta', x)]$ is the symmetric interaction kernel. With finite label second moment, the expectation defining $V(\theta)$ is finite for $\theta$ of finite feature second moment; the expectation defining $U(\theta,\theta')$ is finite when both features have finite second moment.

## Depends on

- [Barron norm](../../barron-norm.md)
- [Wasserstein distance of order $p$](../../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Barron norm](../../barron-norm.md)
- [Wasserstein distance of order $p$](../../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Sources

- S. Mei, A. Montanari, and P.-M. Nguyen, *A mean field view of the landscape of two-layer neural networks*, Proceedings of the National Academy of Sciences 115(33) (2018), E7665–E7671, Section 2. <https://doi.org/10.1073/pnas.1806579115>
- L. Chizat and F. Bach, *On the global convergence of gradient descent for over-parameterized models using optimal transport*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), Section 2. <https://proceedings.neurips.cc/paper/2018/hash/a1afc58c6ca9540d057299ec3016d726-Abstract.html>
