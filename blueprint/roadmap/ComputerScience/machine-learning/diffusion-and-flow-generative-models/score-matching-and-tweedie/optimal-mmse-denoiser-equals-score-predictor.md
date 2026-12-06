# Equivalence of MMSE denoising, score prediction, and noise prediction

Under additive Gaussian noise $\tilde{X} = X + \sigma Z$ ($\sigma > 0$), minimizing denoising MSE, score-matching loss, and $\varepsilon$-prediction loss are algebraically identical objectives differing only by positive factors of $\sigma^2$.

Let $d \ge 1$, let $\sigma > 0$, let $X \sim q_0$ be a random vector on $\mathbb{R}^d$ with finite second moment $\mathbb{E}[\|X\|_2^2] < \infty$, and let $\tilde{X} = X + \sigma Z$ where $Z \sim \mathcal{N}(0, I_d)$ is independent of $X$.

Given any measurable denoiser $D_\theta : \mathbb{R}^d \to \mathbb{R}^d$, associate to it the equivalent **score parameterization** $s_\theta(y) = (D_\theta(y) - y) / \sigma^2$ and **noise-prediction parameterization** $\varepsilon_\theta(y) = (y - D_\theta(y)) / \sigma$ (equivalently $-\sigma s_\theta(y)$).

By the $L^2$-projection property of conditional expectation and multivariate Tweedie's formula, over all measurable predictors with finite risk, the unique $q_\sigma$-a.e. minimizers of $\mathbb{E}[\|D(\tilde{X}) - X\|_2^2]$, $\mathbb{E}[\|\varepsilon(\tilde{X}) - Z\|_2^2]$ and $\mathbb{E}[\|s(\tilde{X}) - \nabla_{\tilde{x}} \log q_\sigma(\tilde{X} \mid X)\|_2^2]$ are

$$
D^*(y) = \mathbb{E}[X \mid \tilde{X} = y] = y + \sigma^2 \nabla \log q_\sigma(y), \qquad s^*(y) = \nabla \log q_\sigma(y), \qquad \varepsilon^*(y) = -\sigma \nabla \log q_\sigma(y).
$$

## Expansion

Derived here, not stated as a single identity by a cited source (Ho et al. work with a scaled clean signal and the reverse transition mean; Song and Ermon state the Gaussian denoising score loss): then the three population squared-error objectives satisfy the exact algebraic identities

$$
\mathbb{E}\bigl[\|D_\theta(\tilde{X}) - X\|_2^2\bigr] = \sigma^2 \, \mathbb{E}\bigl[\|\varepsilon_\theta(\tilde{X}) - Z\|_2^2\bigr] = \sigma^4 \, \mathbb{E}\Bigl[\bigl\|s_\theta(\tilde{X}) - \nabla_{\tilde{x}} \log q_\sigma(\tilde{X} \mid X)\bigr\|_2^2\Bigr].
$$

## Depends on

- [Denoising score matching objective](denoising-score-matching-objective.md)
- [Vincent's denoising score matching equivalence theorem](vincent-denoising-score-matching-equivalence.md)
- [Multivariate Tweedie formula for general priors](multivariate-tweedie-score-denoiser-identity.md)

## Proof depends on

- [Denoising score matching objective](denoising-score-matching-objective.md)
- [Vincent's denoising score matching equivalence theorem](vincent-denoising-score-matching-equivalence.md)
- [Multivariate Tweedie formula for general priors](multivariate-tweedie-score-denoiser-identity.md)

## Sources

- J. Ho, A. Jain, and P. Abbeel, *Denoising diffusion probabilistic models*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), Section 3.2 (noise-prediction and score-matching equivalence). <https://proceedings.neurips.cc/paper/2020/hash/4c5bcfec8584af0d967f1ab10179ca4b-Abstract.html>
- Y. Song and S. Ermon, *Generative modeling by estimating gradients of the data distribution*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), Sections 2.1 and 4.2. <https://proceedings.neurips.cc/paper/2019/hash/3001ef257407d5a371a96dcd947c7d93-Abstract.html>
- P. Vincent, *A connection between score matching and denoising autoencoders*, Neural Computation 23(7) (2011), 1661–1674, Section 4. <https://doi.org/10.1162/NECO_a_00142>
