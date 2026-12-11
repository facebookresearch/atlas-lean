# Denoising score matching objective

Given a noise transition kernel $q_\sigma(\tilde{x} \mid x)$, denoising score matching trains $s_\theta(\tilde{x})$ directly against the tractable conditional score $\nabla_{\tilde{x}} \log q_\sigma(\tilde{x} \mid x)$.

Let $d \ge 1$ be an integer, let $q_0$ be a data probability distribution on $\mathbb{R}^d$, and let $q_\sigma(\tilde{x} \mid x)$ ($\sigma > 0$) be a family of strictly positive $C^1$ conditional transition densities on $\mathbb{R}^d$ (for example, the isotropic Gaussian kernel $\mathcal{N}(\tilde{x}; x, \sigma^2 I_d)$, whose conditional score is $-(\tilde{x} - x) / \sigma^2$).

Let $q_\sigma(\tilde{x}) = \int q_\sigma(\tilde{x} \mid x)\, dq_0(x)$ be the corrupted marginal density and let $q_\sigma(x, \tilde{x})$ be the joint law of $(X, \tilde{X})$ with $X \sim q_0$ and $\tilde{X} \mid X = x \sim q_\sigma(\cdot \mid x)$. For a measurable model score $s_\theta : \mathbb{R}^d \to \mathbb{R}^d$, the **denoising score matching (DSM)** objective is

$$
J_{\mathrm{DSM}}(\theta) = \frac{1}{2} \mathbb{E}_{(X, \tilde{X}) \sim q_\sigma} \Bigl[ \bigl\| s_\theta(\tilde{X}) - \nabla_{\tilde{x}} \log q_\sigma(\tilde{X} \mid X) \bigr\|_2^2 \Bigr].
$$

Unlike implicit score matching, $J_{\mathrm{DSM}}$ requires neither second derivatives nor Jacobian trace evaluations of $s_\theta$, and remains well-defined even when the clean data law $q_0$ is discrete or supported on a lower-dimensional manifold.

## Depends on

- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)

## Proof depends on

- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)

## Background

- [Score and optimal denoiser for Gaussian data](../gaussian-data-score-and-denoiser.md): explicit Gaussian score specialization

## Sources

- P. Vincent, *A connection between score matching and denoising autoencoders*, Neural Computation 23(7) (2011), 1661–1674, Section 4. <https://doi.org/10.1162/NECO_a_00142>
