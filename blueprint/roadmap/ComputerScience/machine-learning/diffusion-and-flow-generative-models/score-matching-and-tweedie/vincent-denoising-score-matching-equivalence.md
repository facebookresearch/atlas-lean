# Vincent's denoising score matching equivalence theorem

The denoising score matching objective equals explicit score matching on the corrupted marginal density $q_\sigma$ up to an additive constant independent of $\theta$.

Let $d \ge 1$, let $q_0$ be a data probability distribution on $\mathbb{R}^d$, and let $q_\sigma(\tilde{x} \mid x)$ ($\sigma > 0$) be a strictly positive $C^1$ conditional density such that:

1. differentiation under the integral sign is valid for $q_\sigma(\tilde{x}) = \int q_\sigma(\tilde{x} \mid x)\, dq_0(x)$, giving

    $$
    \nabla_{\tilde{x}} \log q_\sigma(\tilde{x}) = \mathbb{E}\bigl[\nabla_{\tilde{x}} \log q_\sigma(\tilde{X} \mid X) \mid \tilde{X} = \tilde{x}\bigr];
    $$

2. $s_\theta(\tilde{X})$, $\nabla_{\tilde{x}} \log q_\sigma(\tilde{X})$, and $\nabla_{\tilde{x}} \log q_\sigma(\tilde{X} \mid X)$ are square-integrable under the joint law $q_\sigma(x, \tilde{x})$.

Then for every parameter $\theta$,

$$
J_{\mathrm{DSM}}(\theta) = J_{\mathrm{ESM}, q_\sigma}(\theta) + C_{\sigma},
$$

where

$$
J_{\mathrm{ESM}, q_\sigma}(\theta) = \frac{1}{2} \mathbb{E}_{\tilde{X} \sim q_\sigma}\Bigl[\bigl\|s_\theta(\tilde{X}) - \nabla_{\tilde{x}} \log q_\sigma(\tilde{X})\bigr\|_2^2\Bigr]
$$

where the $\theta$-independent constant is

$$
C_\sigma = \frac{1}{2}\mathbb{E}\bigl[\|\nabla_{\tilde{x}} \log q_\sigma(\tilde{X} \mid X)\|_2^2\bigr] - \frac{1}{2}\mathbb{E}\bigl[\|\nabla_{\tilde{x}} \log q_\sigma(\tilde{X})\|_2^2\bigr] \ge 0.
$$

The proof applies the conditional-expectation Pythagorean identity: since the marginal score equals the conditional expectation of the conditional score given $\tilde{X}$, the cross term between $s_\theta(\tilde{X}) - \nabla \log q_\sigma(\tilde{X})$ and the score residual vanishes identically.

## Depends on

- [Explicit and implicit score matching objectives](explicit-and-implicit-score-matching-objectives.md)
- [Denoising score matching objective](denoising-score-matching-objective.md)

## Proof depends on

- [Explicit and implicit score matching objectives](explicit-and-implicit-score-matching-objectives.md)
- [Denoising score matching objective](denoising-score-matching-objective.md)

## Sources

- P. Vincent, *A connection between score matching and denoising autoencoders*, Neural Computation 23(7) (2011), 1661–1674, Section 4 and Appendix. <https://doi.org/10.1162/NECO_a_00142>
