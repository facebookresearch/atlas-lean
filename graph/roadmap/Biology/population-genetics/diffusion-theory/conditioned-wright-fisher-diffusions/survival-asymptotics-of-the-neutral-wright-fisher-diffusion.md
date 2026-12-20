# Survival asymptotics of the neutral Wright–Fisher diffusion

Let $K_t$ be the [neutral Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md) on $[0, 1]$, the transition kernel of the diffusion with generator $\frac12x(1 - x)\partial_x^2$ whose endpoints $0$ and $1$ are absorbing. For every $x \in (0, 1)$,

$$\lim_{t \to \infty} e^{t}K_t(x, (0, 1)) = 6x(1 - x).$$

Since both endpoints are absorbing, $K_t(x, (0, 1))$ is the probability, started from $x$, that neither allele has been fixed by time $t$. This probability therefore decays at exponential rate $1$, with prefactor $6x(1 - x)$ depending on the starting point. The statement is for interior starting points only; for $x = 0$ or $x = 1$ the [identification page](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md) states that $K_t(x, \cdot)$ is the point mass at $x$.

## Depends on

- [Transition kernel of the neutral Wright–Fisher diffusion](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md)

## Proof depends on

- [The neutral Gegenbauer series identifies the Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md)
- [Spatial and time integrals of the neutral spectral series](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/distribution-of-absorption-time-from-the-spectra.md)

## Expansion

1. For $t > 0$ the identification page gives $K_t(x, (0, 1)) = \int_0^1 p_t(x, y)\,dy = S_t(x)$, the spatial integral of the Gegenbauer series.
2. The spatial-integral page gives $S_t(x) = x(1 - x)\bigl(6e^{-t} + O(e^{-6t})\bigr)$ as $t \to \infty$, uniformly in $x$; multiply by $e^t$ and let $t \to \infty$.

## Sources

- T. E. Huillet, A branching diffusion model of selection: from the neutral Wright–Fisher case to the one including mutations, arXiv:1107.2504v1 (2011), Section 4.1 (the tail $P(\tau_x > t)$ of the absorption time equals the integral of the transition density over $(0, 1)$, and to leading order for large $t$ it is $6e^{-t}x(1 - x)$). The arXiv listing states the paper is to appear in International Mathematical Forum (arXiv:1107.2504v1, listing read 2026-12-19). <https://arxiv.org/abs/1107.2504v1>
