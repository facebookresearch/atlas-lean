# Detailed balance of the killed Wright–Fisher kernel under selection

Let $\sigma\in\mathbb R$ and consider the Wright–Fisher diffusion without
mutation, with backward generator
$L_\sigma f(x)=x(1-x)(f''(x)/2+\sigma f'(x))$. Write $K_t^\sigma$ for its
transition kernel restricted to the interior: for $x\in(0,1)$ and Borel
$A\subseteq(0,1)$, $K_t^\sigma(x,A)=P_x^\sigma(X_t\in A)$. The absorbing
endpoint masses are excluded. Use the speed density

$$m_\sigma(x)=\frac{2e^{2\sigma x}}{x(1-x)},\qquad 0<x<1.$$

For every $t>0$ the following measures on $(0,1)^2$ are equal:

$$m_\sigma(x)\,dx\,K_t^\sigma(x,dy)
=m_\sigma(y)\,dy\,K_t^\sigma(y,dx).$$

The reversing measure $m_\sigma(x)\,dx$ has infinite mass; the identity is
not stationarity of a probability law.

## Depends on

- [Backward generator of the Wright–Fisher diffusion with selection](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)
- [Feller semigroup and transition kernels of the Wright–Fisher diffusion with selection](../construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/selection-feller-semigroup-and-transition-kernel.md)
- [Speed density with selection and mutation](../scale-and-speed-of-one-dimensional-diffusions/selection-mutation-speed-density.md)

## Proof depends on

- [Selection density on neutral path space without stochastic integrals](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/selection-density-on-neutral-path-space-no-stoch.md)
- [Selection path measure by exponential change of measure](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/selection-path-measure-by-exponential-change-of.md)
- [The neutral Gegenbauer series identifies the Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md)
- [Finite-dimensional laws of the realization](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/map-modified-state-comp-eq-finite-chain.md)

## Sources

- T. E. Huillet, *A branching diffusion model of selection: from the neutral Wright-Fisher case to the one including mutations*, [arXiv:1107.2504v1](https://arxiv.org/abs/1107.2504v1) (2011), §2.2, pp. 5–6, neutral and selected speed densities up to scale; §2.3, p. 7, exit boundaries and (4); §3.2, (19). The arXiv listing states that the paper is to appear in International Mathematical Forum (listing read 2026-12-21).
- R. Griffiths, P. A. Jenkins and D. Spanò, *Wright-Fisher diffusion bridges*, [arXiv:1703.00208v3](https://arxiv.org/abs/1703.00208v3) (2017), §2.1, after (4), §2.2, before (7), and §3.4, p. 23, (42) with $\theta=0$. Their speed density for $\gamma=2\sigma$ omits the factor $2$ used here.
