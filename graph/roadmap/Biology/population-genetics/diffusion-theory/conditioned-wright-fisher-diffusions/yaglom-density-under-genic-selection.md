# Yaglom density of the Wright–Fisher diffusion under genic selection

Let $X$ be the Wright–Fisher diffusion without mutation, started at
$x\in(0,1)$, with absorbing endpoints and real selection coefficient
$\sigma\ne 0$. Write $K_t^\sigma$ for its transition kernel restricted to
$(0,1)$, and let $w_\sigma$ be a positive first Dirichlet eigenfunction of
its backward generator $L_\sigma f(y)=y(1-y)(f''(y)/2+\sigma f'(y))$.
Use the speed density $m_\sigma(y)=2e^{2\sigma y}/(y(1-y))$.

For $t>0$ with $K_t^\sigma(x,(0,1))>0$, consider the conditional law of
$X_t$ given survival to that same time:

$$A\longmapsto\frac{K_t^\sigma(x,A)}{K_t^\sigma(x,(0,1))},
\qquad A\subseteq(0,1)\text{ Borel}.$$

As $t\to\infty$ this law converges weakly to a probability law independent of $x$.
Its Lebesgue density is

$$q_\sigma(y)=\frac{w_\sigma(y)m_\sigma(y)}{Z_\sigma},\qquad
Z_\sigma=\int_0^1 w_\sigma(z)m_\sigma(z)\,dz\in(0,\infty),
\qquad 0<y<1.$$

## Depends on

- [Feller semigroup and transition kernels of the Wright–Fisher diffusion with selection](../construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/selection-feller-semigroup-and-transition-kernel.md)
- [Positive first Dirichlet mode under genic selection](positive-dirichlet-mode-under-genic-selection.md)
- [Speed density with selection and mutation](../scale-and-speed-of-one-dimensional-diffusions/selection-mutation-speed-density.md)

## Proof depends on

- [Detailed balance of the killed Wright–Fisher kernel under selection](detailed-balance-of-the-killed-selection-kernel.md)
- [Martingale problem for the Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Under the selection path measure the canonical process solves the selection martingale problem](../wright-fisher-diffusion-with-selection-and-mutat/under-p-alpha-the-canonical-process-solves-the-s.md)
- [Selection density on neutral path space without stochastic integrals](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/selection-density-on-neutral-path-space-no-stoch.md)
- [The neutral Gegenbauer series identifies the Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md)
- [Convergence and large-time bound of the neutral Gegenbauer series](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-1955-eigen-series-convergence-and-pde-for.md)

## Sources

- T. E. Huillet, *A branching diffusion model of selection: from the neutral Wright-Fisher case to the one including mutations*, [arXiv:1107.2504v1](https://arxiv.org/abs/1107.2504v1) (2011), §2.3, pp. 7–8, the conditional density after (6) and its limit (8), §2.5, the relation between the forward and backward eigenfunctions after (16), and §5, pp. 19–20, the definitions before (23) and the normalized limit in (24). The arXiv listing states that the paper is to appear in International Mathematical Forum (listing read 2026-12-21).
- R. Griffiths, P. A. Jenkins and D. Spanò, *Wright-Fisher diffusion bridges*, [arXiv:1703.00208v3](https://arxiv.org/abs/1703.00208v3) (2017), §2.2, p. 8, after (7), and §3.4, p. 25, the Yaglom density above (43), with $\theta=0$ and $\gamma=2\sigma$.
