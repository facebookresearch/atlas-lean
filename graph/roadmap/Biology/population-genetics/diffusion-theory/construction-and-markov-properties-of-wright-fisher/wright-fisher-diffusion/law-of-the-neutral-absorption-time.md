# Law and moments of the absorption time of the neutral Wright–Fisher diffusion

Let $x\in[0,1]$, let $X$ be a solution of the [neutral Wright–Fisher martingale problem](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) under a probability measure $\mathbb P$, with $X_0=x$ almost surely, and let $\tau$ be its [absorption time](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md). Let $S_t(x)$ be the [spatial integral of the neutral spectral series](distribution-of-absorption-time-from-the-spectra.md), and write $\varphi_i(x)=x(1-x)\,C^{(3/2)}_{i-1}(1-2x)$ and $\lambda_i=i(i+1)/2$.

1. For every $t>0$

$$
\mathbb P(\tau>t)=S_t(x)=\sum_{\substack{i\ge1\\i\text{ odd}}}\frac{4(2i+1)}{i(i+1)}\,\varphi_i(x)\,e^{-\lambda_it}.
$$

2. For every integer $n\ge1$

$$
\mathbb E[\tau^n]=n!\sum_{\substack{i\ge1\\i\text{ odd}}}\frac{4(2i+1)}{i(i+1)}\,\frac{\varphi_i(x)}{\lambda_i^n},
$$

and the series converges absolutely.
3. If $0<x<1$, then $\mathbb E[e^{\theta\tau}]$ is finite if and only if $\theta<1$.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Spatial and time integrals of the neutral spectral series](distribution-of-absorption-time-from-the-spectra.md)

## Proof depends on

- [Absorption in finite time](../../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Optional stopping theorem in continuous time](../../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Uniqueness in law for the neutral Wright–Fisher martingale problem](../neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md)
- [The one-time law of the realization is the neutral kernel](../neutral-wright-fisher-martingale-problem/map-modified-state.md)
- [The neutral Gegenbauer series identifies the Wright–Fisher kernel](identification-of-the-kimura-series-with-the-neu.md)
- [Layer-cake formula for powers](../../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md), for the moments from the tail
- [Gegenbauer series of the function −2(x log x + (1 − x) log(1 − x))](../../../../../Analysis/special-functions/elementary-transcendental-functions/shifted-jacobi-and-gegenbauer-polynomials/gegenbauer-series-of-the-binary-entropy.md), for the bound of $\varphi_i$

## Expansion

A good expansion separates the identity of the events that $X$ is in $(0,1)$ at the time $t$ and that $\tau>t$ from the evaluation of the moments.

## Related topics

- [Kimura–Ohta mean absorption time, process form](../../fixation-and-absorption-in-the-wright-fisher-dif/integral-absorption-time.md): the mean in closed form
- [Laplace transform of the absorption time of the neutral Wright–Fisher diffusion](laplace-transform-of-the-absorption-time.md)
- [Survival asymptotics of the neutral Wright–Fisher diffusion](../../conditioned-wright-fisher-diffusions/survival-asymptotics-of-the-neutral-wright-fisher-diffusion.md)

## Sources

- T. E. Huillet, *A branching diffusion model of selection: from the neutral Wright–Fisher case to the one including mutations*, arXiv:1107.2504v1 (2011), <https://arxiv.org/abs/1107.2504v1>, Section 4.1 (not read; unverified), to compare with for the identity of the tail of the absorption time with the integral of the transition density over $(0,1)$; as an unrefereed preprint it does not settle assertion 1, which rests on the proof given with this page.
- The form given here, assertions 2 and 3, and the proof are derived here.
