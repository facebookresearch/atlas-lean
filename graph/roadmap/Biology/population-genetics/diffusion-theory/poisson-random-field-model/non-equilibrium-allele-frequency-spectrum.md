# Non-equilibrium allele frequency spectrum

Let $\gamma \in \mathbb{R}$ be a scaled selection coefficient, let $\theta \ge 0$ be the expected number of new mutations per generation in the whole population, and measure time in units of $N$ generations for a population of $N$ gene copies. Let $\xi$ be the [Wright–Fisher diffusion](wright-fisher-start.md) with selection $\gamma$,

$$ d\xi_t = \gamma \xi_t (1-\xi_t)\, dt + \sqrt{\xi_t(1-\xi_t)}\, dW_t , $$

with fixation time $\tau_1$, and let $\mathbb{P}^{*\gamma}_x(\tau_1 \le t)$ be the [probability](conditioned-fixation-cdf.md) that the diffusion started at $x$ and conditioned on fixation has fixed by time $t$. Put $\omega_\gamma = 2\gamma/(1-e^{-2\gamma})$ ($\omega_0 = 1$, the [Kimura slope](../wright-fisher-diffusion/kimura-slope.md)) and $\pi_\gamma(y) = (1-e^{-2\gamma(1-y)})/(\gamma y (1-y))$ ($\pi_0(y) = 2/y$, the [allele frequency kernel](afs-kernel.md)).

Start a population of $N$ gene copies at time $0$ with no mutations; new mutations arrive as a Poisson process of rate $N\theta$ per unit time, each starting at frequency $1/N$ and following an independent path of the diffusion. Let $\mathbb{E}\langle \mathcal{X}^N_t, f\rangle$ be the [mean](expected-field.md) of the pairing of $f$ with the resulting random field $\mathcal{X}^N_t$ of derived-allele frequencies at time $t$. Then for every $t \ge 0$ and every [test function](is-spectrum-test.md) $f$, measurable and bounded on $[0, 1]$ with $f(0) = f(1) = 0$ and $\int_0^1 y^{-1}|f(y)|\,dy < \infty$,

$$ \lim_{N\to\infty} \mathbb{E}\langle \mathcal{X}^N_t, f\rangle = \theta\omega_\gamma \int_0^1 f(y)\, \mathbb{P}^{*\gamma}_{1-y}(\tau_1 \le t)\, \pi_\gamma(y)\, dy . $$

## Sources

- Ingemar Kaj and Carina F. Mugal, *The non-equilibrium allele frequency spectrum in a Poisson random field framework*, Theor. Popul. Biol. 111 (2016), 51–64. <https://doi.org/10.1016/j.tpb.2016.06.003> Section 2 (Poisson random field model; Propositions 1 and 2) and Section 3.1, Theorem 1. Locators use the numbering of the preprint arXiv:1512.04925.
- The source states the theorem for the diffusion given by its stochastic differential equation; the statement above gives each Wright–Fisher diffusion by its martingale problem and holds for every choice of its solutions.
