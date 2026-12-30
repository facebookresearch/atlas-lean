# Neutral Wright–Fisher paths conditioned on long survival

Let $P_x$ be the law of the continuous neutral Wright–Fisher diffusion $X$
without mutation, started at $x\in(0,1)$, with absorbing endpoints. Write
$D_T=\{X_T\in(0,1)\}$ for survival through time $T$. Let $Q_x$ be the law
of the continuous Wright–Fisher diffusion from the same $x$ with zero
selection and mutation parameters $(2,2)$. Put $h(y)=y(1-y)$.

For every fixed $s\ge 0$, write $X_{[0,s]}$ for the path up to time $s$.
For every Borel set $B$ of $C([0,s],[0,1])$ with the uniform topology,

$$\lim_{T\to\infty}P_x(X_{[0,s]}\in B\mid D_T)
= Q_x(X_{[0,s]}\in B)
= \mathbb E_{P_x}\!\left[\mathbf 1_{\{X_{[0,s]}\in B\}}
\frac{e^s h(X_s)}{h(x)}\right].$$

The conditional law is taken for $T>s$ with $P_x(D_T)>0$, which holds
for all sufficiently large $T$. This fixed-window limit defines the
Q-process. The observation time $s$ does not move with the conditioning
horizon $T$.

## Depends on

- [Continuous realization as a process with values in the unit interval](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/modified-state.md)
- [Law of a continuous modification on the space of continuous paths](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/law-of-a-continuous-modification-on-c-0-infinity.md)
- [Mutation Wright–Fisher transition kernel and canonical path measure](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/mutation-wf-transition-kernel-and-canonical-path.md)
- [Continuous modification for the mutation diffusion](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/fourth-moment-increment-bound-and-continuous-mod.md)

## Proof depends on

- [The first Dirichlet mode and the neutral Wright–Fisher transform](neutral-dirichlet-mode-and-transform.md)
- [Survival asymptotics of the neutral Wright–Fisher diffusion](survival-asymptotics-of-the-neutral-wright-fisher-diffusion.md)
- [The one-time law of the realization is the neutral kernel](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/map-modified-state.md)
- [Markov property of the neutral Wright–Fisher realization](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/cond-exp-modified-process-eq-wf-semigrou.md)
- [Kernel form of the Markov property](../construction-and-markov-properties-of-wright-fisher/strong-markov-property-of-the-wright-fisher-diff/map-restrict-eq-comp.md)
- [The neutral Gegenbauer series identifies the Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md)
- [Spatial and time integrals of the neutral spectral series](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/distribution-of-absorption-time-from-the-spectra.md)

## Sources

The path-law result for the two absorbing endpoints is derived here. The sources supply the following conventions.

- P. Cattiaux, P. Collet, A. Lambert, S. Martínez, S. Méléard and J. San Martín, *Quasi-stationary distributions and diffusion models in population dynamics*, [arXiv:math/0703781v3](https://arxiv.org/abs/math/0703781v3) (2009), §1, p. 2, and §6, Corollary 6.1, pp. 20–21: the definition by fixed-window events. Their diffusion is on the half-line, with absorption at zero.
- R. Griffiths, P. A. Jenkins and D. Spanò, *Wright-Fisher diffusion bridges*, [arXiv:1703.00208v3](https://arxiv.org/abs/1703.00208v3) (2017), §2, (1), and §3.2, (25), pp. 17–18: mutation parameters and space-time transform convention.
