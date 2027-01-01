# Fixation and absorption from the calendar-time path law

Let $x\in[0,1]$ and let $\nu:[0,\infty)\to(0,\infty)$ be continuous. Set

$$
\Lambda(t)=\int_0^t\frac{ds}{\nu(s)},\qquad H=\lim_{t\to\infty}\Lambda(t).
$$

Under a probability measure $P$, let $X$ be any **continuous-path** solution of the
[calendar-time martingale problem](calendar-time-law.md) started at $x$: the state
space is $[0,1]$, the tests are $f\in C^2(\mathbb R)$ and the generator is
$A_t f(z)=z(1-z)f''(z)/(2\nu(t))$. Under $\mathbb P_x$, let $Y$ be the
[continuous neutral Wright–Fisher diffusion](../../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/modified-process.md)
started at $x$. Write $\tau_Y$ for its [absorption time](../absorption-time.md), the
infimum of the times it takes a value in $\{0,1\}$, with $\inf\varnothing=0$.

On $C([0,\infty),[0,1])$ with its compact-open topology, define for $b\in\{0,1\}$

$$
F_b=\{w:\exists t_0\ge 0,\ \forall t\ge t_0,\ w(t)=b\}.
$$

The events $F_0$ (loss), $F_1$ (fixation) and $F_0\cup F_1$ (absorption) are Borel.
For each of these events $B$,

$$
P(X\in B)=\mathbb P_x(Y\circ\Lambda\in B).
$$

If $H=\infty$, then

$$
P(X\in F_1)=x,\qquad P(X\in F_0)=1-x,\qquad P(X\in F_0\cup F_1)=1.
$$

If $H<\infty$, then $X_t$ converges almost surely as $t\to\infty$ to a random variable
with the law of $Y_H$. The probabilities of eventual constancy at a boundary are

$$
\begin{aligned}
P(X\in F_b)&=\mathbb P_x(\tau_Y<H,\ Y_H=b) &&(b\in\{0,1\}),\\
P(X\in F_0\cup F_1)&=\mathbb P_x(\tau_Y<H).
\end{aligned}
$$

In this finite-horizon case, if $0<x<1$ then $P(X\in F_0\cup F_1)<1$.

## Depends on

- [The calendar-time law of a neutral Wright–Fisher solution](calendar-time-law.md)
- [Time-inhomogeneous martingale problem](../time-inhomogeneous-martingale-problem.md)
- [Backward generator of the Wright–Fisher diffusion with selection](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)
- [Time-changed neutral diffusion under deterministic population-size change: construction and fixation](../time-changed-neutral-diffusion-under-determinist.md)
- [Continuous modified Wright–Fisher process](../../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/modified-process.md)
- [Canonical path measure of the raw Wright–Fisher process](../../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/raw-measure.md)
- [Absorption time of a frequency path](../absorption-time.md)
- [Equality in distribution on different measure spaces](../../../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [The compact-open topology](../../../../../Topology/function-spaces/compact-open-topology/the-compact-open-topology.md)

## Proof depends on

- [Closed constraints on a continuous path](closed-path-constraints.md)
- [Measurability of an increasing union with a countably generated tail filter](increasing-union.md)
- [Evaluation of a continuous map at a fixed point is measurable](measurable-evaluation.md)
- [Pointwise limits of measurable functions are measurable](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Measurable maps preserve equality in distribution](measurable-images.md)
- [Equal laws give equal measures of preimages](measures-of-preimages.md)
- [The neutral Wright–Fisher realization solves the martingale problem](../../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/is-wright-fisher-solution-zero-modified.md)
- [Absorption in finite time](../ae-exists-absorbed.md)
- [A neutral solution started at x is fixed with probability x](../../construction-and-markov-properties-of-wright-fisher/absorption-of-the-neutral-wright-fisher-martinga/measure-real-fixation-eq.md)
- [A neutral solution started at x is lost with probability 1 − x](../../construction-and-markov-properties-of-wright-fisher/absorption-of-the-neutral-wright-fisher-martinga/measure-real-loss-eq.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Pairwise distances on sufficiently late tails](../../../../../Topology/metric-spaces/the-metric-cauchy-criterion/pairwise-distances-on-sufficiently-late-tails.md)
- [Decay of heterozygosity](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-heterozygosity.md)
- [Dynkin's formula at a fixed time](../integral-generator.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

The path-space ingredients are measurability of eventual constancy, of the set of
paths converging at infinity and of the limit on that set. The finite-horizon
probabilities concern visits to a boundary during $[0,H)$, while the limiting law
concerns the single coordinate $Y_H$.

## Sources

The transfer to continuous calendar-time solutions and the finite-horizon formulas
are derived here. The homogeneous results and the convention for equal laws are as follows.

- ATLAS, [absorption time and empty-set convention](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/library/Domains/Biology/PopulationGenetics/Diffusion/KimuraFixationProcess.lean#L103-L107),
  [persistence at either boundary](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/library/Domains/Biology/PopulationGenetics/Diffusion/KimuraFixationProcess.lean#L776-L792) and
  [almost sure absorption](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/library/Domains/Biology/PopulationGenetics/Diffusion/KimuraFixationProcess.lean#L826-L833).
- ATLAS, [neutral fixation and loss probabilities](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/library/Domains/Biology/PopulationGenetics/Diffusion/NeutralMartingaleProblem/Fixation.lean#L167-L181) and
  [neutral generator on heterozygosity](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/library/Domains/Biology/PopulationGenetics/Diffusion/WrightFisher.lean#L422-L425).
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`ProbabilityTheory.IdentDistrib.measure_mem_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/IdentDistrib.lean#L125-L128) (transfer for measurable sets).
