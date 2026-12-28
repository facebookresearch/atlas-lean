# The mutation realization solves the mutation martingale problem

Let $\theta_1, \theta_2 \ge 0$, let $P^\theta_x$ be the [canonical path measure of the Wright–Fisher diffusion with mutation](../construction-of-the-neutral-wright-fisher-diffus/mutation-wf-transition-kernel-and-canonical-path.md) started at $x \in [0, 1]$, and let $X$ be its [continuous modification](../construction-of-the-neutral-wright-fisher-diffus/fourth-moment-increment-bound-and-continuous-mod.md), which is [Markov for the kernels $K^\theta_t$](../strong-markov-wright-fisher-with-selection/canonical-process-and-natural-filtration/markov-property-of-a-continuous-modification.md). Then $X$ solves the [two-way mutation Wright–Fisher martingale problem](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md) without selection: for every $f \in C^2[0, 1]$,

$$f(X_t) - f(X_0) - \int_0^t L_{0,\theta} f(X_s)\, ds, \qquad L_{0,\theta} f(x) = \tfrac12 x(1-x) f''(x) + \tfrac12\bigl(\theta_1(1-x) - \theta_2 x\bigr) f'(x),$$

is a martingale. Here $\theta$ denotes the mutation parameters $\theta_1,\theta_2$, time $t$ ranges over $[0,\infty)$, and the filtration is the natural filtration of $X$.

## Depends on

- [Fourth-moment increment bound and continuous modification for the mutation diffusion](../construction-of-the-neutral-wright-fisher-diffus/fourth-moment-increment-bound-and-continuous-mod.md)
- [Markov property of the continuous canonical process of a Chapman-Kolmogorov family](../strong-markov-wright-fisher-with-selection/canonical-process-and-natural-filtration/markov-property-of-a-continuous-modification.md)
- [Two-way mutation (and selection) Wright-Fisher martingale problem](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
- [Mutation Wright–Fisher transition kernel and canonical path measure](../construction-of-the-neutral-wright-fisher-diffus/mutation-wf-transition-kernel-and-canonical-path.md)

## Proof depends on

- [The Feller semigroup of the Wright–Fisher diffusion with mutation](../wright-fisher-semigroup-and-moment-duality/mutation-wf-feller-semigroup-via-polynomial-dual.md)
- [Integral identities for a strongly continuous semigroup and its generator](../../../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md)
- [Diffusion approximation of the neutral Wright–Fisher transition operators](../wright-fisher-semigroup-and-moment-duality/tendsto-wf-step-pow-floor.md)
- [Semigroup identity on polynomials for the neutral Wright–Fisher diffusion](wf-semigroup-sub-eq-integral.md)
- [Continuous linear maps commute with interval integrals](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Integrals of conditional expectations over events in the conditioning σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of the conditional expectation](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Uniform polynomial approximation of a C² function and its derivatives](exists-polynomial-near-cont-diff-two.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Martingale problems (generic definition)](../../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 4, <https://doi.org/10.1002/9780470316658>
