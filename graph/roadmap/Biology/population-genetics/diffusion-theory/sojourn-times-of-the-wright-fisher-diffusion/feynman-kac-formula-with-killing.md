# Feynman–Kac formula with killing for the Wright–Fisher diffusion

Let $\sigma$ be real and let $L_\sigma$ be the [backward generator](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md) of the Wright–Fisher diffusion with selection coefficient $\sigma$. Let $q, g \colon [0, 1] \to \mathbb R$ be continuous with $q \ge 0$ (the killing rate and the running payoff), and let $h(0), h(1)$ be real numbers (the terminal payoffs).

1. There is exactly one function $v$ that is continuous on $[0, 1]$ and twice continuously differentiable on $(0, 1)$ with

    $$
    L_\sigma v - q v = -g \ \text{ on } (0, 1), \qquad v(0) = h(0), \qquad v(1) = h(1).
    $$

    It is also the only continuous function on $[0, 1]$ with

    $$
    v(x) = h(0) + \bigl(h(1) - h(0)\bigr)\, u_\sigma(x) + \int_0^1 \Psi_\sigma(x, y) \bigl(g(y) - q(y) v(y)\bigr)\, dy,
    $$

    where $u_\sigma$ is [Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md) and $\Psi_\sigma$ the [sojourn density](../allele-age-and-the-maruyama-effect/selection-green.md).
2. Let $X$ be a [solution of the Wright–Fisher martingale problem](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with selection coefficient $\sigma$ under a probability measure, with $X_0 = x \in [0, 1]$ almost surely, and let $\tau$ be its [absorption time](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md). Then

    $$
    v(x) = \mathbb E\Bigl[\int_0^\tau e^{-\int_0^t q(X_s)\, ds}\, g(X_t)\, dt + e^{-\int_0^\tau q(X_s)\, ds}\, h(X_\tau)\Bigr],
    $$

    and the random variable on the right side is integrable.

For $q = 0$ and $h = 0$ this is the [occupation-time formula](occupation-time-formula-under-selection.md) for continuous functions.

## Depends on

- [Backward generator of the Wright–Fisher diffusion with selection](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)
- [Martingale problem for the Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Sojourn density of the Wright–Fisher diffusion with selection](../allele-age-and-the-maruyama-effect/selection-green.md)
- [Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)

## Proof depends on

- [Green's representation with selection](../allele-age-and-the-maruyama-effect/generator-integral-selection-green.md)
- [Sojourn density from frequency zero vanishes](../allele-age-and-the-maruyama-effect/integral-selection-green-left.md)
- [Sojourn density from frequency one vanishes](../allele-age-and-the-maruyama-effect/integral-selection-green-right.md)
- [Continuity of the sojourn density in the starting frequency](../allele-age-and-the-maruyama-effect/continuous-selection-green-left.md)
- [Kimura's fixation probability solves the backward equation](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-kimura-fixation.md)
- [Fredholm alternative, Riesz–Schauder form](../../../../Analysis/operator-theory/compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md)
- [Compactness of a closed equicontinuous family](../../../../Topology/uniform-spaces/arzel-ascoli-for-bounded-continuous-functions/compactness-of-a-closed-equicontinuous-family.md)
- [Absorption in finite time](../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)
- [Mean absorption time under selection, process form](mean-absorption-time-under-selection-process.md)
- [Product rule for martingale-problem martingales and continuous finite-variation factors](../../../../Probability/markov-chains/martingale-problems/product-rule-for-mp-martingales-and-continuous-f.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Kimura's fixation probability vanishes at frequency zero](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-zero-right.md)
- [Kimura's fixation probability equals one at frequency one](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-one-right.md)

## Expansion

First find the place of the formula for general one-dimensional diffusions in the two cited books. A good expansion gives a page to the uniqueness for the boundary value problem, by a maximum principle in the scale coordinate, one to the existence, by the Fredholm alternative for the integral equation, and one to the formula with the mean, by stopping at the exit times from $(\frac1n, 1 - \frac1n)$.

## Sources

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press (1981).
- T. Maruyama, *Stochastic Problems in Population Genetics*, Lecture Notes in Biomathematics 17, Springer (1977), <https://doi.org/10.1007/978-3-642-93065-2>, Chapters 4 and 5.
- The form given here and its proof are derived here.
