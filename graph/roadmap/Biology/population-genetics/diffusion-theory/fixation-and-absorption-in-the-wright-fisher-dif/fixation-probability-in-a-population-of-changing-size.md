# Fixation probability in a population of changing size

This node covers the probability of fixation of a selected allele in a population whose size changes in
time. Otto and Whitlock (1997) calculate the fixation probability of beneficial mutations for a
population whose size changes once, one growing or declining exponentially or logistically, and one that
fluctuates; their results are based on a branching process model and are shown to be approximate
solutions of the diffusion equation that describes the change of the fixation probability over time, and
the diffusion equation also gives the fixation probability of deleterious alleles in such populations.

## Depends on

- [Time-inhomogeneous martingale problem](time-inhomogeneous-martingale-problem.md) for a prescribed size history.
- [Backward generator with genic selection](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md) and [Wright–Fisher martingale problem](is-wright-fisher-solution.md) for each constant-size epoch.
- [Hitting time from a specified starting time](../construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/time-dependent-wright-fisher-diffusions/hitting-time-from-a-starting-time.md) for the target frequency $1$.
- [Kimura's fixation function](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md) for constant size and for the final epoch after a single change.

## Proof depends on

- [Time-changed neutral Wright–Fisher diffusion](time-changed-neutral-diffusion-under-determinist.md) as the reference process for a continuous positive size history.
- [Novikov's criterion](../../../../Probability/stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/novikov-and-kazamaki-martingale-criteria.md) and the [Girsanov–Meyer theorem](../../../../Probability/stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/girsanov-theorem-for-continuous-local-martingales.md) for the change of measure on finite time intervals.
- [Transition kernels with selection](../construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/selection-feller-semigroup-and-transition-kernel.md) and [measurability of the selection path law in the initial frequency](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/selection-path-measure-by-exponential-change-of.md) for the two constant-size epochs.
- Absorption at [frequency zero](../construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/time-dependent-wright-fisher-diffusions/absorption-at-zero-under-constant-selection.md) and [frequency one](../construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/time-dependent-wright-fisher-diffusions/absorption-at-one-under-constant-selection.md) within each constant-size epoch.
- At constant size, [Kimura's fixation probability for the process](measure-real-fixation.md) and its [closed form in terms of population size for nonzero selection](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-two-mul-mul.md).
- [Twice continuous differentiability](cont-diff-kimura-fixation.md), the [stationary backward equation](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-kimura-fixation.md) and the boundary values at [zero](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-zero-right.md) and [one](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-one-right.md) for Kimura's function.
- [Uniqueness for the stationary boundary value problem at constant size](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/eq-kimura-fixation-of-cont-diff-on.md).

## Expansion

A sound expansion constructs the time-inhomogeneous Wright–Fisher diffusion for a given size history,
characterizes the fixation probability as the solution of its backward equation under explicit
conditions on the size history, and states the constant-size and single-size-change cases separately.

Still missing:

- Well-posedness of the diffusion with selection for the specified size histories.
- Conditions at large times for uniqueness of the solution of the time-dependent backward equation.
- The matching condition for the fixation probability at a single size change.

## Sources

- S. P. Otto and M. C. Whitlock, "The probability of fixation in populations of changing size",
  Genetics 146 (1997), 723–733, <https://doi.org/10.1093/genetics/146.2.723>.
