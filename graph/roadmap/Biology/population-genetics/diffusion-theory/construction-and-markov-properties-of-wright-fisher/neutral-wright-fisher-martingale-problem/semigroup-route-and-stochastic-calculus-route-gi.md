# The semigroup route and the stochastic-calculus route give the same neutral Wright–Fisher diffusion

Consider the neutral Wright–Fisher diffusion without mutation or selection. Every weak solution of the stochastic differential equation

$$dX_t = \sqrt{X_t (1 - X_t)}\, dW_t, \qquad X_0 = x \in [0, 1],$$

has the law of the [continuous realization constructed from the transition semigroup](../construction-of-the-neutral-wright-fisher-diffus/continuous-realization-2.md) started at $x$. Indeed, a [weak solution of the SDE solves the Wright–Fisher martingale problem](weak-solutions-of-the-wright-fisher-sde-solve-th.md), and the neutral martingale problem is [unique in law](uniqueness-in-law-for-the-neutral-martingale-pro.md). Consequently every law-level statement proved for the semigroup realization, such as the [Kimura–Ohta mean absorption time](../wright-fisher-diffusion/mean-absorption-time.md), holds for every weak solution of the SDE.

## Depends on

- [Weak solution of a scalar Itô equation](../../../../../Probability/stochastic-calculus/stochastic-differential-equations/weak-solution-of-a-scalar-ito-equation.md)
- [Canonical path measure of the raw Wright–Fisher process](../construction-of-the-neutral-wright-fisher-diffus/raw-measure.md)
- [Continuous modification selected by Kolmogorov's theorem](../construction-of-the-neutral-wright-fisher-diffus/continuous-realization-2.md)
- [Continuous modified Wright–Fisher process](../construction-of-the-neutral-wright-fisher-diffus/modified-process.md)
- [Equality in distribution on possibly different measure spaces](../../../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Absorption time of a frequency path](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Kimura–Ohta mean absorption time of a neutral allele](../wright-fisher-diffusion/mean-absorption-time.md)

## Proof depends on

- [Weak solutions of the Wright–Fisher SDE solve the Wright–Fisher martingale problem](weak-solutions-of-the-wright-fisher-sde-solve-th.md)
- [Zero-mutation case of the selection–mutation martingale problem](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
- [The neutral Wright–Fisher realization solves the martingale problem for $C^2(\mathbb R)$ tests](is-wright-fisher-solution-zero-modified.md)
- [Uniqueness in law for the neutral Wright–Fisher martingale problem](uniqueness-in-law-for-the-neutral-martingale-pro.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Absorption in finite time](../../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)
- [Kimura–Ohta mean absorption time, process form](../../fixation-and-absorption-in-the-wright-fisher-dif/integral-absorption-time.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapters 5 and 10, <https://doi.org/10.1002/9780470316658>
- A. Etheridge, *Some Mathematical Models from Population Genetics*, École d'Été de Probabilités de Saint-Flour XXXIX-2009, Lecture Notes in Mathematics 2012, Springer, 2011, <https://link.springer.com/book/10.1007/978-3-642-16632-7> (background)
