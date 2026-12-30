# Loss of alleles and invariance of faces in the K-allele diffusion

This research target concerns the loss of alleles in the neutral Wright–Fisher diffusion, without mutation into absent types. Use the mutation-free model of the neutral fixation and monomorphism results below.

Let $K \ge 2$ be an integer, $I = \{1,\ldots,K\}$ and $\Delta = \{y \in [0,1]^I : \sum_{i\in I} y_i = 1\}$. For $x \in \Delta$, let $X = (X_t)_{t\ge 0}$ be the continuous realization of the canonical diffusion started at $x$. It solves the martingale problem in its natural filtration for the generator

$$Lf(y) = \frac12 \sum_{i,j\in I} y_i(\delta_{ij}-y_j)\,\partial_i\partial_j f(y),$$

where $f$ is twice continuously differentiable on a neighbourhood of $\Delta$, $\partial_i$ denotes differentiation in coordinate $i$ and $\delta_{ij}$ is the Kronecker delta. For nonempty $A \subseteq I$, write $F_A = \{y \in \Delta : y_i = 0 \text{ for } i \notin A\}$ and $y_A = (y_i)_{i\in A}$.

The target is to describe how the process moves through these faces until one allele remains, including the fixation probabilities and the mean time to monomorphism.

## Depends on

- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](../../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)
- [K-allele transition kernel and canonical path measure on the simplex](../construction-of-the-neutral-wright-fisher-diffus/k-allele-transition-kernel-and-canonical-path-me.md)
- [Increment bound and continuous modification on the simplex](../construction-of-the-neutral-wright-fisher-diffus/increment-bound-and-continuous-modification-on-t.md)
- [Martingale problems](../../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [The K-allele realization solves the K-allele martingale problem](../neutral-wright-fisher-martingale-problem/k-allele-realization-solves-the-k-allele-marting.md)

## Proof depends on

- [Uniqueness in law for the K-allele martingale problem with a general bounded mutation matrix](../neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-k-allele-martingale-pr.md)
- [Dynkin's π–λ theorem](../../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Weak SDE representation of one-dimensional martingale-problem solutions](../../../../../Probability/stochastic-calculus/stochastic-differential-equations/weak-sde-representation-of-one-dimensional-marti.md)
- [Invariance of [0,1] and absorption for degenerate one-dimensional SDEs](../../../../../Probability/stochastic-calculus/stochastic-differential-equations/invariance-of-0-1-and-absorption-for-degenerate.md)
- [Absorption in finite time](../../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)
- [A neutral solution started at x is fixed with probability x](../absorption-of-the-neutral-wright-fisher-martinga/measure-real-fixation-eq.md)
- [The neutral mean absorption time solves the backward equation](generator-mean-absorption-time.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Optional stopping for right-continuous martingales](../../../../../Probability/martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Fixation probabilities in the neutral K-allele diffusion](k-allele-fixation-probabilities.md)
- [Mean time to monomorphism in the neutral K-allele diffusion](k-allele-mean-time-to-monomorphism.md)

## Expansion

Each of the following process statements needs its own page with the hypotheses checked against a source:

1. **Face invariance.** Almost surely, for every nonempty $A \subseteq I$ and all $0 \le s \le t$, if $X_s \in F_A$ then $X_t \in F_A$.
2. **Restriction to a face.** If $x \in F_A$, the process $((X_t)_A)_{t\ge 0}$ has the same law on continuous paths as the neutral mutation-free diffusion on the alleles in $A$ started at $x_A$, on the same time scale. For $|A|=1$ this is the constant path at the sole vertex.
3. **Successive loss.** For each initially present allele $i$ (that is, $x_i>0$), let $\tau_i=\inf\{t\ge 0:(X_t)_i=0\}$, with $\inf\varnothing=+\infty$. Almost surely exactly one of these times is infinite and the others are positive, finite and pairwise distinct. If $x$ is a vertex there are no losses.

## Sources

- M. Kimura, Random genetic drift in multi-allelic locus, *Evolution* 9 (1955), 419–435.
- A. Etheridge, *Some Mathematical Models from Population Genetics*, Lecture Notes in Mathematics 2012, Springer (2011), <https://doi.org/10.1007/978-3-642-16632-7>.
