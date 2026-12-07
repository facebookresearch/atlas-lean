# Barrier strategies in de Finetti's dividend problem

For a spectrally negative Lévy surplus process whose jump measure has a completely monotone density, with paths of unbounded variation or a finite jump measure, and a discount rate $q > 0$, paying out everything above the level $a^*$ maximizes the expected dividends discounted at rate $q$ and paid until ruin, among all admissible strategies; here $a^*$ is the largest point of $[0, \infty)$ at which the derivative of the $q$-scale function $W^{(q)}$, with $W^{(q)\prime}(0)$ read as its limit from the right, attains its global minimum.

## Idea

For a barrier at level $a$ the value of the dividends is $W^{(q)}(x)/W^{(q)\prime}(a)$ below the barrier, so the best barrier minimizes $W^{(q)\prime}$. Whether the best barrier is optimal among all strategies reduces, through a verification lemma for the Hamilton–Jacobi–Bellman inequality, to $W^{(q)\prime}$ being nondecreasing beyond $a^*$. A completely monotone jump density makes $W^{(q)\prime}$ strictly convex, which gives that monotonicity.

## Statements

- [Optimality of the barrier strategy for completely monotone jump densities](barrier-optimality-for-completely-monotone-jump-densities.md): the main result.
- [Value of a barrier dividend strategy](value-of-a-barrier-dividend-strategy.md): the scale-function formula for every barrier.
- [Value of a barrier strategy at its barrier](value-of-a-barrier-strategy-at-its-barrier.md): the value at the barrier.
- [Discounted local time of the reflected process up to its first passage](discounted-local-time-of-the-reflected-process-up-to-its-first-passage.md)
- [Below the barrier, the barrier value factors at the barrier](below-the-barrier-the-barrier-value-factors-at-the-barrier.md): the strong Markov reduction below the barrier.
- [Above the barrier, the excess is paid at once](above-the-barrier-the-excess-is-paid-at-once.md): the branch above the barrier.
- [Monotone scale-function derivative makes the best barrier optimal](monotone-scale-derivative-makes-the-barrier-optimal.md): the sufficient condition the main result verifies.
- [Optimal barrier level](optimal-barrier-level.md): the barrier $a^*$.
- [The optimal barrier level is finite and attained](optimal-barrier-level-is-finite-and-attained.md): $a^*$ minimizes $W^{(q)\prime}$.
- [Verification lemma for de Finetti's dividend problem](verification-lemma-for-de-finetti-s-problem.md): the HJB inequality certifies optimality.
- [The barrier value solves the generator equation below the barrier](barrier-value-solves-the-generator-equation-below-the-barrier.md): the equation below the barrier.
- [The HJB inequality above the optimal barrier suffices](hjb-inequality-above-the-optimal-barrier-suffices.md): the reduction to the region above $a^*$.
- [Sufficiently smooth functions for a spectrally negative Lévy process](sufficiently-smooth-functions.md): the smoothness used throughout.
- [Barrier strategies are admissible](barrier-strategies-are-admissible.md): every barrier strategy is admissible.
