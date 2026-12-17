# The seed-bank coalescent on the natural numbers

Let $c, K \in (0, \infty)$. The [seed-bank $k$-coalescents](seed-bank-coalescent-active-dormant-lineages.md) started from the partition of
$\{1, \dots, k\}$ into singletons, all marked active, are consistent under restriction of marked partitions from $\{1, \dots, k + 1\}$ to $\{1, \dots, k\}$, and
there is a process on marked partitions of $\mathbb N$, unique in law, whose restriction to
$\{1, \dots, k\}$ is the seed-bank $k$-coalescent for every $k$: the seed-bank coalescent with seed-bank
intensity $c$ and relative seed-bank size $1/K$. Its restrictions can be chosen right-continuous with
left limits for the discrete topology on marked partitions. A single lineage passes from active to dormant
and back with positive probability in any time interval, so the marks are not monotone in time, and the
partition obtained by forgetting the marks is not Kingman's coalescent: two lineages started active have
expected time $((1 + K)/K)^2 > 1$ to their common ancestor.

## Depends on

- [Seed-bank coalescent](seed-bank-coalescent-active-dormant-lineages.md)

## Proof depends on


- [Finite-dimensional distributions of the path process](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Kolmogorov extension theorem](../../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- [Seed-bank generators commute with restriction](seed-bank-generator-restriction.md)
- [Consistency of finite seed-bank path laws](seed-bank-finite-path-consistency.md)

## Expansion

For $k\ge 2$, the generator identity records the rate check: mark changes of blocks meeting $\{1,\ldots,k\}$ and mergers of two such blocks retain their rates. A mark change of the extra singleton, or a merger of that singleton with a retained active block, leaves the restriction unchanged. The finite path-law lemma gives the marked analogue of finite-sample consistency for the Λ-coalescent. Check the boundary case $k=1$ against the two-state chain with rates $c$ from active to dormant and $cK$ from dormant to active.

Apply Kolmogorov extension to the compatible joint laws indexed by positive sample sizes and nonnegative rational times. Show that the consistent restrictions determine a marked partition of $\mathbb N$ at each rational time. For each finite sample, use the bounded total jump rate to show that almost surely there are only finitely many jumps on each bounded interval. Recover right-continuous paths with left limits in the discrete topology, verify that the versions agree under restriction at all times, and use rational-time evaluations to establish uniqueness in law for these versions.

Use the two positive switching rates to show that a single lineage can switch from active to dormant and back with positive probability in any interval of positive length, so its mark need not be monotone. For two initially active lineages, compute the mean time to merger by first-step analysis and compare it with the rate-one Kingman mean after forgetting the marks.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 3, Definitions 3.1 and 3.2 and Remark 3.3.
