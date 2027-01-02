# UCB-V and KL-UCB

Two index policies for stochastic bandits with bounded rewards. UCB-V adds to the empirical mean of each arm an exploration
bonus built from its empirical variance. kl-UCB takes as the index of each arm the largest mean whose Bernoulli
Kullback–Leibler divergence from the arm's empirical mean is at most an exploration rate divided by the arm's pull count.

- [UCB-V](ucb-v.md)
- [Regret bound for UCB-V](regret-bound-for-ucb-v.md)
- [kl-UCB for bounded rewards](kl-ucb-for-bounded-rewards.md)
- [Pull-count bound for kl-UCB with bounded rewards](pull-count-bound-for-kl-ucb-with-bounded-rewards.md)
- [Pull-count decomposition for bounded-reward kl-UCB](kl-ucb-pull-count-decomposition.md) — separates optimal-index underestimation from fixed-sample events for the selected arm.
- [Binary relative entropy lower deviation at a random sample count](bernoulli-kl-lower-deviation-at-random-count.md) — controls the lower tail of a bounded empirical mean at a data-dependent sample size.
- [Sum of optimal-arm index underestimation probabilities](kl-ucb-optimal-index-underestimation-sum.md) — bounds the round-indexed remainder by a logarithm of a logarithm.
- [Fixed-sample remainder for a suboptimal kl-UCB arm](kl-ucb-suboptimal-arm-remainder.md) — bounds the remaining empirical-mean events after the divergence cutoff.
