# UCB-V and KL-UCB

Two index policies for stochastic bandits with bounded rewards. UCB-V adds to the empirical mean of each arm an exploration
bonus built from its empirical variance. kl-UCB takes as the index of each arm the largest mean whose Bernoulli
Kullback–Leibler divergence from the arm's empirical mean is at most an exploration rate divided by the arm's pull count.

- [UCB-V](ucb-v.md)
- [Regret bound for UCB-V](regret-bound-for-ucb-v.md)
- [kl-UCB for bounded rewards](kl-ucb-for-bounded-rewards.md)
- [Generic KL-UCB policy](generic-kl-ucb.md)
- [KL-UCB comparison set](kl-ucb-comparison-set.md)
- [Two-sum bound for generic KL-UCB](two-sum-bound-for-kl-ucb.md)
- [Strict lower deviation under predictable sampling](strict-lower-deviation-for-predictable-sampling.md)
- [Pull-count bound for kl-UCB with bounded rewards](pull-count-bound-for-kl-ucb-with-bounded-rewards.md)
