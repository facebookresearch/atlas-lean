# UCB(δ)

UCB$(\delta)$ plays in each round an arm whose index, the empirical mean of its rewards plus an exploration bonus, is
largest. For $1$-subgaussian rewards and $\delta = 1/n^2$, it plays each suboptimal arm a logarithmic number of times in
expectation, which bounds its regret.
Robust UCB (Bubeck, Cesa-Bianchi and Lugosi) is a variant that replaces the empirical mean by a mean estimator with a
robust confidence bound, for heavy-tailed rewards.

- [Arm chosen by UCB(δ)](ucb-arm.md)
- [The arm chosen by UCB(δ) is measurable](measurable-ucb-arm.md)
- [The policy UCB(δ)](ucb-policy.md)
- [Pull-count bound for UCB(δ)](pull-count-bound-for-ucb.md)
- [Regret bound for UCB](regret-bound-for-ucb.md)
- [Gap-free regret bound for UCB](gap-free-regret-bound-for-ucb.md)
- [Robust confidence bound for a mean estimator](robust-confidence-bound-for-a-mean-estimator.md)
- [The Robust UCB policy](robust-ucb.md)
- [Regret of Robust UCB](robust-ucb-regret.md)
