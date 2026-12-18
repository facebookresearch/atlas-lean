# Markov decision processes

## Discounted policy returns

These identities use deterministic policies and costs fixed by the state and action. To express costs as negative rewards, negate both the stage costs and the terminal cost; the values then change sign. A policy that randomizes from the full history needs its own action law, and a random reward coupled to the next state needs their joint law.

- [Expected discounted cost of a stationary policy](stationary-policy-expected-cost.md)
- [Policy chain with a remaining-time coordinate](remaining-time-policy-chain.md)
- [Expected cost of a policy with a terminal cost](terminal-policy-expected-cost.md)

## Average rewards

- [Finite-horizon expected mean reward](mean-reward.md)
- [Upper gain as limsup of expected means](upper-gain.md)
- [Optimal gain over states and history-dependent policies](optimal-gain.md)
- [Sign-dual model with negated rewards](neg-mdp.md)
- [The sign dual preserves stochasticity](neg-mdp-stochastic.md)
- [Finite history laws agree under reward negation](history-law-reward-indep.md)
- [Expected stage reward changes sign under the dual](expected-reward-neg.md)
- [Expected finite-horizon means are uniformly bounded](mean-reward-bounded.md)
- [Average-reward Bellman optimality equation](is-acoe.md)
- [Stationary selector attaining the undiscounted one-step maximum](is-greedy-selector.md)
- [Average-reward optimality from a Bellman solution](average-reward-verification.md)
- [Single-state hard family for reward-free exploration](reward-free-single-state-instance.md)
- [Binary-tree embedding for reward-free exploration](reward-free-binary-tree-embedding.md)
- [Shortening a finite Markov chain prefix without lowering its probability](markov-prefix-loop-deletion.md)
- [Fourfold observation-window bound for finite Markov chain occupancy](fourfold-markov-occupancy-bound.md)
