# PAC exploration and generative planning

Sample-efficient exploration in unknown MDPs (explicit and implicit explore-or-exploit, R-max, the PAC-MDP framework) and minimax sample complexity of planning with a generative model (variance techniques, absorbing-state decoupling, upper and lower bounds). The planning pages define the empirical MDP built from generative-model samples where they use it, and write $P^\pi$ for the transition matrix of a stationary policy on state-action pairs and $\mathrm{Var}_P(V)$ for one-step variances, each stating the notation it uses.

## Explore or exploit

- [Epsilon-return mixing time](epsilon-return-mixing-time.md)
- [Epsilon-horizon time truncation](epsilon-horizon-time-truncation.md)
- [Induced MDP on a set of states](known-state-mdp.md)
- [Explore or Exploit Lemma](explore-or-exploit-lemma.md)
- [Explicit Explore or Exploit algorithm](explicit-explore-or-exploit-algorithm.md)
- [Performance guarantees of the E3 algorithm](e3-polynomial-time-near-optimality/README.md)
- [Fixed-sum stochastic game](fixed-sum-stochastic-game.md)
- [General-sum stochastic game](general-sum-stochastic-game.md)
- [Finite-horizon maximin policies in stochastic games](finite-horizon-maximin-policies.md)
- [Induced game of unknown entries](induced-game-of-unknown-entries.md)
- [A stochastic game and its induced game agree until an unknown entry is played](induced-game-agrees-until-an-unknown-entry.md)
- [R-max algorithm](r-max-optimistic-model-algorithm.md)
- [Simulation lemma for T-step average returns](simulation-lemma-for-t-step-average-returns.md)
- [Implicit Explore or Exploit Lemma](implicit-explore-or-exploit-lemma.md)
- [R-max attains near-optimal average reward in polynomial time](r-max-polynomial-time-near-optimality.md)

## PAC-MDP analysis

- [Sample complexity of exploration](sample-complexity-of-exploration.md)
- [PAC-MDP theorem for optimistic greedy algorithms](pac-mdp-theorem-for-optimistic-algorithms.md)
- [Error of in-place value iteration and of its greedy policy](in-place-value-iteration-and-its-greedy-policy.md)
- [Known state-action MDPs are optimistic](known-state-action-mdps-are-optimistic.md)
- [Values in an empirical known state-action MDP](values-in-an-empirical-known-state-action-mdp.md)
- [Discounted R-max](discounted-r-max/README.md)
- [Sample complexity of exploration of R-max](r-max-sample-complexity-of-exploration.md)

## Planning with a generative model

- [Planning with a generative model](planning-with-a-generative-model/README.md)

## Related topics

- [Generative-model sample bound (restricted, non-minimax)](../generative-model-sample-bound.md)
- [Simulation lemma](../../../simulation-lemma/README.md)
- [Value iteration](../../../../../heuristic-search-and-planning/value-iteration/README.md)
