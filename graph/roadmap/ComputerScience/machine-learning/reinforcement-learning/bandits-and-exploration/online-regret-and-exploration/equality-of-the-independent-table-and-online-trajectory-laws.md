# Equality of the independent-table and online trajectory laws

Consider a finite [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)
with nonempty state and action sets $S$ and $A$. For each $(s,a)$ specify a joint
probability law $\nu_{s,a}$ on $[0,1]\times S$ with the Borel and discrete
$\sigma$-algebras, respectively.
Its reward mean and next-state marginal give the reward and transition probabilities
of the MDP. The reward and next state need not be independent.

Start at a fixed state $s_1$ and draw a random seed $U$ before play. At each step
$t\ge 1$ the policy chooses $a_t$ measurably from $U$ and the history of states,
actions and rewards through the current state $s_t$. Compare two runs with the same
starting state, seed law and policy:

- In the online run, given $U$, the history and the current pair $(s_t,a_t)$,
  the outcome $(r_t,s_{t+1})$ has conditional law $\nu_{s_t,a_t}$.
- In the table run, draw mutually independent entries $Y_i^{s,a}$ of law $\nu_{s,a}$,
  $i\ge 1$, independently of $U$. On the $i$-th visit to $(s,a)$ use $Y_i^{s,a}$
  as the reward and next state together.

The two runs give the same law to the entire trajectory
$(s_1,a_1,r_1,s_2,a_2,r_2,\ldots)$. In the table run, if $(s,a)$ has been visited
$N$ times before step $t$, the outcomes at those visits in order are exactly
$Y_1^{s,a},\ldots,Y_N^{s,a}$, the empty prefix when $N=0$.

The visit count is random. Conditional on $N=n$, the first $n$ entries need not
have the product law of $n$ independent draws from $\nu_{s,a}$.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Conditional law specified by the joint measure](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-law-by-joint-measure.md)

## Proof depends on

- [The unused outcome at an adaptive visit](the-unused-outcome-at-an-adaptive-visit.md)
- [Measurable cylinders form a π-system](../../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-form-a-pi-system.md) and [generate the product σ-algebra](../../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-generate-the-product-sigma-algebra.md)
- [Dynkin's π–λ theorem](../../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Expansion

Separate the equality of finite history laws, including the seed, from the
passage to infinite trajectories. Distinguish reading a prefix from conditioning
on its length.

## Related topics

- [Reward-stack model of a stochastic bandit](../multi-armed-bandits/reward-stack-model-of-a-stochastic-bandit.md): the one-state case
- [Equality in law of the reward-stack and canonical bandit models](../multi-armed-bandits/equality-in-law-of-the-reward-stack-and-canonical-bandit-models.md)

## Sources

- ATLAS, [Regret against the optimal average reward](regret-against-optimal-average-reward.md), for the learning algorithm in an unknown MDP only (not read; unverified). The statement is derived here.
