# Decisiveness under cycle resets

For every cycle-reset stochastic hybrid system and every measurable target $B$, the system is decisive for $B$: for every initial probability law $\mu$ the run almost surely visits $B$ or visits its avoid-set $\widetilde B$. In path notation,

$$
P_\mu(F B\cup F\widetilde B)=1.
$$

## Depends on

- [Strong resets on simple cycles](strong-resets-on-simple-cycles.md)
- [Reachability tests for a stochastic hybrid system](reachability-tests-for-a-stochastic-hybrid-system.md)
- [Avoid-set of a hybrid target](avoid-set-of-a-hybrid-target.md)

## Proof depends on

- [Lévy's upward theorem](../../../../../Probability/martingales/levy-s-upward-theorem/levy-upward-theorem.md): include the selected edge in the history before revealing the next valuation.
- [A probability law at every input](../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md): the conditional law of the run after the selected strong-reset edge.

## Expansion

Record recurrence of strong-reset edges. Condition on the actual edge just before its reset draw. Bound the probability of eventually visiting $B$ or $\widetilde B$ from each of the finitely many fixed post-reset laws, not from arbitrary distributions on the union of their supports. Relate these conditional probabilities to the limit for the increasing histories. No uniform finite hitting horizon is assumed.

## Related topics

- [An attractor criterion for decisiveness](an-attractor-criterion-for-decisiveness.md): the state-set condition quantifies over all starting laws on the indicated set.

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, §2.1, Definition 2.5, p. 153 (decisiveness); §2.2, Proposition 2.8, p. 154 (criterion); §3.2, Proposition 3.9 and following discussion, p. 159.
- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2009.13152v2), full version of 10 January 2022, Proposition 4, p. 7, and Proposition 11 with proof, p. 14 (conditioning at recurrent transitions and the finite family of reset laws).
