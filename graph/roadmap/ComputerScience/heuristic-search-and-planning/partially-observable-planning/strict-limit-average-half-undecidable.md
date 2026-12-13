# Almost-sure limit-average reward above one half is undecidable

Consider a finite partially observable Markov decision process given by its initial state, state observations, rational transition probabilities, and rational state-action rewards in $[0,1]$. Fix either of two classes of observation-based controllers: those with finite memory of arbitrary size, or those with no finite-memory restriction. Randomized choices are allowed in both classes.

For **each** choice of class, no algorithm decides on all such inputs whether some controller in that class makes the limit inferior of the running average reward **strictly greater than** $1/2$ with probability one. The probability and the average play different roles: it is not enough that the expectation of the payoff exceed $1/2$.

## Proof idea

Chatterjee and Chmelík reduce from strict emptiness for a probabilistic finite automaton, the problem of whether *some finite word* is accepted with probability greater than $1/2$ (attributed to Paz). Their POMDP gives every state the same observation and uses Boolean rewards. Paired states alternate rewards $1$ and $0$ while simulating a word; an acceptance test pays according to the outcome and allows the controller to start another trial. The reduction relates a strict-cut-point word to a pure finite-memory winner, and conversely an arbitrary randomized winner to such a word.

## Depends on

- [Almost-sure limit-average objectives in a POMDP](pomdp-limit-average-objectives.md)
- [Observation-based POMDP strategies with memory](pomdp-strategies-with-memory.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of strict emptiness for probabilistic automata](../../../TheoryOfComputation/regular-languages/automata-and-expressions/weighted-automata-and-rational-series/emptiness-problem-for-probabilistic-automata.md)
- [Proof obligations for the strict cut-point reduction](strict-cut-point-reduction-obligations.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Related results

- [The probability-one objective of limit-average reward equal to one](unrestricted-limit-average-one-undecidable.md) uses a different reduction and distinguishes finite from unrestricted memory.

## Sources

- K. Chatterjee and M. Chmelík, [*POMDPs under probabilistic semantics*](https://doi.org/10.1016/j.artint.2014.12.009), Artificial Intelligence 221 (2015), 46–72. [Full version, arXiv:1308.4846v1](https://arxiv.org/abs/1308.4846v1), §2 for the payoff and winning semantics; §4, Theorem 4 for the two memory classes and the fixed strict threshold, following Lemmas 17–19.
