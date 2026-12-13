# Almost-sure limit-average reward one is undecidable with unrestricted memory

Given a finite partially observable Markov decision process with a specified initial state, state observations, rational transition probabilities, and rational state-action rewards in $[0,1]$, there is no algorithm deciding whether an observation-based strategy makes the limit inferior of the running average reward **equal to one with probability one**. The strategy may randomize and may use unbounded memory; the question concerns existence of a single strategy attaining the objective, not whether a sequence of strategies can approximate it.

## Proof idea

Chatterjee and Chmelík reduce from the value-one problem of Gimbert and Oualhadj. A probabilistic finite automaton has value one when words can be accepted with probability arbitrarily close to one; a word accepted with certainty is not required. The reduction keeps the automaton's letter transitions and gives every state one common observation. A new action tests membership in the accepting set and enters a good or a bad state. A waiting action repeats that outcome without revealing it; another test restarts the automaton. Only the good state earns reward one. The proof compares words of increasing acceptance probability with a strategy for this single POMDP.

## Depends on

- [Almost-sure limit-average objectives in a POMDP](pomdp-limit-average-objectives.md)
- [Observation-based POMDP strategies with memory](pomdp-strategies-with-memory.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the value-one problem for probabilistic automata](../../../TheoryOfComputation/regular-languages/automata-and-expressions/weighted-automata-and-rational-series/value-1-problem-for-probabilistic-automata.md)
- [Proof obligations for the value-one reduction](value-one-reduction-obligations.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- K. Chatterjee and M. Chmelík, [*POMDPs under probabilistic semantics*](https://doi.org/10.1016/j.artint.2014.12.009), Artificial Intelligence 221 (2015), 46–72. [Full version, arXiv:1308.4846v1](https://arxiv.org/abs/1308.4846v1), §2 for the payoff and winning semantics; §5, Theorem 5 and the value-one reduction (Lemmas 20–21).
