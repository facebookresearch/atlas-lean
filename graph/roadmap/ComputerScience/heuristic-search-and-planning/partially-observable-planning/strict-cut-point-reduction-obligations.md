# Proof obligations for the strict cut-point reduction

For a probabilistic finite automaton $P$, let $p(w)$ be its probability of accepting a finite word $w$. Consider the single-observation paired-state POMDP constructed from $P$. The reduction asks how to pass between a word with $p(w)>1/2$ and an observation-based strategy whose pathwise limit-average reward is strictly above $1/2$ with probability one.

The forward direction needs a **pure finite-memory** witness: specify the legal actions simulating the word, testing acceptance and restarting, and verify the long-run reward over all time steps, not just at the ends of the repeated trials. For the converse, distinguish extracting a word from an ultimately periodic pure strategy from treating a **randomized strategy with no memory bound**. The latter step must control the time average even when the simulated words have different lengths. The finite-memory restriction is on the controller, not on the length of an input word.

## Depends on

- [The paired-state POMDP for a strict cut-point](paired-state-cut-point-pomdp.md)
- [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md)
- [Almost-sure limit-average objectives in a POMDP](pomdp-limit-average-objectives.md)
- [Observation-based POMDP strategies with memory](pomdp-strategies-with-memory.md)

## Proof depends on

- [Strong law of large numbers for i.i.d. trials](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Sources

- K. Chatterjee and M. Chmelík, [*POMDPs under probabilistic semantics*](https://doi.org/10.1016/j.artint.2014.12.009), Artificial Intelligence 221 (2015), 46–72. [Full version, arXiv:1308.4846v1](https://arxiv.org/abs/1308.4846v1), §4, Lemmas 17 (repeated trials), 18 (pure finite memory), and 19 (randomized strategies).
