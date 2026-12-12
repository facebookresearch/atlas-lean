# Proof obligations for the value-one reduction

Let $p(w)$ be the probability that a probabilistic finite automaton $P$ accepts a finite word $w$. The proof concerns the good–bad POMDP built from $P$, with reward one only in the good state. Its two directions use different properties of the acceptance probabilities.

- **From value one to a strategy.** Given $\sup_w p(w)=1$, choose words whose rejection probabilities are summable. Specify a legal sequence of tests, waits, and returns to the initial state. Show that bad trials occur only finitely often with probability one and that the waits in good trials suffice for the *liminf* over all time steps to be one, including during the simulation of the next word.
- **From a strategy to value one.** Suppose instead that some $c>0$ satisfies $p(w)\le 1-c$ for every word. Rule out probability-one payoff one, taking account of the time spent waiting in the outcome states. Justify the passage from randomized observation-based strategies to pure ones when there is no finite-memory restriction.

## Depends on

- [The good–bad POMDP for a value-one test](good-bad-value-one-pomdp.md)
- [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md)
- [Almost-sure limit-average objectives in a POMDP](pomdp-limit-average-objectives.md)
- [Observation-based POMDP strategies with memory](pomdp-strategies-with-memory.md)

## Proof depends on

- [First Borel–Cantelli lemma](../../../Probability/foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Sources

- K. Chatterjee and M. Chmelík, [*POMDPs under probabilistic semantics*](https://doi.org/10.1016/j.artint.2014.12.009), Artificial Intelligence 221 (2015), 46–72. [Full version, arXiv:1308.4846v1](https://arxiv.org/abs/1308.4846v1), §5, Lemmas 20–21; the footnote to Lemma 21 cites K. Chatterjee, L. Doyen, H. Gimbert, and T. A. Henzinger, *Randomness for Free*, MFCS 2010, 246–257, for the pure-strategy step.
