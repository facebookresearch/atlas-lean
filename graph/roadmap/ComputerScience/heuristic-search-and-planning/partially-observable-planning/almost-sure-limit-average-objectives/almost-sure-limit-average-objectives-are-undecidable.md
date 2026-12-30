# Almost-sure winning for limit-average objectives in POMDPs is undecidable

Consider [POMDPs with reward functions](pomdp-limit-average-objectives.md), given with rational transition probabilities and rewards.

1. It is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether a given POMDP with a reward function has a finite-memory strategy that is almost-sure winning for $\mathrm{LimAvg}_{>1/2}$. It is also undecidable whether it has an almost-sure winning strategy for $\mathrm{LimAvg}_{>1/2}$ among all strategies.
2. It is undecidable whether a given POMDP with a reward function has an almost-sure winning strategy for $\mathrm{LimAvg}_{=1}$ among all strategies.

All three problems remain undecidable for POMDPs with a single observation and rewards in $\{0, 1\}$ that depend only on the current state.

## Expansion

Pages needed: that the maps sending a probabilistic automaton with rational transition probabilities to its [threshold POMDP](threshold-pomdp-of-a-probabilistic-automaton.md) and to its [value-1 POMDP](value-one-pomdp-of-a-probabilistic-automaton.md) are computable, as the many-one reductions to the three problems require.

## Remarks

The source's claims beyond the statement above. For finite-memory strategies and $\mathrm{LimAvg}_{=1}$ the problem is decidable, and indeed [EXPTIME-complete](finite-memory-almost-sure-limit-average-one-is-exptime-complete.md), so for this objective the problem becomes decidable when strategies are restricted to finite memory (§6, p. 30). The probabilistic winning problem, which asks for a strategy winning with probability at least a given threshold, is undecidable for POMDPs with either kind of limit-average objective (§2, p. 6).

## Depends on

- [Almost-sure winning for limit-average objectives in POMDPs](pomdp-limit-average-objectives.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The POMDP of a probabilistic automaton for the threshold 1/2](threshold-pomdp-of-a-probabilistic-automaton.md)
- [A word accepted with probability above 1/2 gives a finite-memory almost-sure winning strategy](word-above-half-gives-almost-sure-strategy.md)
- [Almost-sure winning in the threshold POMDP gives a word accepted with probability above 1/2](almost-sure-strategy-gives-word-above-half.md)
- [The emptiness problem for probabilistic automata is undecidable](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/undecidability-of-emptiness-for-probabilistic-automata.md)
- [The POMDP of a probabilistic automaton for the value-1 problem](value-one-pomdp-of-a-probabilistic-automaton.md)
- [Value 1 gives an almost-sure winning strategy for limit-average reward 1](value-one-gives-almost-sure-limit-average-one.md)
- [An almost-sure winning strategy for limit-average reward 1 gives value 1](almost-sure-limit-average-one-gives-value-one.md)
- [The value-1 problem for probabilistic automata is undecidable](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/value-1-problem-for-probabilistic-automata.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): the two reductions carry undecidability over to the three problems

## Sources

- K. Chatterjee and M. Chmelík, *POMDPs under probabilistic semantics*, Artificial Intelligence 221 (2015), 46–72, doi:[10.1016/j.artint.2014.12.009](https://doi.org/10.1016/j.artint.2014.12.009) (not read; unverified); read in arXiv:1308.4846v1: Theorem 4, p. 27, obtained in §4 from Lemmas 17, 18 and 19 and the undecidability of the strict emptiness problem at the threshold $1/2$, credited there to Paz, p. 23; Theorem 5, p. 30, obtained in §5 from Lemmas 20 and 21 and the undecidability of the value 1 problem, credited there to Gimbert and Oualhadj, p. 27; the single observation and the Boolean rewards on states of both reductions, pp. 24 and 28; the comparison with finite-memory strategies, §6, p. 30; probabilistic winning, §2, p. 6. <https://arxiv.org/abs/1308.4846v1>
