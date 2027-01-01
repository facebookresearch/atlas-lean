# Value 1 gives an almost-sure winning strategy for limit-average reward 1

Let $\mathcal{A}$ be a probabilistic automaton of value $1$, that is, whose words are accepted with probabilities arbitrarily close to $1$, and let $G'_{\mathcal{A}}$ be its [value-1 POMDP](value-one-pomdp-of-a-probabilistic-automaton.md). Then some strategy with infinite memory is [almost-sure winning](pomdp-limit-average-objectives.md) in $G'_{\mathcal{A}}$ for the objective $\mathrm{LimAvg}_{=1}$.

## Expansion

Pages needed: a strategy that plays in turn words $w_i$ accepted with probability at least $1 - 2^{-(i+1)}$ and runs of $\mathsf{h}$ of suitably large lengths $n_i$ in $\mathit{good}$ or $\mathit{bad}$; the almost-sure finiteness of the number of words that lead to $\mathit{bad}$, by the first Borel–Cantelli lemma; and the bound on the averages once no word leads to $\mathit{bad}$ any more.

## Depends on

- [The POMDP of a probabilistic automaton for the value-1 problem](value-one-pomdp-of-a-probabilistic-automaton.md)
- [Almost-sure winning for limit-average objectives in POMDPs](pomdp-limit-average-objectives.md)
- [Probabilistic automata and cut-point languages](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Sources

- K. Chatterjee and M. Chmelík, *POMDPs under probabilistic semantics*, Artificial Intelligence 221 (2015), 46–72, doi:[10.1016/j.artint.2014.12.009](https://doi.org/10.1016/j.artint.2014.12.009) (not read; unverified); read in arXiv:1308.4846v1: §5, the value 1 problem, p. 27, and Lemma 20, p. 28, with its proof, pp. 28–29. <https://arxiv.org/abs/1308.4846v1>
