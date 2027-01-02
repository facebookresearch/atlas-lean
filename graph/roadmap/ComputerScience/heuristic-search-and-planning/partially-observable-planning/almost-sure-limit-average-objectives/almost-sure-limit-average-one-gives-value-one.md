# An almost-sure winning strategy for limit-average reward 1 gives value 1

Let $\mathcal{A}$ be a probabilistic automaton and $G'_{\mathcal{A}}$ its [value-1 POMDP](value-one-pomdp-of-a-probabilistic-automaton.md). If some strategy, possibly randomized and with infinite memory, is [almost-sure winning](pomdp-limit-average-objectives.md) in $G'_{\mathcal{A}}$ for the objective $\mathrm{LimAvg}_{=1}$, then $\mathcal{A}$ has value $1$: for every $\varepsilon > 0$ some word is accepted by $\mathcal{A}$ with probability at least $1 - \varepsilon$.

## Expansion

Pages needed: the reduction from randomized to pure strategies in POMDPs; the form of the sequences of actions that avoid $\mathit{lose}$: complete blocks $w_i\, \mathsf{d}\, \mathsf{h}^{n_i}\, \mathsf{d}$, each simulating a run of $\mathcal{A}$ on a word $w_i$, possibly followed by an infinite final segment, which is either an infinite sequence of letters or a word $w_k$ followed by $\mathsf{d}$ and by $\mathsf{h}$ forever, staying in $\mathit{good}$ or in $\mathit{bad}$; and the bound on the expected limit-average reward by Fatou's lemma, for sequences with and without a final segment, when every word is accepted with probability at most $1 - c$ for some $c > 0$.

## Depends on

- [The POMDP of a probabilistic automaton for the value-1 problem](value-one-pomdp-of-a-probabilistic-automaton.md)
- [Almost-sure winning for limit-average objectives in POMDPs](pomdp-limit-average-objectives.md)
- [Probabilistic automata and cut-point languages](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): for the bound on the expected limit-average reward

## Sources

- K. Chatterjee and M. Chmelík, *POMDPs under probabilistic semantics*, Artificial Intelligence 221 (2015), 46–72, doi:[10.1016/j.artint.2014.12.009](https://doi.org/10.1016/j.artint.2014.12.009) (not read; unverified); read in arXiv:1308.4846v1: Lemma 21, p. 29, and its proof, pp. 29–30, with footnote 1, p. 29, on pure strategies in POMDPs, which credits a formal proof to Chatterjee, Doyen, Gimbert and Henzinger. <https://arxiv.org/abs/1308.4846v1>
