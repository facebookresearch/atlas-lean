# Almost-sure winning in the threshold POMDP gives a word accepted with probability above 1/2

Let $\mathcal{A}$ be a probabilistic automaton and $G_{\mathcal{A}}$ its [threshold POMDP](threshold-pomdp-of-a-probabilistic-automaton.md). If some strategy, possibly randomized and with infinite memory, is [almost-sure winning](pomdp-limit-average-objectives.md) in $G_{\mathcal{A}}$ for the objective $\mathrm{LimAvg}_{>1/2}$, then some word is accepted by $\mathcal{A}$ with probability greater than $1/2$.

## Expansion

Pages needed: the reduction of strategies on a POMDP with one observation to probability distributions on sequences of actions; the decomposition of each sequence of actions that avoids $\mathit{lose}$ into complete blocks, each simulating a run of $\mathcal{A}$ on a word and ending in the initial state, possibly followed by an infinite final segment that keeps simulating letters and never plays $\mathsf{h}$, on which the limit-average reward is $1/2$, so that an almost-sure winning strategy completes infinitely many blocks with probability $1$; the expected reward of a block; the bound on the limit-average reward of an ultimately periodic sequence of blocks by the strong law of large numbers, the source's Lemma 18; and the bound for randomized strategies, the source's Lemma 19.

## Depends on

- [The POMDP of a probabilistic automaton for the threshold 1/2](threshold-pomdp-of-a-probabilistic-automaton.md)
- [Almost-sure winning for limit-average objectives in POMDPs](pomdp-limit-average-objectives.md)
- [Probabilistic automata and cut-point languages](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

- [Strong law for pairwise independent variables with bounded second moments](../../../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): for the bound on randomized strategies, the source's Lemma 19

## Sources

- K. Chatterjee and M. Chmelík, *POMDPs under probabilistic semantics*, Artificial Intelligence 221 (2015), 46–72, doi:[10.1016/j.artint.2014.12.009](https://doi.org/10.1016/j.artint.2014.12.009) (not read; unverified); read in arXiv:1308.4846v1: Lemma 18 and its proof, p. 26, for pure finite-memory strategies, and Lemma 19 and its proof, pp. 26–27, for randomized strategies with possibly infinite memory. <https://arxiv.org/abs/1308.4846v1>
