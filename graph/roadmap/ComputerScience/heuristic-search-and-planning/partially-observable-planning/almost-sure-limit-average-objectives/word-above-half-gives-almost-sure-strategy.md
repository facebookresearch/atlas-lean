# A word accepted with probability above 1/2 gives a finite-memory almost-sure winning strategy

Let $\mathcal{A}$ be a probabilistic automaton and $G_{\mathcal{A}}$ its [threshold POMDP](threshold-pomdp-of-a-probabilistic-automaton.md). If some word over the alphabet of $\mathcal{A}$ is accepted by $\mathcal{A}$ with probability greater than $1/2$, then some pure finite-memory strategy is [almost-sure winning](pomdp-limit-average-objectives.md) in $G_{\mathcal{A}}$ for the objective $\mathrm{LimAvg}_{>1/2}$.

## Expansion

Pages needed: a periodic pure strategy that repeats, for the word $w = w[1] \cdots w[n]$, the block $\mathsf{d}\, w[1]\, \mathsf{d}\, w[2] \cdots \mathsf{d}\, w[n]\, \mathsf{d}\, \mathsf{h}\, \mathsf{h}$, which simulates a run of $\mathcal{A}$ on $w$ and returns to $(q_0, 1)$ at its scheduled end, so that the average rewards of the blocks are independent and identically distributed; the value of their mean, which exceeds $1/2$; the strong law of large numbers for these averages; and the passage from the ends of periods to all times.

## Depends on

- [The POMDP of a probabilistic automaton for the threshold 1/2](threshold-pomdp-of-a-probabilistic-automaton.md)
- [Almost-sure winning for limit-average objectives in POMDPs](pomdp-limit-average-objectives.md)
- [Probabilistic automata and cut-point languages](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

- [Strong law for pairwise independent variables with bounded second moments](../../../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md)

## Sources

- K. Chatterjee and M. Chmelík, *POMDPs under probabilistic semantics*, Artificial Intelligence 221 (2015), 46–72, doi:[10.1016/j.artint.2014.12.009](https://doi.org/10.1016/j.artint.2014.12.009) (not read; unverified); read in arXiv:1308.4846v1: Lemma 17, p. 24, and its proof, pp. 24–25. <https://arxiv.org/abs/1308.4846v1>
