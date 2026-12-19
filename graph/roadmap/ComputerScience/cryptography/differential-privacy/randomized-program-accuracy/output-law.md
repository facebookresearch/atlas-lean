# Output law of a randomized program

In the distribution semantics, a randomized function with input set $\mathcal U$ and output [measurable space](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md) $\mathcal V$ assigns a [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal V$ to each $u\in\mathcal U$. Let $\llbracket P\rrbracket$ be this family of measures for the program $P$. For a measurable set $S\subseteq\mathcal V$, its output-event probability is $\Pr(P(u)\in S)=\llbracket P\rrbracket(u)(S)$. For a measurable singleton $\{v\}$, this is written $\Pr(P(u)=v)$.

## Depends on

- [Measurable space](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

## Sources

- G. Barthe, R. Chadha, P. Krogmeier, A. P. Sistla and M. Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), POPL 2021, §2, notation preceding Definition 1 ([arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1)).
