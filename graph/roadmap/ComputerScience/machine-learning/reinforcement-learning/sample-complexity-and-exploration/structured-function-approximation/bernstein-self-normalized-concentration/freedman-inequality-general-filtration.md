# Freedman's inequality for real-valued martingale differences on a general filtered probability space

Let $n\ge1$, let $(\mathcal G_i)_{1\le i\le n+1}$ be a filtration on a probability space, and let $\ell_i$ be a real-valued $\mathcal G_{i+1}$-measurable random variable for each $1\le i\le n$. Fix $M,v>0$ and suppose that, almost surely,

$$
\mathbb E[\ell_i\mid\mathcal G_i]=0
\quad\text{and}\quad |\ell_i|\le M
\qquad(1\le i\le n),
\qquad \sum_{i=1}^n\mathbb E[\ell_i^2\mid\mathcal G_i]\le v.
$$

Then for every $\delta\in(0,1)$, with probability at least $1-\delta$,

$$
\sum_{i=1}^n\ell_i
\le \sqrt{2v\log(1/\delta)}+\frac{2}{3}M\log(1/\delta).
$$

## Remarks

Zhou, Gu and Szepesvári's Lemma 11 prints $\mathbb E[x_i^2\mid\mathcal G_i]$ while taking $x_i$ to be $\mathcal G_i$-measurable. After shifting the filtration index, the predictable reading used in their applications is the statement above: $\ell_i$ is measurable at the next σ-field, while both its centering and conditional second moment are taken with respect to the current σ-field.

## Depends on

- [Filtrations and stopping times](../../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales, submartingales and supermartingales](../../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

None.

## Sources

- D. A. Freedman, "On Tail Probabilities for Martingales", *The Annals of Probability* 3(1), 1975, 100–118.
- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory*, PMLR 134 (2021), 4532–4576, Appendix B.1, Lemma 11 and its uses in Lemmas 13–14. [Published paper](https://proceedings.mlr.press/v134/zhou21a.html).
