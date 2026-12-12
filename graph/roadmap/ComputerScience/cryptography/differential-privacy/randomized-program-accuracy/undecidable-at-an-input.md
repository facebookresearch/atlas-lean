# Undecidability of accuracy at a given input

For the general class of randomized programs $P_\epsilon$, the problem *Accuracy-at-an-input* is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (Barthe et al., Theorem 8). Given the input $u$, the question is whether the [accuracy specification](parameterized-accuracy.md) holds at $u$ for every $\epsilon\in I$ and every tolerance triple in $\eta(\epsilon,u)$. The input is specified; the privacy budget and the admissible triples are universally quantified.

## Expansion

Section 4 states the result for general randomized programs without specifying an encoding of their texts. To formulate a decision problem on codes, give an effective presentation of the instances and establish the [two-counter reduction](counter-machine-reduction.md) with the stated behavior at input $0$.

## Depends on

- [Accuracy over an admissible region](parameterized-accuracy.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The two-counter reduction for accuracy](counter-machine-reduction.md)
- [Undecidability of halting from zero counters](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- G. Barthe, R. Chadha, P. Krogmeier, A. P. Sistla and M. Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), POPL 2021, §4, *Accuracy-at-an-input* and Theorem 8; Appendix B ([arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1)).
