# Undecidability of accuracy at all inputs

For the general class of randomized programs $P_\epsilon$, the problem *Accuracy-at-all-inputs* is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (Barthe et al., Theorem 8). The question is whether, for every input $u\in\mathcal U$, the [accuracy specification](parameterized-accuracy.md) holds for every $\epsilon\in I$ and every tolerance triple in $\eta(\epsilon,u)$. The admissible triples are chosen for that budget and that input, not once for all inputs.

## Expansion

Give an effective presentation of the general instances and establish the [two-counter reduction](counter-machine-reduction.md) for the universally quantified question. Appendix B describes the construction for the given-input question: its inputs are $0$ and $1$, and on input $1$ it returns $1$ deterministically. The reduction must justify the behavior at both inputs of its instances; undecidability of a question at a given input is not itself a proof about all inputs.

## Depends on

- [Accuracy over an admissible region](parameterized-accuracy.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The two-counter reduction for accuracy](counter-machine-reduction.md)
- [Undecidability of halting from zero counters](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- G. Barthe, R. Chadha, P. Krogmeier, A. P. Sistla and M. Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), POPL 2021, §4, *Accuracy-at-all-inputs* and Theorem 8; Appendix B, behavior on the two inputs ([arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1)).
