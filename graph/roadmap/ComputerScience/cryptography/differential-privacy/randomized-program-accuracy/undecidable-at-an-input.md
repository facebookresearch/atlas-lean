# Undecidability of accuracy at a given input

**Proof obligation (Barthe et al., Theorem 8).** The authors state that *Accuracy-at-an-input* is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) for the general class of randomized programs. The assertion to prove is that no algorithm always halts and correctly answers the following question: for the specified input $u$ of $P_\epsilon$, does the [accuracy specification](parameterized-accuracy.md) hold for every $\epsilon\in I$ and every tolerance triple in $\eta(\epsilon,u)$?

## Expansion

Section 4 does not fix a syntax for the general programs. Give an effective presentation of the instances and a settling proof of the [two-counter reduction](counter-machine-reduction.md) at input $0$. Appendix B's printed jump to the final control state, where the program writes $1$, does not establish the required probability-one output $0$ when the simulated machine never halts.

## Depends on

- [Accuracy over an admissible region](parameterized-accuracy.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The two-counter reduction for accuracy](counter-machine-reduction.md)
- [Undecidability of halting from zero counters](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- G. Barthe, R. Chadha, P. Krogmeier, A. P. Sistla and M. Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), POPL 2021, §4, *Accuracy-at-an-input* and Theorem 8; Appendix B ([arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1)).
