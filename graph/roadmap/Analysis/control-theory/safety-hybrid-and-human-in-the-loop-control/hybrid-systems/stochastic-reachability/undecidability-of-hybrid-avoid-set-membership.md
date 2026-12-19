# Undecidability of hybrid avoid-set membership

Consider stochastic hybrid systems with purely continuous (atomless) time-delay laws, guards given by linear comparisons of variables and constants, and positive integer slopes for all continuous variables. Given finite descriptions of such a system, a measurable target $B$ and a state $s$, it is undecidable whether $s\in\widetilde B$, the avoid-set of $B$. The input convention must allow the reduction instances, with a target location and a rational starting valuation.

## Depends on

- [Mixed steps of a stochastic hybrid system](mixed-steps-of-a-stochastic-hybrid-system.md)
- [Avoid-set of a hybrid target](avoid-set-of-a-hybrid-target.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Atomless measure](../../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)

## Proof depends on

- [Two-counter halting as a zero-one reachability test](two-counter-halting-as-a-zero-one-reachability-test.md): use the initial state of the simulation, not an arbitrary mixture of starting states.
- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, §3.1, conclusion following Proposition 3.6, p. 158.
- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2009.13152v2), full version of 10 January 2022, §3, discussion after Proposition 10, p. 12; Appendix C, proof of Lemma 21, pp. 28–30 (initialization).
