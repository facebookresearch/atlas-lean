# Undecidability of the hybrid precision test

Consider stochastic hybrid systems with purely continuous (atomless) time-delay laws, guards given by linear comparisons of variables and constants, and positive integer slopes for all continuous variables. With the system, initial law $\mu$, measurable target $B$ and rationals $p,\epsilon$ with $\epsilon>0$ as input, it is undecidable whether the probability $r_\mu(B)$ of visiting $B$ satisfies

$$
|r_\mu(B)-p|<\epsilon.
$$

This remains undecidable for each fixed rational precision $0<\epsilon<1/2$, with $p$ still an input.

## Depends on

- [Reachability tests for a stochastic hybrid system](reachability-tests-for-a-stochastic-hybrid-system.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Atomless measure](../../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)

## Proof depends on

- [Two-counter halting as a zero-one reachability test](two-counter-halting-as-a-zero-one-reachability-test.md): the reduced instances have probabilities in $\{0,1\}$.
- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, §2.1, Definition 2.2, p. 152 (strict test with rational inputs); §3.1, Proposition 3.6 and following paragraph, p. 158 (including fixed precision).
