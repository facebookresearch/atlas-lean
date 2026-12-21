# Location reachability is undecidable for discrete guarded METAs

No multi-stack Turing machine decides location reachability on all inputs consisting of a discrete guarded multi-energy timed automaton with two energy variables and one clock and a target location. The question is whether some run visits the target.

This remains undecidable when the sole clock $x$ has invariant $x=0$ at every location, that is, for the predicate $Z$ on binary natural-number inputs. In each problem malformed records and those outside its class count as no-instances.

## Depends on

- [Discrete guarded multi-energy timed automata](discrete-guarded-metas.md)
- [Runs and location reachability in discrete guarded METAs](runs-of-discrete-guarded-metas.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Étienne André and Lydia Bakiri, *Opacity problems in multi-energy timed automata*, [extended author version of the SAC 2026 paper](https://arxiv.org/pdf/2512.04950v1) (arXiv:2512.04950v1, 2025), §5, proof sketch of Proposition 2, p. 6 (the statement, with the clock always zero, for the guarded class), §§E.1.1–E.1.2, pp. 16–17 (two-counter halting, Lemma 1 and the zero-time case of Corollary 1), and Figure 15, p. 18.
- Étienne André and Lydia Bakiri, *Opacity problems in multi-energy timed automata*, [Proceedings of the 41st ACM/SIGAPP Symposium on Applied Computing](https://doi.org/10.1145/3748522.3779881), SAC 2026, pp. 317–324 (not read; unverified).
