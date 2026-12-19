# Two-counter halting as a zero-one reachability test

Consider a deterministic program with two natural-number counters, starting at instruction zero with both counters zero. Instructions increment or decrement one counter and jump, branch on whether a counter is zero, or halt at the designated last instruction. A decrement at zero leaves the value zero.

The halting problem for these programs reduces effectively to almost-sure reachability. Given the program, the reduction produces a stochastic hybrid system, a measurable target $B$ and an initial law $\mu$. All delay laws are purely continuous (atomless), the guards are linear comparisons of variables and constants, and the variables evolve with positive integer slopes. The probability $r_\mu(B)$ is one if the program halts and zero if it runs forever.

## Depends on

- [Reachability tests for a stochastic hybrid system](reachability-tests-for-a-stochastic-hybrid-system.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md): the instruction convention here separates a zero test from a decrement.
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md): effectivity concerns finite descriptions.
- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)

## Proof depends on

None.

## Expansion

Specify the finite encoding of instructions and hybrid data. Separate the counter representation in (C.1), the instruction blocks in Figures C.4–C.6 and preservation on finite run prefixes. Check non-blocking and the delay laws also at valuations outside the encoding. Finish by relating visits to the halt location to termination.

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, §3.1, reduction immediately before Proposition 3.6 and the zero-one property immediately after it, p. 158. The authors credit the inspiration for their construction to Henzinger and Raskin, reference [25] there.
- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2009.13152v2), full version of 10 January 2022, Appendix C, Definition 17 and Lemma 21, pp. 28–30 (instruction convention and detailed construction).
