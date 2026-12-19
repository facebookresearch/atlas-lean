# Undecidability of Q-machine halting

No algorithm decides, from the finite description of a Q-machine with an initial addition state, whether it has a run from that state with the empty Q-store to a final state with every entry accessed.

## Depends on

- [Halting runs of Q-machines](q-machine-halting.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Access to every entry forces first-in, first-out behavior](complete-access.md)
- [Tag systems emulate Turing machines](../../../../../TheoryOfComputation/equivalence-of-models/tag-systems/tag-systems-emulate-turing-machines.md)

## Sources

- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), Section 6, on finite control with a queue and Post's systems, and Section 6.1, the Q-machine halting theorem. The initial state in its machine definition is an addition state.
- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), [extended version, Appendix C.1, immediately after Definition 4](https://arxiv.org/pdf/1501.04511v1).
