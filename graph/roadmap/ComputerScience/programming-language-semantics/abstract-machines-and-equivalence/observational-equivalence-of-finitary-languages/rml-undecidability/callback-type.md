# Undecidable equivalence at the callback type

Fix the finitary RML type

$$
 \theta=(\mathsf{unit}\to\mathsf{unit})\to(\mathsf{unit}\to\mathsf{unit}).
$$

There is no algorithm that, given any two **closed** terms $M,N:\theta$, always terminates and decides whether $M$ and $N$ are observationally equivalent. The first argument is a function from unit to unit; applying a term to it produces a function that still takes a unit argument. The result concerns this one fixed type, not a decision problem in which the type is part of the input.

## Depends on

- [Observational equivalence in finitary RML](observational-equivalence.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of Q-machine halting](undecidable-halting.md)
- [Encoding Q-machine halting by a callback in finitary RML](q-machine-encoding.md)

## Sources

- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), FoSSaCS 2015, Section 5, p. 261, the representative type immediately before Theorem 4; [extended version, Appendix C.1, Figures 9–10](https://arxiv.org/pdf/1501.04511v1).
