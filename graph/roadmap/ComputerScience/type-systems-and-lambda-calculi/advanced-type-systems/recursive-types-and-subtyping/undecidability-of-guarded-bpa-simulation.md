# Undecidability of guarded BPA simulation

**Theorem (Groote and Hüttel, as cited by DeYoung, Mordido, Pfenning and Das).** Given a finite guarded Basic Process Algebra specification in Greibach normal form and two finite process words $p$ and $q$ over its variables, the predicate $p\lesssim q$ is undecidable. That is, no multi-stack machine returns the correct yes-or-no answer on every such input. The specification is part of the input, and the question is whether $q$ simulates $p$ in this specification.

## Depends on

- [Guarded BPA simulation in Greibach normal form](guarded-bpa-simulation.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The cited section invokes the undecidability theorem without giving its proof or its proof prerequisites.

## Expansion

Give the undecidability reduction from Groote and Hüttel (1994), identifying its starting decision problem and how the construction yields specifications of the stated Greibach form.

## Sources

- Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>; [arXiv v2](https://arxiv.org/pdf/2307.13661v2), §§2.3–2.3.2, pp. 9–10. The opening of §2.3 and the paragraph before Corollary 2.2 cite Groote and Hüttel (1994) for the undecidability result.
