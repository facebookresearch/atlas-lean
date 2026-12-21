# System F inhabitation with assumptions is undecidable

No multi-stack machine decides [System F inhabitation with assumptions](inhabitation-with-assumptions.md).
The input gives both a finite environment $\Delta$ and a type $B$; a yes-instance
requires some Church-style term $M$ with $\Delta\vdash M:B$. Use the binary codes
of that problem, rejecting malformed inputs.

## Depends on

- [System F inhabitation with assumptions](inhabitation-with-assumptions.md)
- [Scoped types of pure System F](../scoped-pure-system-f/ty.md)
- [Term variable contexts of System F](../scoped-pure-system-f/ctx.md)
- [Scoped terms of pure System F](../scoped-pure-system-f/tm.md)
- [Extrinsic typing of pure System F terms](../the-five-typing-rules-of-pure-system-f/typing.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- Undecidability of solvability over the positive integers for the systems in [System F types for positive integer constraints](positive-constraint-types.md) (Proposition 10), which the source derives from the undecidability of Hilbert's tenth problem.
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The System F environment of a constraint system](constraint-environment.md)
- [The goal type is inhabited exactly when the constraints have a positive integer solution](solutions-iff-inhabitants.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Dudenhefner and J. Rehof, [*A Simpler Undecidability Proof for System F Inhabitation*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol130-types2018/LIPIcs.TYPES.2018.2/LIPIcs.TYPES.2018.2.pdf), TYPES 2018, LIPIcs 130 (2019), §2, Problem 6, p. 2:3, for the input and question; §3, Problem 9 and Proposition 10, pp. 2:3–2:4, for the starting problem; Theorems 19 and 27, pp. 2:6 and 2:8–2:9, and §4, p. 2:10, for the reduction and undecidability. The machine and input coding specify the convention for decidability here.
