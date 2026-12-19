# Decision problems for two-counter session types

A finite system of equations can hide an unbounded computation before the first message. Formation asks whether a given identifier describes a session at all. Equivalence and duality compare two identifiers of the same system.

- [Inputs to two-counter session judgements](inputs.md)
- [Formation of two-counter session types is undecidable](formation.md)
- [Equivalence of two-counter session types is undecidable](equivalence.md)
- [Duality of two-counter session types is undecidable](duality.md)

## The decidable cases

Gay, Poças and Vasconcelos contrast these results with three smaller classes: recursive equations without parameters, equations with one counter and equations with a stack. For those classes they give polynomial-time tests for contractiveness of the whole system and for formation of a given type. They also give decision procedures for equivalence and duality. In the stack case the equivalence procedure compares deterministic pushdown automata.

## Sources

- Simon J. Gay, Diogo Poças and Vasco T. Vasconcelos, [*The Different Shades of Infinite Session Types*](https://doi.org/10.1007/978-3-030-99253-8_18), FoSSaCS 2022, LNCS 13242, pp. 347–367, published chapter: §2 for the classes, Theorems 3 and 4, pp. 362–363, for the decision problems.
- The same authors, [*The Different Shades of Infinite Session Types*, extended version, arXiv:2201.08275v1](https://arxiv.org/pdf/2201.08275v1), 2022, §8, pp. 31–34: Lemma 7 and Theorem 9 for system contractiveness, Theorems 10–12 for the three decidable classes and Theorem 13 for two counters. The published chapter points to this extended version for proofs (pp. 347, 351, reference 16).
