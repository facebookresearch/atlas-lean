# ALC satisfiability with general TBoxes is EXPTIME-complete

Given an explicitly written ALC concept $C$ and an arbitrary finite TBox $T$ of general concept inclusions, deciding whether $C$ is [satisfiable with respect to $T$](../alc-description-logic/concept-satisfiable.md) is complete for [EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md), deterministic exponential time, under polynomial-time many-one reductions. Both $C$ and $T$ are part of the input. The same result holds for TBoxes presented as finite sets of general terminological equalities: equality splits into two inclusions, and a finite TBox of inclusions has the same models as the single equality $\widehat C_T\doteq\top$.

**Proof idea.** For membership, translate the query and all its inclusions to one formula of PDL, then apply the deterministic exponential-time procedure for PDL satisfiability. For hardness, encode the winning-strategy problem for a Boolean formula game in a general TBox. The [subset-blocking tableau](alc-general-tbox-subset-blocking-tableau.md) is a separate decision procedure; its correctness does not provide the deterministic exponential-time bound used here.

## Depends on

- [Concept Satisfiable](../alc-description-logic/concept-satisfiable.md)
- [Models TBox](../alc-description-logic/models-tbox.md)
- [The class EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [A single global concept for an ALC TBox](alc-tbox-single-global-concept.md)
- [Reducing general-TBox ALC satisfiability to PDL](alc-general-tbox-to-pdl.md)
- [PDL satisfiability is in EXPTIME](pdl-satisfiability-in-exptime.md)
- [The Boolean formula game decision problem is EXPTIME-complete](boolean-formula-game-exptime-complete.md)
- [Reducing the Boolean formula game to general-TBox ALC satisfiability](alc-general-tbox-exptime-hard.md)
- [Transitivity of polynomial-time many-one reductions](../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/poly-many-one-red-trans.md)

## Sources

- F. Baader and U. Sattler, “An overview of tableau algorithms for description logics”, *Studia Logica* 69(1):5–40, 2001, <https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf>, §5, Definition 4 (p. 15), and §5.2 (pp. 17–19 in the linked copy), including the complexity statement and the citation to K. Schild, “Terminological Cycles and the Propositional μ-Calculus”, *KR 1994*, pp. 509–520, <https://doi.org/10.1016/B978-1-4832-1452-8.50142-1>.
- U. Sattler and T. Schneider, “Description Logics: a Nice Family of Logics — Complexity, Part 2”, ESSLLI, 18 August 2016, <https://esslli2016.unibz.it/wp-content/uploads/2015/10/Day4a-Complexity.pdf>, slides 25–33 (Boolean game reduction and completeness theorem; the notes use type elimination for membership).
