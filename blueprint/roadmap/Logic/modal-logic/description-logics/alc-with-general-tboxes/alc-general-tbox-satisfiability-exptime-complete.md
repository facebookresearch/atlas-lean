# ALC satisfiability with general TBoxes is EXPTIME-complete

Given an explicitly written ALC concept $C$ and an arbitrary finite TBox $T$ of general concept inclusions, deciding whether $C$ is [satisfiable with respect to $T$](../../alc-description-logic/concept-satisfiable.md) is complete for [EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md), deterministic exponential time, under polynomial-time many-one reductions. Both $C$ and $T$ are part of the input. The same result holds for TBoxes presented as finite sets of general terminological equalities: equality splits into two inclusions, and a finite TBox of inclusions has the same models as the single equality $\widehat C_T\doteq\top$ for its [global concept](alc-tbox-single-global-concept.md) $\widehat C_T$.

**Proof idea.** For membership, translate the query and all its inclusions to one formula of converse-PDL, then apply the deterministic exponential-time procedure for converse-PDL satisfiability. For hardness, encode the winning-strategy problem for a Boolean formula game in a general TBox. The [subset-blocking tableau](alc-general-tbox-subset-blocking-tableau.md) is a separate decision procedure; its correctness does not provide the deterministic exponential-time bound used here.

## Depends on

- [Concept Satisfiable](../../alc-description-logic/concept-satisfiable.md)
- [Models TBox](../../alc-description-logic/models-tbox.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [A single global concept for an ALC TBox](alc-tbox-single-global-concept.md)

## Proof depends on

- [Reducing general-TBox ALC satisfiability to converse-PDL](alc-general-tbox-to-converse-pdl.md)
- [Converse-PDL satisfiability is in EXPTIME](converse-pdl-satisfiability-in-exptime.md)
- [The Boolean formula game decision problem is EXPTIME-complete](boolean-formula-game-exptime-complete.md)
- [Reducing the Boolean formula game to general-TBox ALC satisfiability](alc-general-tbox-exptime-hard.md)
- [Transitivity of polynomial-time many-one reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/poly-many-one-red-trans.md)

## Sources

- F. Baader and U. Sattler, “An overview of tableau algorithms for description logics”, *Studia Logica* 69(1):5–40, 2001, <https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf>, §5, Definition 4 (p. 15), and §5.2 (pp. 17–19 in the linked copy), including the complexity statement and the citation to K. Schild, “Terminological Cycles and the Propositional μ-Calculus”, *KR 1994*, pp. 509–520, <https://doi.org/10.1016/B978-1-4832-1452-8.50142-1>.
- F. Baader, I. Horrocks, C. Lutz and U. Sattler, *An Introduction to Description Logic*, Cambridge University Press, 2017, [Chapter 5 summary](https://doi.org/10.1017/9781139025355.005), for the EXPTIME-completeness statement with general TBoxes.
