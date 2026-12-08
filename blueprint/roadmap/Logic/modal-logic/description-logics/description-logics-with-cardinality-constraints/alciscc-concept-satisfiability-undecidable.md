# Concept satisfiability in ALCISCC++ is undecidable

**Theorem (Baader, Bednarczyk and Rudolph).** There is no algorithm that, given
an $\mathcal{ALCISCC}^{++}$ concept description over a finite signature, decides
whether it has a nonempty extension in some finite interpretation. Here
$\mathcal{ALCISCC}^{++}$ is $\mathcal{ALCSCC}^{++}$ with inverse roles allowed in
place of role names, and $\mathrm{sat}$ takes a single atomic constraint as
in the paper's syntax.

## Depends on

- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Extended concepts](extended-concept.md)
- [Role terms](role-term.md)
- [Atomic QFBAPA constraints](constraint.md)
- [Finite interpretations](finite-interpretation.md)
- [Semantics](semantics.md)
- [Concept satisfiability](satisfiable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Hilbert's tenth problem reduces to ALCISCC++ concept satisfiability](hilbert-tenth-to-alciscc-satisfiability.md)
- [Hilbert's tenth problem over the natural numbers is undecidable with nine unknowns](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

The paper reduces Hilbert's tenth problem over the natural numbers to
$\mathcal{ALCISCC}^{++}$ concept satisfiability. A decision procedure for the
latter would decide the former. For the arithmetic background, see the
[Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
and the [existence of an undecidable halting set](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md).

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints", in *ECAI 2020*, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, pp. 616–623, <https://doi.org/10.3233/FAIA200146> ([published proceedings PDF](https://ddll.inf.tu-dresden.de/w/images/1/16/FAIA-325-FAIA200146.pdf)): §5, Theorem 9, p. 620 and the preceding discussion of inverse roles and the reduction; §2, Definition 1, p. 617 (finite interpretations and satisfiability).
