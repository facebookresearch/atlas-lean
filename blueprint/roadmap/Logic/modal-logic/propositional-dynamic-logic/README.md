# Propositional dynamic logic

- [Propositional dynamic logic (PDL)](propositional-dynamic-logic-pdl/README.md)
- [Relational interpretation of PDL programs](relational-interpretation-of-pdl-programs/README.md)
- [Partial correctness and loop invariants for PDL](partial-correctness-and-loop-invariants-for-pdl/README.md)
- [Propositional dynamic logic with parallel composition](propositional-dynamic-logic-with-parallel-compos/README.md)

## Axiomatization, completeness and decidability

These results concern full regular PDL, with tests and iteration, in the standard
relational semantics. They use the primitive-box Segerberg presentation of Harel,
Kozen and Tiuryn. The deductive result is weak completeness: the valid formulas
are exactly the theorems, without assumptions at the current world. A syntactic
canonical interpretation is an intermediate construction; the filtration that
supplies the countermodel uses standard reachability for iteration.

- [Negation](pdl-not.md)
- [Conjunction](pdl-and.md)
- [Biconditional](pdl-iff.md)
- [Propositional skeletons](prop-skeleton.md)
- [Boolean evaluation of skeletons](eval-skeleton.md)
- [Classical tautologies](is-tautology.md)
- [Substitution of PDL formulas into skeletons](subst-skeleton.md)
- [Tautology instances](is-tautology-instance.md)
- [K schema](is-axiom-k.md)
- [Box-and schema](is-axiom-box-and.md)
- [Choice schema](is-axiom-choice.md)
- [Sequence schema](is-axiom-seq.md)
- [Test schema](is-axiom-test.md)
- [Star-unfold schema](is-axiom-star-unfold.md)
- [Induction schema](is-axiom-induction.md)
- [Segerberg axioms](is-segerberg-axiom.md)
- [Segerberg-closed sets](is-segerberg-closed.md)
- [Segerberg derivability for PDL](segerberg-derivability-2.md)
- [Segerberg derivability for PDL](segerberg-derivability.md)
- [Soundness of the Segerberg system for PDL](segerberg-soundness.md)
- [Fischer–Ladner closure for PDL](fischer-ladner-closure.md)
- [Closure rules for the Fischer–Ladner set of a PDL formula](fischer-ladner-closure-rules.md)
- [Nonstandard interpretations for the PDL completeness proof](pdl-nonstandard-interpretation.md)
- [The Fischer–Ladner filtration of a PDL interpretation](pdl-filtration.md)
- [PDL filtration lemma](pdl-filtration-lemma.md)
- [Lindenbaum's lemma for the Segerberg system](segerberg-lindenbaum.md)
- [The canonical nonstandard PDL interpretation](pdl-canonical-nonstandard-interpretation.md)
- [Weak completeness of the Segerberg system for PDL](segerberg-weak-completeness.md)
- [Small model property for PDL](pdl-small-model-property.md)
- [Bounded model search for PDL](pdl-bounded-model-search.md)
- [Correctness and termination of bounded PDL model search](pdl-bounded-model-search-correct.md)
- [Noncompactness of propositional dynamic logic](pdl-noncompactness.md)

The [filtration lemma for basic modal logic](../filtration-and-the-finite-model-property/satisfies-filtration-iff.md)
uses ordinary subformulas; Fischer–Ladner closure also accounts for the structure
inside program modalities. Kozen and Parikh's [*An elementary proof of the completeness of PDL*](https://www.cs.cornell.edu/kozen/Papers/ElemPDL.pdf)
(*Theoretical Computer Science* 14 (1981), pp. 113–118) is a test-free proof; see
“Syntax,” pp. 113–114, and the completeness theorem, pp. 115–117. It does not replace
the test cases in the full-language proof.

## Related results

- [Craig interpolation for propositional dynamic logic](craig-interpolation-for-pdl.md)
- [ALC with visibly pushdown path expressions](alc-with-visibly-pushdown-path-expressions.md)
- [ALC with visibly pushdown paths and Self or nominals is undecidable](alc-with-visibly-pushdown-paths-and-self-or.md)
- [PDL with parallel composition (PRSPDL)](pdl-with-parallel-composition-prspdl.md)
- [Variable-free PRSPDL is undecidable](variable-free-prspdl-is-undecidable.md)
- [Variants of PDL that express well-structured program equivalence have Π¹₁-hard validity](pdl-with-well-structured-program-equivalence.md)
