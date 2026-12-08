# Soundness of the Segerberg system for PDL

If $\vdash_S \varphi$, then $M,w \models \varphi$ for every standard PDL model $M$ and
every world $w$ of $M$. In particular, program iteration denotes reflexive-transitive closure,
and tests use local truth at the world of the test.

## Depends on

- [Segerberg derivability for PDL](segerberg-derivability.md)
- [PDL model](propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](propositional-dynamic-logic-pdl/sat.md)

## Proof depends on

- [Relation denoted by a PDL program](propositional-dynamic-logic-pdl/prog-rel.md)
- [Box of a choice](propositional-dynamic-logic-pdl/sat-box-choice.md)
- [Box of a sequential composition](propositional-dynamic-logic-pdl/sat-box-seq.md)
- [Box of a test](propositional-dynamic-logic-pdl/sat-box-test.md)
- [Unfolding the box of an iteration](propositional-dynamic-logic-pdl/sat-box-star-unfold.md)
- [PDL induction restricted to reachable states](partial-correctness-and-loop-invariants-for-pdl/sat-box-star-induction.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, [*Dynamic Logic*](https://direct.mit.edu/books/book/1973/chapter/53894/Propositional-Dynamic-Logic), MIT Press, 2000, §5.6 and the soundness references alongside the axiom and rule list, p. 203.
- Cornell CS 6861, [Handout B, *Propositional Dynamic Logic*](https://www.cs.cornell.edu/courses/cs6861/2024sp/Handouts/PDL.pdf), April 6, 2024, §1.2, pp. 2–3, and §2, p. 5.
