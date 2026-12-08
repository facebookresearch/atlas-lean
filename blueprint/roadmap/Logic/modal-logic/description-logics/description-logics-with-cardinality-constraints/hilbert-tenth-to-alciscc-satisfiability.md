# Hilbert's tenth problem reduces to ALCISCC++ concept satisfiability

Given a Diophantine equation with integer coefficients in finitely many
variables, one can effectively construct a single $\mathcal{ALCISCC}^{++}$
concept $E$ over a finite signature such that

$$
\text{the equation has a solution in }\mathbb N
\quad\Longleftrightarrow\quad
E^{\mathcal I}\ne\emptyset\text{ for some finite interpretation }\mathcal I.
$$

Here $\mathbb N=\{0,1,2,\ldots\}$. The arithmetic input may also be given
as a finite system in the elementary-equation presentation of Hilbert's
tenth problem: $u=1$, $u=v+w$ and $u=v\cdot w$, with distinct variables
within each sum or product equation. The output is a concept in the syntax
with inverse roles and atomic constraints inside $\mathrm{sat}$, not a
concept with a separately supplied TBox.

## Depends on

- [Inputs of Hilbert's tenth problem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/h10-input.md)
- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Extended concepts](extended-concept.md)
- [Role terms](role-term.md)
- [Atomic QFBAPA constraints](constraint.md)
- [Finite interpretations](finite-interpretation.md)
- [Semantics](semantics.md)
- [Concept satisfiability](satisfiable.md)

## Proof depends on

- [The inverse-role constraints force a product of cardinalities](alciscc-product-constraints-force-cardinality.md)

## Expansion

The elementary system can be collected into one Diophantine equation by
Larchey-Wendling and Forster's Theorem 15. Baader, Bednarczyk and Rudolph
state the reduction from Hilbert's tenth problem immediately after
Example 8, which supplies the multiplication construction. Addition of
concept cardinalities is already available in the global part of the
Presburger constraints in Definition 1.

A good expansion links the conversion from elementary systems to one
Diophantine equation and breaks down the concept encoding in both directions.
In particular, it needs a source and pages for constructing a finite model
from a natural-number solution (including zero factors) and for packaging
the combined constraints as a single concept.

## Sources

- Bartosz Bednarczyk, Maja Orłowska, Anna Pacanowska and Tony Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", *FSTTCS 2021*, LIPIcs 213, article 36, <https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36>: §3.1, Definition 2 and preceding paragraph, p. 36:6 (the elementary-equation form over the natural numbers and the reduction to it from Hilbert's tenth problem).
- Dominique Larchey-Wendling and Yannick Forster, "Hilbert's Tenth Problem in Coq", *FSCD 2019*, LIPIcs 131, article 27, <https://doi.org/10.4230/LIPIcs.FSCD.2019.27>: §3, p. 27:7 (elementary constraints and simultaneous satisfaction); §4, Proposition 13 and Theorem 15, p. 27:8 (effective collection of a finite system into a single equation over the natural numbers).
- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints", in *ECAI 2020*, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, pp. 616–623, <https://doi.org/10.3233/FAIA200146> ([published proceedings PDF](https://ddll.inf.tu-dresden.de/w/images/1/16/FAIA-325-FAIA200146.pdf)): §5, Example 8 and the paragraph immediately before Theorem 9, p. 620 (multiplication and reduction to one concept); §2, Definition 1 and preceding paragraph, p. 617 (addition in Presburger terms, global cardinalities and finite satisfiability).
