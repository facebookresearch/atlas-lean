# Hilbert's tenth problem reduces to ALCISCC++ concept satisfiability

Given an instance of Hilbert's tenth problem with $A=R=\mathbb Z$, namely
an equation $f(x_1,\ldots,x_n)=0$ with $n\geq 1$ and integer coefficients,
one can effectively construct a single $\mathcal{ALCISCC}^{++}$ concept
$E$ over a finite signature such that

$$
\text{the equation has a solution in }\mathbb Z
\quad\Longleftrightarrow\quad
E^{\mathcal I}\ne\emptyset\text{ for some finite interpretation }\mathcal I.
$$

The output uses the syntax with inverse roles and one atomic constraint
inside each $\mathrm{sat}$. There is no separately supplied TBox.

## Depends on

- [Hilbert's tenth problem over a ring](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Extended concepts](extended-concept.md)
- [Role terms](role-term.md)
- [Atomic QFBAPA constraints](constraint.md)
- [Finite interpretations](finite-interpretation.md)
- [Semantics](semantics.md)
- [Concept satisfiability](satisfiable.md)

## Proof depends on

The prerequisites for the domain-specific reduction are described below.

## Expansion

The proceedings state the reduction from Hilbert's tenth problem just after
Example 8, without specifying the solution domain or giving the full
construction. The proof in their reference [5] starts from integer
solvability. Example 8 illustrates [multiplication using inverse roles](alciscc-cardinality-product-constraints.md),
whose [product identity](alciscc-product-constraints-force-cardinality.md)
is a separate result. Addition of concept cardinalities is allowed by the
Presburger syntax in Definition 1.

A good expansion needs a refereed source that spells out the integer-domain
reduction. Link the arithmetic normalization that preserves solvability,
the encoding of the resulting constraints as a single concept, and the two
directions of its correctness proof, including finite model construction
when some factors vanish.

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints", in *ECAI 2020*, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, pp. 616–623, <https://doi.org/10.3233/FAIA200146> ([published proceedings PDF](https://ddll.inf.tu-dresden.de/w/images/1/16/FAIA-325-FAIA200146.pdf)): §5, Example 8 and the paragraph immediately before Theorem 9, p. 620 (multiplication and the statement of the reduction); §2, Definition 1 and the preceding paragraph, p. 617 (Presburger terms, global cardinalities and finite satisfiability). The introduction, p. 617, refers to [5] for the full proofs.
- The authors' technical report [arXiv:2002.06072v1](https://arxiv.org/abs/2002.06072v1), reference [5] of the proceedings, §5, proof of Theorem 23, p. 22: consulted only to identify the source problem as integer solvability in the full proof; not a refereed source.
