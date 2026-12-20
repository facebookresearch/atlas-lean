# Undecidability with a bounded number of binary relations in SCL

Sentence satisfiability is undecidable for each of the following **non-recursive** fragments of Shape Constraint Logic, even with the indicated bound on the number of binary relation symbols:

- **SAC:** sequence, alternative and counting; **3** binary relations.
- **SEC:** sequence, property-pair equality and counting; **4** binary relations.
- **SZAE:** sequence, zero-or-one, alternative and property-pair equality; **8** binary relations.

The bounds concern the vocabulary, not the size of a model or the number of tile constants. These are the three order-free cases of the source's sentence theorem, not bounds for formula satisfiability in these same fragments.

**Proof idea.** The [quadrant tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md). Each instance gives a [sentence](bounded-fragment-tiling-sentence.md) that is [satisfiable exactly when a tiling exists](quadrant-tiling-scl-correspondence.md). All three encodings use the type predicate and the two step relations. SEC also uses one diagonal relation; SZAE uses the diagonal and four auxiliary relations.

## Depends on

- [Shape Constraint Logic: paths, constraints and sentences](scl-feature-fragments.md)
- [Non-recursion and satisfiability in Shape Constraint Logic](non-recursive-scl-satisfiability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [A tiling sentence for SAC, SEC and SZAE](bounded-fragment-tiling-sentence.md)
- [The tiling sentence is satisfiable exactly when the quadrant can be tiled](quadrant-tiling-scl-correspondence.md)

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2#page=38), §7.2, Theorem 14, cases SAC, SEC and SZAE; compare Theorem 15 for the different formula fragments.
