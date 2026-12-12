# SHACL shape constraints

Validating a graph asks whether it meets the constraints of a SHACL document. Satisfiability asks whether **any** graph meets them. Pareti, Konstantinidis and Mogavero relate SHACL documents to sentences of Shape Constraint Logic (SCL). Even without recursive shape references, combining sequence paths with property-pair equality makes satisfiability undecidable. By contrast, the base SCL grammar has an EXPTIME-complete satisfiability problem (Theorem 9).

## The language and its interpretation

- [Shape Constraint Logic: paths, constraints and sentences](scl-feature-fragments.md)
- [Faithful assignments for SHACL shapes](faithful-shacl-assignments.md)
- [Non-recursion and satisfiability in Shape Constraint Logic](non-recursive-scl-satisfiability.md)
- [Faithful SHACL assignments and models of the SCL translation](shacl-scl-correspondence.md)

## Sequence paths and property-pair equality

The role-value-map reduction concerns both sentences and formulas. It does not bound the number of binary relations used across instances.

- [Role-value maps and concept subsumption](role-value-map-subsumption.md)
- [A concept and its singleton membership constraint are consistent together](singleton-concept-constraint.md)
- [Encoding equality of group words by role-value maps](group-words-as-role-value-maps.md)
- [Subsumption with role-value maps is undecidable](role-value-map-subsumption-undecidable.md)
- [Encoding role-chain constraints in the SE fragment](se-role-chain-encoding.md)
- [Sentence and formula satisfiability in non-recursive SE are undecidable](se-satisfiability-undecidable.md)

## Bounded-vocabulary sentence fragments

A separate reduction from quadrant tiling gives bounds of 3, 4 and 8 binary relations for SAC, SEC and SZAE, respectively. These are sentence bounds (Theorem 14). The formula version of the tiling argument adds the transitive-path feature T (Theorem 15); it is not the proof for SE.

- [A tiling sentence for SAC, SEC and SZAE](bounded-fragment-tiling-sentence.md)
- [The diagonal is functional at tile-labelled points in the SZAE construction](szae-diagonal-functional.md)
- [The tiling sentence is satisfiable exactly when the quadrant can be tiled](quadrant-tiling-scl-correspondence.md)
- [Undecidability with a bounded number of binary relations in SCL](bounded-relation-satisfiability-undecidable.md)

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. In [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2), see §4.1, Definition 10 and Theorem 3 for the logic and translations; §7 for the transfer to corresponding SHACL fragments; and Theorems 9, 14, 15 and 16 for the complexity results.
- M. Schmidt-Schauß, “Subsumption in KL-ONE is Undecidable”, in [*Proceedings of KR ’89*](https://kr.org/proceedings/KR-1989-proceedings-scanned.pdf#page=441), 1989, pp. 421–431, §3, Theorem 3.5.
