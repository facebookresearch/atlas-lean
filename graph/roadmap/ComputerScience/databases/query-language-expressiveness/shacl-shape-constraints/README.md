# SHACL shape constraints

Validating a graph asks whether it meets the constraints of a SHACL document. Satisfiability asks whether **any** graph meets them. Pareti, Konstantinidis and Mogavero relate SHACL documents to sentences of Shape Constraint Logic (SCL). Even without recursive shape references, combining sequence paths with property-pair equality makes satisfiability undecidable. By contrast, the base SCL grammar has an EXPTIME-complete satisfiability problem (Theorem 9).

## The language and its interpretation

- [Shape Constraint Logic: paths, constraints and sentences](scl-feature-fragments.md)
- [Three-valued evaluation of SHACL constraints](three-valued-constraint-evaluation.md)
- [Faithful assignments for SHACL shapes](faithful-shacl-assignments.md)
- [Non-recursion and satisfiability in Shape Constraint Logic](non-recursive-scl-satisfiability.md)
- [Satisfiability of non-recursive SHACL reduces to SCL satisfiability](shacl-scl-correspondence.md)

## Sequence paths and property-pair equality

The role-value-map reduction concerns both sentences and formulas. It does not bound the number of binary relations used across instances.

- [Role-value maps and concept subsumption](role-value-map-subsumption.md)
- [A concept and its singleton membership constraint are consistent together](singleton-concept-constraint.md)
- [Encoding equality of group words by role-value maps](group-words-as-role-value-maps.md)
- [Subsumption with role-value maps is undecidable](role-value-map-subsumption-undecidable.md)
- [Encoding role-chain constraints in the SE fragment](se-role-chain-encoding.md)
- [Sentence and formula satisfiability in non-recursive SE are undecidable](se-satisfiability-undecidable.md)

## Bounded-vocabulary sentence fragments

Theorem 14 reduces quadrant tiling to non-recursive SCL sentence satisfiability. It uses 3 binary relation symbols in SAC, 4 in SEC and 8 in SZAE. **Satisfiability of non-recursive SHACL documents is also undecidable in each of the three corresponding feature fragments**, by the transfer stated in [§7, p. 32](https://arxiv.org/pdf/2108.13063v2#page=32). The numbers count SCL binary relation symbols, not SHACL shapes or RDF terms. The formula version of the tiling argument adds the transitive-path feature T (Theorem 15); it is not the proof for SE.

- [A tiling sentence for SAC, SEC and SZAE](bounded-fragment-tiling-sentence.md)
- [The diagonal is functional at tile-labelled points in the SZAE construction](szae-diagonal-functional.md)
- [The tiling sentence is satisfiable exactly when the quadrant can be tiled](quadrant-tiling-scl-correspondence.md)
- [Undecidability with a bounded number of binary relations in SCL](bounded-relation-satisfiability-undecidable.md)

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. In [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2), see §4.1, Definition 10 for the logic; §§4.2–5.1 for the satisfiability reduction; §7, p. 32 for the transfer to the corresponding SHACL fragments; and Theorems 9, 14, 15 and 16 for the complexity results.
- M. Schmidt-Schauß, “Subsumption in KL-ONE is Undecidable”, in [*Proceedings of KR ’89*](https://kr.org/proceedings/KR-1989-proceedings-scanned.pdf#page=441), 1989, pp. 421–431, §3, Theorem 3.5.
