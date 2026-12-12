# Subsumption with role-value maps is undecidable

There is no algorithm which, given two concepts $C,D$ in the KL-ONE sublanguage with conjunction, universal value restriction and equality of role lists, decides whether $D$ subsumes $C$. Roles are arbitrary binary relations, not necessarily functions.

**Proof idea.** The [group-word construction](group-words-as-role-value-maps.md) turns equality of two words in a presented group into a subsumption test. A decision procedure for subsumption would therefore decide the [unsolvable group word problem](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md).

## Depends on

- [Role-value maps and concept subsumption](role-value-map-subsumption.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding equality of group words by role-value maps](group-words-as-role-value-maps.md)
- [Novikov–Boone theorem](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)

## Sources

- M. Schmidt-Schauß, “Subsumption in KL-ONE is Undecidable”, in [*Proceedings of KR ’89*](https://kr.org/proceedings/KR-1989-proceedings-scanned.pdf#page=447), Morgan Kaufmann, 1989, pp. 421–431, §2 (the language), §3, Theorem 3.5.
