# Role-value maps and concept subsumption

In the sublanguage of KL-ONE considered by Schmidt-Schauß, concept names denote subsets of a domain $M$ and role names denote arbitrary binary relations on $M$. Concepts are formed from concept names by conjunction, universal value restriction, and equality of role lists. Conjunction is intersection. The restriction $\forall R.C$ denotes the elements all of whose $R$-successors belong to the interpretation of $C$.

A list $P=(R_1,\ldots,R_n)$ denotes the composition of its roles in traversal order. Write $xP$ for the set of elements reachable from $x$ along that list. The **role-value map** $P=Q$ is the concept of those $x$ for which $xP=xQ$. It compares sets of successors at an element; neither list is required to be functional. A concept $D$ **subsumes** a concept $C$ if in every interpretation the extension of $C$ is a subset of the extension of $D$.

## Depends on

- [Binary relations](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Relational composition](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/calculus-of-relations/calculus-of-relations.md)

## Proof depends on

None; these are definitions.

## Sources

- M. Schmidt-Schauß, “Subsumption in KL-ONE is Undecidable”, in [*Proceedings of KR ’89*](https://kr.org/proceedings/KR-1989-proceedings-scanned.pdf#page=443), Morgan Kaufmann, 1989, pp. 421–431, §2, pp. 423–424 (concept formation, interpretation of role lists, and direction of subsumption).
