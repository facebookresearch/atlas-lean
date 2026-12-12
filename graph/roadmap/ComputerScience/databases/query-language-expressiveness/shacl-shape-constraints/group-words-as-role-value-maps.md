# Encoding equality of group words by role-value maps

Let a finite presentation on generators $R_1,\ldots,R_n$ with relations $P_i=Q_i$ for $1\leq i\leq m$ present a semigroup that is a group. Here $P_i,Q_i$ are words in the generators. Schmidt-Schauß uses this convention after introducing letters and relations for the unit and inverses of a group presentation. Read the letters as role names, their words as role lists, and take one fresh role $R$. For words $P,Q$ to be compared, form the concepts

$$
C=\bigwedge_{j=1}^{n}(R R_j=R)\;\land\;\bigwedge_{i=1}^{m}\forall R.(P_i=Q_i),
\qquad D_{P,Q}=\forall R.(P=Q).
$$

Juxtaposition inside a role list means first following the left role, then the right one. The equalities in these concepts are [role-value maps](role-value-map-subsumption.md). Then $D_{P,Q}$ subsumes $C$ **if and only if** the two words $P,Q$ represent the same element of the presented group.

## Depends on

- [Group given by generators and relations](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Role-value maps and concept subsumption](role-value-map-subsumption.md)

## Proof depends on

- [Consistency of a concept and its singleton membership constraint](singleton-concept-constraint.md)

The remaining proof obligations are to relate a counterexample to subsumption to the full constraint system, propagate a derivable word equality in that system, and give an interpretation when the words differ.

## Expansion

Separate the consistency lemmas in §3 (Lemmas 3.2–3.4). The converse model in Lemma 3.4 uses right multiplication by each generator on the group and an extra point whose $R$-successors are all group elements.

## Sources

- M. Schmidt-Schauß, “Subsumption in KL-ONE is Undecidable”, in [*Proceedings of KR ’89*](https://kr.org/proceedings/KR-1989-proceedings-scanned.pdf#page=445), Morgan Kaufmann, 1989, pp. 421–431, §3, pp. 425–428: construction of $C$ and $D_{P,Q}$, Lemmas 3.2–3.4, and the equivalence in the proof of Theorem 3.5.
