# Equivalence of rule-based conjunctive queries, tableau queries and conjunctive calculus

Over a fixed database schema $\mathbf{R}$ with countably infinite attribute set $\mathbf{att}$ and countably infinite domain $\mathbf{dom}$, the following three query languages have equivalent expressive power:

1. rule-based conjunctive queries without equality;
2. tableau queries without equality;
3. conjunctive calculus queries without equality (with the empty conjunction $\top$ permitted for zero-body constant queries).

Furthermore, renaming bound variables and pulling existential quantifiers outward rewrites any conjunctive calculus formula, preserving query equivalence, into a prenex existential block over a finite conjunction of relational atoms (with the empty conjunction $\top$ when no relational atom occurs).

## Depends on

- [Positive relational algebras: SPC, SPJR, SPCU and SPJRU](positive-relational-algebras-spc-spjr-spcu-spjru.md)
- [Rule-based conjunctive queries with equality, unions of conjunctive queries and nonrecursive Datalog](rule-based-cqs-with-equality-and-nonrecursive-datalog.md)
- [Tableau queries and unions of tableau queries](tableau-queries-and-unions-of-tableau-queries.md)
- [Conjunctive calculus and positive existential calculus](conjunctive-and-positive-existential-calculus.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 4.2 Lemma 4.2.8 and Proposition 4.2.9 (pp. 46-47), Exercise 4.1 (p. 65), and Exercise 4.15(a) (p. 66).
