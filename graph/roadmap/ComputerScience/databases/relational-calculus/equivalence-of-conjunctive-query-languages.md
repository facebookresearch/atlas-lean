# Equivalence of conjunctive query languages without union

Over a fixed database schema $\mathbf{R}$ with countably infinite attribute set $\mathbf{att}$ (equipped with a fixed total order $\le_{\mathrm{att}}$) and countably infinite domain $\mathbf{dom}$, the following five query languages have equivalent expressive power:

1. rule-based conjunctive queries without equality;
2. tableau queries without equality;
3. conjunctive calculus queries without equality (with the empty conjunction $\top$ permitted for zero-body constant queries);
4. satisfiable SPC algebra queries;
5. satisfiable SPJR algebra queries.

Without the satisfiability restriction, the full SPC and SPJR algebras strictly dominate the equality-free languages because they express the empty query $q_\emptyset$ (for instance $\sigma_{A=a}(\sigma_{A=b}(R))$ for distinct constants $a, b \in \mathbf{dom}$ and an attribute $A \in \mathrm{sort}(R)$), whereas every rule-based conjunctive query without equality is satisfiable. Incorporating equality atoms into rule-based conjunctive queries (or into tableau queries) yields equivalence with the full SPC and SPJR algebras.

## Depends on

- [Positive relational algebras: SPC, SPJR, SPCU and SPJRU](positive-relational-algebras-spc-spjr-spcu-spjru.md)
- [Rule-based conjunctive queries with equality, unions of conjunctive queries and nonrecursive Datalog](rule-based-cqs-with-equality-and-nonrecursive-datalog.md)
- [Tableau queries and unions of tableau queries](tableau-queries-and-unions-of-tableau-queries.md)
- [Conjunctive calculus and positive existential calculus](conjunctive-and-positive-existential-calculus.md)
- [Named and positional relational carriers](named-positional-relational-carrier-bridge.md)

## Proof depends on

- [Equivalence of rule-based conjunctive queries, tableau queries and conjunctive calculus](equivalence-of-logic-based-conjunctive-queries.md)
- [Equivalence of the SPC and SPJR algebras](equivalence-of-spc-and-spjr-algebras.md)
- [Closure of conjunctive queries under composition](closure-of-conjunctive-queries-under-composition.md)
- [Elimination of equality in satisfiable conjunctive queries](elimination-of-equality-in-satisfiable-conjunctive-queries.md)
- [Rule-based conjunctive queries without equality are satisfiable](satisfiability-of-rule-based-conjunctive-queries.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 4.4 Theorem 4.4.8 (pp. 60-61), Section 4.2 (p. 48), Section 4.4 (p. 54), and Exercise 4.15(b) (p. 66).
