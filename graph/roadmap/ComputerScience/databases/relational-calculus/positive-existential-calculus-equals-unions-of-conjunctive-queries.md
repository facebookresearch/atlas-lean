# Positive existential calculus equals unions of conjunctive queries and SPJRU

Over a fixed database schema $\mathbf{R}$ with countably infinite attribute set $\mathbf{att}$ (equipped with a fixed total order $\le_{\mathrm{att}}$) and countably infinite domain $\mathbf{dom}$, the positive existential relational calculus (the domain-independent relational calculus queries over $\mathbf{R}$, possibly with equality atoms, whose only logical connectives are $\wedge$, $\vee$ and $\exists$) has the same expressive power as:

1. unions of rule-based conjunctive queries with equality (finite nonempty sets of range-restricted rules with equality sharing one head relation name);
2. nonrecursive Datalog programs with a single target relation (with or without equality atoms);
3. the SPCU algebra;
4. the SPJRU algebra.

Without equality atoms, every nonempty union of equality-free rule-based conjunctive queries is satisfiable and therefore captures only the satisfiable queries in these languages; expressing the empty query $q_\emptyset$ in single-head normal form requires either equality atoms or allowing the empty union.

## Depends on

- [Positive relational algebras: SPC, SPJR, SPCU and SPJRU](positive-relational-algebras-spc-spjr-spcu-spjru.md)
- [Rule-based conjunctive queries with equality, unions of conjunctive queries and nonrecursive Datalog](rule-based-cqs-with-equality-and-nonrecursive-datalog.md)
- [Conjunctive calculus and positive existential calculus](conjunctive-and-positive-existential-calculus.md)
- [Named and positional relational carriers](named-positional-relational-carrier-bridge.md)

## Proof depends on

- [Domain independence and safe-range form of positive existential calculus queries](domain-independence-of-positive-existential-formulas.md)
- [Equivalence of SPJRU, SPCU, nonrecursive Datalog and unions of conjunctive queries](equivalence-of-spjru-spcu-and-nonrecursive-datalog.md)
- [Equivalence of conjunctive query languages without union](equivalence-of-conjunctive-query-languages.md)
- [Rule-based conjunctive queries without equality are satisfiable](satisfiability-of-rule-based-conjunctive-queries.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 5.4 Theorem 5.4.10 (p. 91), Exercise 5.16(c) (p. 100), and Section 4.5 Theorem 4.5.2 (p. 63).
