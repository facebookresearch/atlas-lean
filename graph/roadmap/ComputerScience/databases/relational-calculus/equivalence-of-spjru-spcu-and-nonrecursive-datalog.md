# Equivalence of SPJRU, SPCU, nonrecursive Datalog and unions of conjunctive queries

Over a fixed database schema $\mathbf{R}$ with countably infinite attribute set $\mathbf{att}$ (equipped with a fixed total order $\le_{\mathrm{att}}$) and countably infinite domain $\mathbf{dom}$, the following four query languages have equivalent expressive power:

1. nonrecursive Datalog programs with a single target relation (with or without equality atoms);
2. unions of rule-based conjunctive queries with equality (finite nonempty sets of range-restricted rules with equality sharing one head relation name);
3. SPCU algebra queries;
4. SPJRU algebra queries.

The empty query $q_\emptyset$ separates nonempty equality-free unions from these languages: every nonempty union of equality-free rule-based conjunctive queries (that is, a nonempty equality-free nonrecursive Datalog program in single-head normal form) is satisfiable and cannot express $q_\emptyset$, so it captures only the satisfiable queries of SPCU, SPJRU and nonrecursive Datalog. By contrast, a contradictory equality rule (such as $\mathrm{ans}(a, \dots, a) \leftarrow a = b$ for distinct $a, b \in \mathbf{dom}$) and a multi-rule equality-free nonrecursive Datalog program (such as $T(a) \leftarrow$ together with $\mathrm{ans}(a, \dots, a) \leftarrow T(b)$) both define $q_\emptyset$. Accordingly, transforming an arbitrary single-target nonrecursive Datalog query into single-head normal form (Exercise 4.24) requires either permitting equality atoms or allowing the empty set of rules for $q_\emptyset$.

## Depends on

- [Positive relational algebras: SPC, SPJR, SPCU and SPJRU](positive-relational-algebras-spc-spjr-spcu-spjru.md)
- [Rule-based conjunctive queries with equality, unions of conjunctive queries and nonrecursive Datalog](rule-based-cqs-with-equality-and-nonrecursive-datalog.md)
- [Named and positional relational carriers](named-positional-relational-carrier-bridge.md)

## Proof depends on

- [Equivalence of conjunctive query languages without union](equivalence-of-conjunctive-query-languages.md)
- [Equivalence of the SPC and SPJR algebras](equivalence-of-spc-and-spjr-algebras.md)
- [Closure of conjunctive queries under composition](closure-of-conjunctive-queries-under-composition.md)
- [Elimination of equality in satisfiable conjunctive queries](elimination-of-equality-in-satisfiable-conjunctive-queries.md)
- [Rule-based conjunctive queries without equality are satisfiable](satisfiability-of-rule-based-conjunctive-queries.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 4.5 Theorem 4.5.2 (p. 63), Section 4.5 (pp. 62-63), and Exercises 4.23-4.25 (p. 68).
