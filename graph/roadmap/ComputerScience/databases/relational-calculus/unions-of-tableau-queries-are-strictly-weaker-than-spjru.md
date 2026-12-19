# Unions of tableau queries with one shared summary row are strictly weaker than SPJRU

Over a fixed database schema $\mathbf{R}$ with countably infinite attribute set $\mathbf{att}$ and countably infinite domain $\mathbf{dom}$, every union of tableau queries, with or without equality atoms in its components, $(\{T_1, \dots, T_n\}, u)$ ($n \ge 1$, with a single shared summary tuple $u$ whose variables occur in every $T_i$) is equivalent to an SPJRU query, an SPCU query and a nonrecursive Datalog query with a single target relation, but the converse fails: unions of tableau queries with one shared summary row are strictly weaker than SPJRU, SPCU and nonrecursive Datalog.

Specifically, for distinct constants $a, b \in \mathbf{dom}$, the query defined by the two rules $\mathrm{ans}(a) \leftarrow$ and $\mathrm{ans}(b) \leftarrow$ (which returns $\{\langle a \rangle, \langle b \rangle\}$ on every finite instance over $\mathbf{R}$) is expressible in SPJRU, SPCU and nonrecursive Datalog, but is not equivalent to any union of tableau queries, with or without equality, sharing a single summary row.

## Depends on

- [Positive relational algebras: SPC, SPJR, SPCU and SPJRU](positive-relational-algebras-spc-spjr-spcu-spjru.md)
- [Rule-based conjunctive queries with equality, unions of conjunctive queries and nonrecursive Datalog](rule-based-cqs-with-equality-and-nonrecursive-datalog.md)
- [Tableau queries and unions of tableau queries](tableau-queries-and-unions-of-tableau-queries.md)

## Proof depends on

- [Equivalence of conjunctive query languages without union](equivalence-of-conjunctive-query-languages.md)
- [Equivalence of SPJRU, SPCU, nonrecursive Datalog and unions of conjunctive queries](equivalence-of-spjru-spcu-and-nonrecursive-datalog.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 4.5 (definition of union of tableau queries and the remark immediately following Theorem 4.5.2, p. 63).
