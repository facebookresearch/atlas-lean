# Magic sets and query-subquery evaluation produce the same facts

Let $P$ be a Datalog program and $q$ a safe rule $Q(\bar u)\leftarrow G(\bar v)$ with fresh
$Q$ and $G$ intensional in $P$. Any positions of $\bar v$ may be constants, including none.
Assume $P$ and $q$ use the same fixed-arity signature. Fix body orders for the adorned rules.
For every finite instance $I$ over the extensional schema of $P$, compare

- improved semi-naive evaluation of the generalized supplementary magic rewriting
  $(P^m,q^m)$, retaining the full templates, with no external requests; and
- query-subquery (QSQ) evaluation to saturation of the same adorned query on $I$.

The sets of facts produced are equal, where the facts produced by improved semi-naive evaluation are those it retains for the components, without the facts of $I$. Here a fact consists of a relation name and a tuple.
Identify each rewritten request predicate $D_{R,\gamma}$ with the QSQ requests for the
intensional predicate $R$ with adornment $\gamma$, and $F_{R,\gamma}$ with its full answers.
Identify $S^r_j$ with the supplementary relation after $j$ atoms of the adorned rule $r$,
including the initial and final relations. Count the seed as the initial request and the
returned tuples as facts of $Q$ on both sides. The comparison is of sets, not the order
or multiplicity of derivations.

## Depends on

- [Adorned Datalog queries](adorned-datalog-queries.md)
- [Generalized supplementary magic for Datalog](generalized-supplementary-magic.md)
- [Query-subquery evaluation of Datalog](query-subquery-evaluation.md)
- [Improved semi-naive evaluation of Datalog](improved-semi-naive-evaluation.md)
- [Fact](fact.md)

## Proof depends on

- [Semi-naive evaluation is correct](semi-naive-evaluation-is-correct.md)
- [Least model equals least fixpoint for Datalog](least-model-equals-least-fixpoint-for-datalog.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, §§3.1–3.3 (pp. 31–34), §12.1 (pp. 276–277), Algorithm 13.1.2 (p. 316), §13.2 (pp. 320–324) and §13.3 (the rule correspondence on p. 326 and Theorem 13.3.1(b) on p. 327).
