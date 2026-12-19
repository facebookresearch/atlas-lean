# Stratified and well-founded Datalog with negation express the total qptime queries on ordered databases

1. On ordered databases, stratified $\mathrm{datalog}^\neg$ and $\mathrm{datalog}^\neg$ under the well-founded semantics, whose answer is taken to be the positive portion of the well-founded model, express the same queries, and these are exactly the total queries in $\mathrm{qptime}$.
2. On ordered databases with min and max, semipositive $\mathrm{datalog}^\neg$ also expresses exactly the total queries in $\mathrm{qptime}$.

## Depends on

- [Stratified Datalog with negation](../../datalog/stratified-datalog-with-negation.md)
- [Stratifications and the precedence graph of a Datalog program with negation](../../datalog/stratified-negation/stratifications-and-the-precedence-graph.md)
- [3-stable models of Datalog programs with negation](../../datalog/three-valued-stable-models.md)
- [Queries and query complexity classes](queries-and-query-complexity-classes.md)
- [Ordered databases](ordered-databases.md)

## Proof depends on

- [Fixpoint expresses the total qptime queries and while the total qpspace queries on ordered databases](fixpoint-and-while-on-ordered-databases.md)
- [The fixpoint queries: inflationary while, fixpoint logic and Datalog with negation are equivalent](fixpoint-queries.md)
- [Stratified Datalog with negation is strictly weaker than the fixpoint queries](stratified-datalog-is-weaker-than-fixpoint.md)
- [Well-founded semantics agrees with stratified semantics](../../datalog/well-founded-semantics-agrees-with-stratified-semantics.md)

## Expansion

- The source derives the theorem from Lemma 15.4.7, that semipositive $\mathrm{datalog}^\neg$ programs express precisely the fixpoint queries on ordered databases with min and max (p. 405), from Theorem 15.4.4, that the well-founded semantics of a $\mathrm{datalog}^\neg$ program is computed by a $\mathrm{while}^+$ program (p. 400), and from the characterization of the fixpoint queries on ordered databases. A good expansion adds pages for Lemma 15.4.7 and Theorem 15.4.4.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 15.4.8 and the sentences before it, pp. 405–406. The source states the theorem without totality and obtains it from the result of Chapter 17 that fixpoint expresses qptime on ordered databases (pp. 405–406); through the total form of that result, which this page lists under Proof depends on, it gives the total form stated here.
