# Stratified and well-founded Datalog with negation express QPTIME on ordered databases

1. On ordered databases, stratified $\mathrm{datalog}^\neg$ and $\mathrm{datalog}^\neg$ under the well-founded semantics, whose answer is taken to be the positive portion of the well-founded model, express the same queries, and they express exactly $\mathrm{qptime}$.
2. On ordered databases with min and max, semipositive $\mathrm{datalog}^\neg$ also expresses exactly $\mathrm{qptime}$.

## Depends on

- [Stratified Datalog with negation](../../datalog/stratified-datalog-with-negation.md)
- [Stratifications and the precedence graph of a Datalog program with negation](../../datalog/stratified-negation/stratifications-and-the-precedence-graph.md)
- [Well-founded semantics agrees with stratified semantics](../../datalog/well-founded-semantics-agrees-with-stratified-semantics.md)
- [Queries and query complexity classes](queries-and-query-complexity-classes.md)
- [Ordered databases](ordered-databases.md)

## Proof depends on

- [Fixpoint expresses QPTIME and while expresses QPSPACE on ordered databases](fixpoint-and-while-on-ordered-databases.md)

## Expansion

- The source derives the theorem from Lemma 15.4.7, that semipositive $\mathrm{datalog}^\neg$ programs express precisely the fixpoint queries on ordered databases with min and max (p. 405), from Theorem 15.4.4, that the well-founded semantics of a $\mathrm{datalog}^\neg$ program is computed by a $\mathrm{while}^+$ program (p. 400), and from the characterization of the fixpoint queries on ordered databases.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 15.4.8 and the sentences before it, pp. 405–406.
