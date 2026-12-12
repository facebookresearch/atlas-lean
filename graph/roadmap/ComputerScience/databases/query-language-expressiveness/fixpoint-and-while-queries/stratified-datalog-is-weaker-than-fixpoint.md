# Stratified Datalog with negation is strictly weaker than the fixpoint queries

Every query expressible by a stratified $\mathrm{datalog}^\neg$ program is a fixpoint query, and some fixpoint query is not expressible by any stratified $\mathrm{datalog}^\neg$ program: the class of queries expressible by stratified $\mathrm{datalog}^\neg$ programs is strictly included in the fixpoint queries.

## Depends on

- [Stratified Datalog with negation](../../datalog/stratified-datalog-with-negation.md)
- [The fixpoint queries: inflationary while, fixpoint logic and Datalog with negation are equivalent](fixpoint-queries.md)

## Expansion

- The strict inclusion is shown with game trees: the fixpoint query $\mathrm{winning}$, on game graphs, is not equivalent to any stratified program, because distinguishing the source's game trees $G_{i,k}$ and $G'_{i,k}$ for large $i$ and $k$ needs more negations than a fixed stratified program applies (Section 15.4, pp. 397–400).

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 15.4.2 and the paragraph before it, p. 400.
