# The majority ground-query reduction

Fix a database schema, flexible integrity constraints $IC$, and a ground Boolean query $\mathit{True}$ that is true on every instance of the schema. The query is fixed independently of the input database. Let $\mathit{NE}(IC)$ be the databases with at least one least-squares fix. There is a polynomial-time reduction from $\mathit{NE}(IC)$ to the complement of $\mathit{CQA}(\mathit{True},IC,\mathrm{Majority})$. A target instance consists of a database and a proposed answer label. Under majority semantics, $\mathrm{yes}$ is consistent when strictly more least-squares fixes satisfy the query than fail it; otherwise $\mathrm{no}$ is the consistent label.

## Proof sketch

The authors give the Boolean query with empty body as a fixed query true on every instance. Their proof maps $D$ to $(D,\mathrm{no})$. That negative answer is consistent for the always-true query exactly when there are no least-squares fixes. Thus $D$ belongs to $\mathit{NE}(IC)$ exactly when $(D,\mathrm{no})$ belongs to the complement of the target query problem.

## Depends on

- [Fix existence, ground queries and majority consistent answers](../least-squares-fixes-of-numerical-databases.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None beyond the definition of majority consistent answers for a ground query.

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [DBPL 2005](https://doi.org/10.1007/11601524_17), §4, Definitions 3(c) and 4 and Proposition 2, pp. 268–269; [arXiv:cs/0503032v3](https://arxiv.org/abs/cs/0503032v3), Appendix A.1, proof of Proposition 2.
- The same authors, [*The complexity and approximation of fixing numerical attributes in databases under integrity constraints*](https://doi.org/10.1016/j.is.2008.01.005), *Information Systems* (2008), §4; [authors’ text](https://www.scs.carleton.ca/~bertossi/papers/longIS07.pdf), Proposition 2 and the paragraph following its proof (the fixed true query).
