# The skeptical ground-query reduction

Fix a database schema, flexible integrity constraints $IC$, and a ground Boolean query $\mathit{False}$ that is false on every instance of the schema. The query is fixed independently of the input database. Let $\mathit{NE}(IC)$ be the databases with at least one least-squares fix. Proposition 2 states a polynomial-time reduction from $\mathit{NE}(IC)$ to the complement of $\mathit{CQA}(\mathit{False},IC,\mathrm{Skeptical})$. A target instance consists of a database and a proposed answer label. Under skeptical semantics, $\mathrm{yes}$ is consistent when every least-squares fix satisfies the query; otherwise $\mathrm{no}$ is the consistent label.

## Expansion

For a relation $R$ with a numerical attribute, the authors give a fixed Boolean query whose body contains $R(\ldots,x,\ldots)$ at that attribute and the two conditions $x=1$ and $x=2$. This query is false on every instance. A proof of the displayed reduction must specify the proposed answer label and establish membership in the complement in both directions.

## Depends on

- [Fix existence, ground queries and skeptical consistent answers](../least-squares-fixes-of-numerical-databases.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

The answer-label obligation is described above.

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [DBPL 2005](https://doi.org/10.1007/11601524_17), §4, Definitions 3(c) and 4 and Proposition 2, pp. 268–269; [arXiv:cs/0503032v3](https://arxiv.org/abs/cs/0503032v3), Appendix A.1, proof of Proposition 2.
- The same authors, [*The complexity and approximation of fixing numerical attributes in databases under integrity constraints*](https://doi.org/10.1016/j.is.2008.01.005), *Information Systems* (2008), §4; [authors’ text](https://www.scs.carleton.ca/~bertossi/papers/longIS07.pdf), Proposition 2 and the paragraph following its proof (the fixed false query).
