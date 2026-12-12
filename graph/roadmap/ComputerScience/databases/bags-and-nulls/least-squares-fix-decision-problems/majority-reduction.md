# The majority ground-query reduction

For fixed flexible integrity constraints $IC$, let $\mathit{NE}(IC)$ be the databases with at least one least-squares fix. Let $\mathit{True}$ be a ground query true in every instance sharing the input database’s key values. There is a polynomial-time reduction from $\mathit{NE}(IC)$ to the complement of $\mathit{CQA}(\mathit{True},IC,\mathrm{Majority})$. The target instance consists of a database and a proposed answer label. Under majority semantics, $\mathrm{yes}$ is consistent when strictly more least-squares fixes satisfy the query than fail it; otherwise $\mathrm{no}$ is the consistent label.

## Proof sketch

The proof uses $(D,\mathrm{no})$ for the input database $D$. The proposed negative answer to the always-true query is consistent exactly when the class of least-squares fixes is empty. Thus the reduction targets the complement of membership for that answer label. The paragraph after Proposition 2 illustrates the query by testing for a key present in the input.

## Depends on

- [Fix existence, ground queries and majority consistent answers](../least-squares-fixes-of-numerical-databases.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None beyond the definition of majority consistent answers for a ground query.

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [DBPL 2005](https://doi.org/10.1007/11601524_17), §4, Definitions 3(c) and 4, Proposition 2 and the paragraph after it, pp. 268–269; [arXiv:cs/0503032v3](https://arxiv.org/abs/cs/0503032v3), Appendix A.1, second part of the proof of Proposition 2.
