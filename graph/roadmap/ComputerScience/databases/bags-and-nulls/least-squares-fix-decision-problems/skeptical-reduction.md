# The skeptical ground-query reduction

For fixed flexible integrity constraints $IC$, let $\mathit{NE}(IC)$ be the databases with at least one least-squares fix. Let $\mathit{False}$ be a ground query false in every instance sharing the input database’s key values. Proposition 2 states a polynomial-time reduction from $\mathit{NE}(IC)$ to the complement of $\mathit{CQA}(\mathit{False},IC,\mathrm{Skeptical})$. Here a ground-query instance consists of a database and a proposed answer label, not just the database. Under skeptical semantics, $\mathrm{yes}$ is consistent when every least-squares fix satisfies the query; otherwise $\mathrm{no}$ is the consistent label.

## Expansion

The paragraph after Proposition 2 illustrates $\mathit{False}$ by testing for a key absent from the input. Appendix A.1 of the extended version uses the instance $(D,\mathrm{no})$ and asks whether there is a fix not satisfying $\mathit{False}$, but says that the answer is affirmative when the class of fixes is empty. The answer label in a proof of the reduction must be reconciled with Definition 4 and with the complement in Proposition 2. No corrected map is asserted here.

## Depends on

- [Fix existence, ground queries and skeptical consistent answers](../least-squares-fixes-of-numerical-databases.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

The remaining proof obligation is to identify the answer label for the reduction to the complement, as described above.

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [DBPL 2005](https://doi.org/10.1007/11601524_17), §4, Definitions 3(c) and 4, Proposition 2 and the paragraph after it, pp. 268–269; [arXiv:cs/0503032v3](https://arxiv.org/abs/cs/0503032v3), Appendix A.1, first part of the proof of Proposition 2.
