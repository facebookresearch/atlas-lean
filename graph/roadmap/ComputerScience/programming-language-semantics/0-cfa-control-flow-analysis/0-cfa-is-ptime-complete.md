# Van Horn–Mairson: 0-CFA is PTIME-complete

Context-insensitive control-flow analysis is inherently sequential: deciding the 0-CFA flow question is complete for polynomial time, already for linear programs where the analysis is exact.

**Theorem (Van Horn and Mairson, 2008).** Consider $0$-CFA, the context-insensitive control-flow analysis that computes the least solution of the standard flow constraints, ignoring calling context. The decision problem that takes an untyped lambda term, a labelled subterm and an abstract closure and asks whether the least solution assigns that closure to that subterm is complete for polynomial time under logarithmic-space reductions. Hardness holds already for linear terms, that is, terms in which every bound variable occurs exactly once, and on such terms $0$-CFA is exact, agreeing with the evaluation of the program. Consequently $0$-CFA is not parallelizable unless $\mathrm{P} = \mathrm{NC}$.

## Expansion

Membership in polynomial time is the standard cubic-time computation of the least solution. Hardness is proved by encoding the circuit value problem: Boolean gates are simulated by linear lambda terms, and the flow of closures through the term computes the value of the circuit, with exactness guaranteed by linearity.

A formalization needs the constraint system and its least solution, the encoding of circuits as linear terms, and a proof that on linear terms the analysis coincides with evaluation.

Key unstated prerequisites needed before this node is ready for formalization:

- The $0$-CFA constraint system and the polynomial-time computation of its least solution.
- Exactness of $0$-CFA on linear terms.
- An encoding of the circuit value problem as linear lambda terms with the corresponding flow question.

## Depends on

- [The cubic algorithm computes the least solution of closure analysis](solve-constraints.md)
- [The least solution lies below every solution](least-solution-le.md)

## Proof depends on

- [The cubic algorithm computes the least solution of closure analysis](solve-constraints.md)
- [The least solution lies below every solution](least-solution-le.md)

## Sources

- D. Van Horn and H. G. Mairson, Flow analysis, linearity, and PTIME, Static Analysis Symposium (SAS 2008), Lecture Notes in Computer Science 5079, Springer, 255–269, [https://doi.org/10.1007/978-3-540-69166-2_17](https://doi.org/10.1007/978-3-540-69166-2_17) (main theorem).
