# Calvanese-De Giacomo-Lembo-Lenzerini-Rosati: DL-Lite query answering is first-order rewritable

In the description logics DL-Lite_R and DL-Lite_F under the unique name assumption, every union of conjunctive queries can be rewritten, from the query and the TBox, into a union of conjunctive queries evaluated over the ABox as a database, so certain answers have AC0 data complexity.

**Theorem (Calvanese, De Giacomo, Lembo, Lenzerini and Rosati, 2007).** Let $\mathcal{L}$ be $\text{DL-Lite}_{\mathcal{R}}$ or $\text{DL-Lite}_{\mathcal{F}}$, with the semantics of the source: interpretations satisfy the unique name assumption, so distinct individual names denote distinct objects (without it, $R(a, b), R(a, c)$ with $R$ functional would force $b$ and $c$ to be equal instead of making the knowledge base inconsistent). Certain answers of a query $q(\bar x)$ over $(\mathcal T, \mathcal A)$ are tuples of individual names of $\mathcal A$; if $(\mathcal{T}, \mathcal{A})$ is unsatisfiable, every tuple of individual names of the right arity is a certain answer. For every $\mathcal{L}$ TBox $\mathcal{T}$ and every union of conjunctive queries $q(\bar x)$ there is a union of conjunctive queries $q_{\mathcal{T}}(\bar x)$, computable from $\mathcal{T}$ and $q$, and there is a Boolean first-order query $\mathrm{incons}_{\mathcal{T}}$, computable from $\mathcal{T}$, such that for every ABox $\mathcal{A}$, viewed as a finite database:

1. $(\mathcal{T}, \mathcal{A})$ is unsatisfiable if and only if $\mathcal{A} \models \mathrm{incons}_{\mathcal{T}}$;
2. if $(\mathcal{T}, \mathcal{A})$ is satisfiable, the certain answers of $q$ over $(\mathcal{T}, \mathcal{A})$ are exactly the answers of $q_{\mathcal{T}}$ evaluated over $\mathcal{A}$.

Consequently satisfiability and query answering are in $\mathsf{AC}^0$ in data complexity, and satisfiability of $(\mathcal{T}, \mathcal{A})$ is decidable in time polynomial in its size.

## Expansion

The rewriting algorithm PerfectRef repeatedly applies positive inclusions of $\mathcal{T}$ backwards to query atoms and unifies atoms, producing finitely many conjunctive queries because no new variables or constants are introduced beyond a bounded set. Correctness is proved against the canonical model obtained by chasing $\mathcal{A}$ with the positive inclusions: certain answers equal answers on the canonical model, and each step of the chase is undone by one rewriting step. Negative inclusions and functionality assertions contribute only to $\mathrm{incons}_{\mathcal{T}}$, which checks for violations in the closure under positive inclusions.

Key unstated prerequisites needed before this node is ready for formalization:

- Syntax and semantics of $\text{DL-Lite}_{\mathcal{R}}$ and $\text{DL-Lite}_{\mathcal{F}}$ knowledge bases.
- The canonical (chase) model of a satisfiable DL-Lite knowledge base and its universality for unions of conjunctive queries.
- Termination and correctness of the PerfectRef rewriting algorithm.

## Depends on

- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)

## Proof depends on

- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [Open-world semantics and certain answers with nulls](../../bags-and-nulls/open-world-semantics-and-certain-answers-with-nulls.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)

## Sources

- D. Calvanese, G. De Giacomo, D. Lembo, M. Lenzerini and R. Rosati, "Tractable reasoning and efficient query answering in description logics: the DL-Lite family", Journal of Automated Reasoning 39(3) (2007), pp. 385–429, [doi:10.1007/s10817-007-9078-x](https://doi.org/10.1007/s10817-007-9078-x) (the PerfectRef rewriting and the first-order rewritability and complexity results for DL-Lite).
