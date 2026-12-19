# Supported certain answers in data exchange

A supported solution ties each existential witness to the rule and the values on its frontier. Once these choices are fixed, the solution must be minimal: it may not contain facts that could be removed while still satisfying the resulting dependencies. A tuple is a supported certain answer if the query returns it in every such solution.

## From dependencies to query answers

- [Data exchange settings](data-exchange-setting.md)
- [Existential choices for frontier tuples](existential-choice.md)
- [Coherent ground dependencies](coherent-grounding.md)
- [Supported solutions](supported-solution.md)
- [Supported certain answers](supported-certain-answers.md)
- [The supported-answer membership problem](supported-answer-membership.md)

## Finite multiplication tables and undecidability

- [Undecidability of extending a partial multiplication table to a finite semigroup](finite-semigroup-embedding.md)
- [A first-order test for a semigroup table](semigroup-table-test.md)

Calautti, Greco, Molinaro and Trubitsyna state in Theorem 6 that there is a fixed setting with only tuple-generating target dependencies and a fixed first-order query for which supported-answer membership is undecidable. Their reduction encodes a partial product $f$ by the source facts $F(a,b,c)$ with $f(a,b)=c$, copies them into a target relation $G$, and uses a target rule to generate further triples. The authors assert that the partial table has a finite semigroup extension exactly when the empty tuple is **not** a supported certain answer to their Boolean query. They describe this query as testing for failure of the semigroup conditions; the sentence displayed by Hernich, Libkin and Schweikardt tests for their satisfaction.

## Weak acyclicity and positive queries

- [Three-colorability as failure of supported certainty](three-coloring-counterexample.md)
- [A coNP-hard supported-answer problem with no target dependencies](conp-hardness.md)

Calautti et al. distinguish an upper bound for **every** fixed weakly acyclic setting and fixed first-order target query (Theorem 7: membership is in coNP) from a lower bound for **some** such pair (Theorem 8). Weak acyclicity is a condition on the graph of positions of the target tuple-generating dependencies: no cycle traverses a special edge. For positive queries, meaning unions of conjunctive queries, the authors show that supported and classical certain answers coincide for every source database, without a weak acyclicity assumption (Theorem 3).

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, [“Querying Data Exchange Settings Beyond Positive Queries”](https://doi.org/10.1017/S1471068423000339), *Theory and Practice of Logic Programming* **24** (2024), 250–278, §§2–4, Definitions 1–6 and Theorems 3, 6–8; also [arXiv:2307.03071v1](https://arxiv.org/abs/2307.03071v1).
- A. Hernich, L. Libkin and N. Schweikardt, “Closed World Data Exchange,” *ACM Transactions on Database Systems* **36** (2011), Article 14, §4.2 and Appendix C, proof of Proposition 6.1 ([open author version](https://www.pure.ed.ac.uk/ws/files/17831502/Hernich_Libkin_ET_AL_2011_Closed_World_Data_Exchange.pdf)).
