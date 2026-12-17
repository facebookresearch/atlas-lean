# Propositional reachability for database-manipulating systems is undecidable

Whether a database-manipulating system can ever make a given proposition true is undecidable, already when the schema has a binary relation and guards are unions of conjunctive queries, or when it has just two unary relations and guards are first-order.

**Theorem.** The propositional reachability problem for [database-manipulating systems](database-manipulating-systems.md) is undecidable. It remains undecidable for each of the following restricted classes of inputs:

1. DMSs whose schema contains a binary relation, even when all guards are unions of conjunctive queries (the construction uses one binary and three unary relations besides propositions);
2. DMSs whose schema consists of two unary relations besides propositions, with first-order guards.

Both cases reduce from control-state reachability of two-counter Minsky machines (Appendix D of the source). Consequently, model checking DMSs against the source's monadic second-order specification language is undecidable.

## Depends on


- [Database-manipulating systems](database-manipulating-systems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [MSO-FO model checking on infinite DMS runs](dms-mso-fo-model-checking.md)

## Proof depends on


- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [The unary DMS encoding preserves and reflects control-state reachability](dms-unary-counter-reachability.md)
- [An MSO-FO test for nonreachability on infinite DMS runs](dms-infinite-run-nonreachability.md)

## Expansion

Both reductions start from control-state reachability for a two-counter machine with both counters initially zero. The two-unary-relation case represents counter $i$ by the cardinality of $C_i$, using a fresh insertion for increment, a deletion for decrement, and a negated existence query with no free data variables for the zero test. The unary simulation gives the equivalence between machine reachability and reachability of the corresponding proposition along a finite DMS execution.

The binary UCQ case requires the initialization and the step-by-step simulation argument. A dedicated initial proposition is used before creating the common root marked by $\mathit{Zero}$ and the two endpoint markers $\mathit{Top}_1,\mathit{Top}_2$. Counter $i$ is the number of $\mathit{Succ}$ edges from the root to its endpoint. Increment appends an edge to a fresh value and moves the endpoint marker there; guarded decrement removes the last edge and moves the marker back; zero test uses $\mathit{Top}_i(u)\land\mathit{Zero}(u)$. The proof must verify that the guards are UCQs, that the actions preserve the chain representation and track the current control state by its proposition, and that the target proposition is reachable exactly when the machine reaches the target state.

For the model-checking consequence, the remaining bridge is the stuttering extension: add an action with guard $\mathit{true}$, no parameters or fresh inputs, and empty deletion and insertion sets. It leaves the database and history unchanged, so every finite execution extends to an infinite run, and erasing the added steps from any finite prefix preserves its endpoint and gives an execution of the original system. The infinite-run nonreachability test then gives the complement of the original finite reachability question; a decision procedure for model checking would therefore decide propositional reachability.

## Sources

- Parosh Aziz Abdulla, C. Aiswarya, Mohamed Faouzi Atig, Marco Montali and Othmane Rezine, "Recency-Bounded Verification of Dynamic Database-Driven Systems", in *Proceedings of the 35th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2016)*, ACM, 2016, pp. 195–210, <https://doi.org/10.1145/2902251.2902300>; read as the extended version arXiv:1604.03413v1, <https://arxiv.org/abs/1604.03413v1>: Theorem 4.1 (Section 4) and Appendix D ("Undecidability of Propositional Reachability"), in the numbering of that version.
