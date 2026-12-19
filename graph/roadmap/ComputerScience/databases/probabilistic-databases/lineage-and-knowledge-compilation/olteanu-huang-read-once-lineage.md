# Olteanu-Huang: hierarchical queries without self-joins have read-once lineage

The lineage of a hierarchical conjunctive query without self-joins on any database is equivalent to a read-once Boolean formula that can be computed in polynomial time, so its probability on tuple-independent databases follows in time linear in that formula.

**Theorem (Olteanu and Huang, 2008).** Let $Q$ be a fixed Boolean conjunctive query without self-joins (no relation symbol occurs twice) that is hierarchical: for any two variables $x, y$ of $Q$, the sets of atoms containing $x$ and containing $y$ are disjoint or one contains the other. For a database $D$, the lineage $\Phi_Q^D$ is the Boolean formula over one variable per tuple of $D$ obtained as the disjunction, over all valuations $\nu$ of $Q$ into $D$, of the conjunction of the variables of the tuples $\nu(\alpha)$; distinct tuples get distinct variables, the empty disjunction is the constant false and the empty conjunction the constant true. For every database $D$, $\Phi_Q^D$ is equivalent to a read-once formula (every variable occurs at most once), which can be constructed in time polynomial in $\lvert D \rvert$; consequently the probability of $Q$ on a tuple-independent database is computable in time linear in the size of that formula once it is built.

## Expansion

The read-once formula is built by recursion on the hierarchy: for a root variable $x$ occurring in all atoms of a connected component, the lineage is the disjunction over values $a$ of $x$ of the lineages of $Q[a/x]$, which mention pairwise disjoint sets of tuples because there are no self-joins; disconnected components are conjoined, again over disjoint tuple sets. Each step preserves read-onceness, and the probability of a read-once formula is computed bottom-up by $1 - \prod (1 - p)$ at disjunctions and $\prod p$ at conjunctions.

Key unstated prerequisites needed before this node is ready for formalization:

- Hierarchical conjunctive queries and their decomposition by root variables.
- Lineage formulas and read-once formulas.
- Probability computation for read-once formulas.

## Depends on

- [Hierarchical conjunctive queries](../hierarchical-conjunctive-queries.md)
- [Tuple-independent probabilistic databases and query probability](../tuple-independent-probabilistic-databases.md)

## Proof depends on

- [Hierarchical conjunctive queries](../hierarchical-conjunctive-queries.md)
- [Self-join-free conjunctive queries: polynomial time when hierarchical, #P-hard otherwise](../self-join-free-cqs-are-tractable-iff-hierarchical.md)
- [Tuple-independent probabilistic databases and query probability](../tuple-independent-probabilistic-databases.md)

## Sources

- D. Olteanu and J. Huang, "Using OBDDs for efficient query evaluation on probabilistic databases", Scalable Uncertainty Management (SUM 2008), Lecture Notes in Computer Science 5291, Springer, 2008, pp. 326–340, [doi:10.1007/978-3-540-87993-0_26](https://doi.org/10.1007/978-3-540-87993-0_26) (the theorem that hierarchical self-join-free conjunctive queries have read-once lineage computable in polynomial time).
