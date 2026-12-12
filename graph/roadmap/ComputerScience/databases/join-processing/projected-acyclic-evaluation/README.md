# Projected acyclic query evaluation

[Yannakakis’ algorithm](../yannakakis-algorithm-for-acyclic-join-queries.md) computes a projection of an acyclic join in time polynomial in the sizes of the schema, the input and the projected output. After reducing the relations, it eliminates leaves of a join tree rather than forming the entire join before projecting.

- [Leaf elimination for a projected join](leaf-elimination.md): which attributes a child sends to its parent.
- [Subtree projection before leaf removal](subtree-projection.md): what the child's relation represents at that point.

## What a prefix-search bound would need

The [prefix enumerator](../projected-cq-prefix-enumeration-and-correctness.md) is a different algorithm. Its proposed target is to compute the [distinct answers](../../conjunctive-queries/answers-of-a-conjunctive-query.md) $Q(D)$ of a [safe](../../conjunctive-queries/safe.md), [acyclic](../characterizations-of-acyclic-database-schemas.md) conjunctive query $Q$ on a finite instance $D$, including [heads with variables and constants](../../conjunctive-queries/answers-2.md). Given a join tree of size polynomial in the encoded query size, the target is total time polynomial in $\lVert Q\rVert+\lVert D\rVert+\lVert Q(D)\rVert$, not a delay bound or time linear in the output.

The search first tests whether there is an answer. It extends retained prefixes of distinct head variables by values from the [database active domain](../../conjunctive-queries/database-active-domain.md), testing whether the residual Boolean query has an answer. A running-time argument would need to justify which prefixes are retained and the proposed [bound on attempted extensions](../attempted-extension-bound-for-projected-prefix-search.md): at most $1+hAR$ Boolean tests for $h$ distinct head variables, $A$ active-domain values and $R$ distinct answers, including the initial test and failed extensions. It would also have to combine that count with [polynomial-time Boolean evaluation](../yannakakis-algorithm-for-acyclic-join-queries.md) and account for building and filtering residual instances, comparing tuples, handling the active domain and writing the output in the [word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md). Gottlob, Leone and Scarcello do not give this analysis.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf#page=136), Addison-Wesley, 1995, Corollary 6.4.6 and its proof, p. 134.
- G. Gottlob, N. Leone and F. Scarcello, [*Hypertree Decompositions and Tractable Queries*](https://arxiv.org/pdf/cs/9812022v1), §1.2(1), (3), p. 2 (Boolean evaluation and the output-polynomial result credited to Yannakakis); Theorem 4.7, p. 17 (a supplied decomposition of fixed positive width).
