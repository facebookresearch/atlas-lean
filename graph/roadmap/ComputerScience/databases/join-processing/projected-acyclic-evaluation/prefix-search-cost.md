# Running-time obligation for projected prefix search

Does the [prefix enumerator](../projected-cq-prefix-enumeration-and-correctness.md) compute the distinct answers $Q(D)$ of a safe acyclic conjunctive query $Q$ on a finite instance $D$ in time polynomial in $\lVert Q\rVert+\lVert D\rVert+\lVert Q(D)\rVert$, given a join tree of size polynomial in $\lVert Q\rVert$? Here the three sizes are the encoded sizes of the query, database and output relation. This is a total-time target, not a linear-output or delay bound.

## Expansion

The proposed search first tests whether there is an answer. It extends retained prefixes of the distinct head variables by active-domain values, keeping an extension only if its residual Boolean query is nonempty. A source for the proposed bound must justify the prefix invariant and the proposed limit of $1+hAR$ Boolean tests, where $h$ is the number of distinct head variables, $A$ the active-domain size and $R$ the number of distinct answers. The count includes the initial test and unsuccessful extensions. It must also account for constructing and filtering the residual instances, comparing tuples, handling the active domain and writing the output. The intended argument combines that call count with a polynomial-time Boolean evaluator; an output-polynomial algorithm for the same answers does not by itself establish this argument.

## Depends on

- [Projected CQ prefix enumeration and correctness](../projected-cq-prefix-enumeration-and-correctness.md)
- [Range restriction](../../conjunctive-queries/safe.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Answers for heads with variables and constants](../../conjunctive-queries/answers-2.md)
- [Database active domain](../../conjunctive-queries/database-active-domain.md)
- [Characterizations of acyclic database schemas](../characterizations-of-acyclic-database-schemas.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Projected CQ prefix enumeration and correctness](../projected-cq-prefix-enumeration-and-correctness.md)
- [Attempted-extension bound for projected prefix search](../attempted-extension-bound-for-projected-prefix-search.md)
- [Yannakakis' algorithm for acyclic join queries](../yannakakis-algorithm-for-acyclic-join-queries.md) (Boolean evaluation of the residual queries)

## Sources

- G. Gottlob, N. Leone and F. Scarcello, [*Hypertree Decompositions and Tractable Queries*](https://arxiv.org/pdf/cs/9812022v1), §1.2(1), (3), p. 2. Item (1) gives polynomial-time Boolean evaluation; item (3) credits Yannakakis for the non-Boolean output-polynomial result. Neither gives this prefix-search cost analysis. Theorem 4.7, p. 17, concerns a supplied bounded-width hypertree decomposition, not the prefix search.
