# Dichotomy for unions of conjunctive queries on tuple-independent probabilistic databases

For every Boolean union of conjunctive queries $Q$ (equivalently, positive existential first-order sentence), let
$Q'$ be a ranked query lineage-equivalent to $Q$. If $Q'$ is safe, computing $p(Q)$ on tuple-independent probabilistic
databases takes polynomial time in the size of the database; if $Q'$ is unsafe, the problem is $\#P$-hard. Here $Q'$
is unsafe when some sequence of the source's rewrite rules turns it into an immediately unsafe query, and safe
otherwise. Inclusion–exclusion over the query's CNF lattice (skipping terms whose Möbius function vanishes) and
elimination of a separator variable are two of the steps of the evaluation algorithm on safe queries, alongside
independent joins and unions and ground base cases; they are not by themselves the safety test.

## Expansion

The remaining prerequisites are lineage equivalence and the construction of a ranked lineage-equivalent representative (Sections 2 and 4.1, Proposition 4.2); the construction and order of the CNF lattice, its Möbius function, and the resulting inclusion–exclusion identity (Section 4.2); and the deterministic, subquery, and shattering rewrites, including the nonzero Möbius coefficient condition for subquery rewrites and the shattering construction (Definition 4.13 and Section 2). The definition of unsafe queries still needs the reflexive transitive closure of those rewrites, including the zero-step case, to an immediately unsafe query; safety is the absence of such a sequence (Definition 4.14). The general hardness theorem for immediately unsafe queries (Theorem 4.5) is distinct from the existing hardness result for the single query $h_0$.

## Depends on


- [Tuple-independent probabilistic databases and query probability](tuple-independent-probabilistic-databases.md)
- [$\#P$-complete functions](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-pcomplete.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Positive relational algebra = unions of conjunctive queries = positive existential calculus](../relational-calculus/positive-relational-algebra-unions-of-conjunctive-queries-po.md)
- [Ranked queries](ranked-queries.md)
- [Separator variables for Boolean queries](separator-variables.md)
- [Immediately unsafe queries](immediately-unsafe-queries.md)

## Proof depends on


- [The non-hierarchical query R(x), S(x, y), T(y) is #P-hard](the-query-h0-is-sharp-p-hard.md)
- [Probability formula for eliminating a separator variable](separator-elimination-probability.md)

## Sources

- N. Dalvi and D. Suciu, "The dichotomy of probabilistic inference for unions of conjunctive queries", *Journal of the ACM* 59(6), Article 30, 2012, with theorem numbers as in the authors' copy <https://homes.cs.washington.edu/~suciu/jacm-dichotomy.pdf>: the abstract, Definition 4.4, Definition 4.14, Theorem 4.21 and Theorem 4.5.
