# Encoding Post correspondence by path and cycle tests

For a [Post correspondence instance](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md) with [nonempty tile words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), take its [left query $Q_1$](left-query-of-the-post-correspondence-encoding.md). Let $K_\circ$ be the union of the four [forbidden cycle-label languages](forbidden-labels-for-the-four-synchronization-tests.md) and $M_\to$ the union of the four forbidden path-label languages. Form the Boolean one-atom queries $C=(x\xrightarrow{K_\circ}x)$ and $P=(y\xrightarrow{M_\to}z)$, where $y,z$ are distinct variables. Their disjunction accepts a graph when either query accepts it.

For every [atom-injective expansion](atom-injective-quotients-of-expansions.md) $F$ of $Q_1$, $F$ is well-formed if and only if neither $C$ nor $P$ accepts $F$ under atom-injective semantics. The input instance has a solution if and only if $Q_1$ is **not** contained in $C\lor P$ under those semantics. The right side here is a disjunction of two queries, not yet a single CRPQ.

## Proof sketch

A well-formed expansion encodes a common index sequence whose upper and lower concatenations agree; a solution gives a well-formed expansion. The path and cycle tests recognize violations of the four synchronization conditions. Thus the expansions encoding solutions are exactly the counterexamples to containment in the disjunction.

## Depends on

- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [The left query of the Post correspondence encoding](left-query-of-the-post-correspondence-encoding.md)
- [Forbidden labels and well-formed expansions](forbidden-labels-for-the-four-synchronization-tests.md)
- [Atom-injective expansions](atom-injective-quotients-of-expansions.md)
- [Query evaluation and containment](crpqs-under-injective-semantics.md)

## Proof depends on

- [Characterizing atom-injective containment by expansions](atom-injective-containment-by-expansions.md)

## Expansion

For the solution correspondence, the construction must realize the prescribed variable identifications for a given solution as well as recover a nonempty sequence from any well-formed expansion. These are the two directions described just before the numbered well-formedness conditions in Appendix D.

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), §5, proof sketch of Theorem 5.2; Appendix D, construction of the two one-atom queries and Claim D.2.
