# Undecidability of atom-injective CRPQ containment

Given two [conjunctive regular path queries](crpqs-under-injective-semantics.md) $Q_1,Q_2$ over the same finite alphabet, with free tuples of equal length and atom languages given by regular expressions, no algorithm decides whether

$$
Q_1(G)^{a\text{-inj}}\subseteq Q_2(G)^{a\text{-inj}}\qquad\text{for every graph database }G.
$$

This remains undecidable when every regular expression in $Q_2$ is written without Kleene star and hence denotes a finite language. Both queries in the reduction are Boolean; the finite alphabet is allowed to depend on the instance.

## Proof sketch

Figueira and Romero start with a [Post correspondence instance](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md) whose tile words are nonempty. The [left query](left-query-of-the-post-correspondence-encoding.md) encodes sequences of tile indices and of letters on paths meeting at a common variable. The [path and cycle tests](post-correspondence-by-path-and-cycle-tests.md) miss a well-formed expansion exactly when there is a solution, and a [single finite-language right query](simulating-the-path-and-cycle-tests-by-one-query.md) simulates their disjunction on the left query's expansions. By the [containment criterion](atom-injective-containment-by-expansions.md), a solution therefore corresponds to **noncontainment**: some left atom-injective expansion admits no atom-injective match of an ordinary expansion of the right query.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Undecidability of Post correspondence](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Neary's five-pair construction](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-post-correspondence-problem-is-undecidable-f.md) for the nonempty-word restriction
- [The left query of the Post correspondence encoding](left-query-of-the-post-correspondence-encoding.md)
- [Encoding Post correspondence by path and cycle tests](post-correspondence-by-path-and-cycle-tests.md)
- [Simulating the path and cycle tests by one finite-language query](simulating-the-path-and-cycle-tests-by-one-query.md)
- [Characterizing atom-injective containment by expansions](atom-injective-containment-by-expansions.md)

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), §5, Theorem 5.2 and its proof sketch; Appendix D, full proof.
- Turlough Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), STACS 2015, §4, proof of Theorem 11: the displayed five pairs used in the reduction all have nonempty upper and lower words.
