# Undecidability of atom-injective CRPQ containment

Figueira and Romero state the following as Theorem 5.2. Given two [conjunctive regular path queries](crpqs-under-injective-semantics.md) $Q_1,Q_2$ over the same finite alphabet, with free tuples of equal length and atom languages given by regular expressions, no algorithm decides whether

$$
Q_1(G)^{a\text{-inj}}\subseteq Q_2(G)^{a\text{-inj}}\qquad\text{for every graph database }G.
$$

Their statement includes both unrestricted CRPQs and the case in which every regular expression in $Q_2$ is written without Kleene star and hence denotes a finite language.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Undecidability of Post correspondence](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Neary's five-pair construction](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-post-correspondence-problem-is-undecidable-f.md) for the nonempty-word restriction
- [Characterizing atom-injective containment by expansions](atom-injective-containment-by-expansions.md)

## Expansion

The strategy in §5 is to turn a Post correspondence instance with nonempty tile words into two Boolean queries. Their common alphabet may depend on the instance, and the right query must use only finite languages. The intended direction is **solution if and only if noncontainment**.

The expansion criterion specifies exactly what a counterexample to containment would be: an [atom-injective expansion](atom-injective-quotients-of-expansions.md) of the left query into which no [ordinary expansion](crpq-expansion-profiles.md) of the right query [maps atom-injectively](atom-injective-homomorphisms-of-expansions.md). It does not supply the reduction. A proof by this route still requires a justified construction that produces such a counterexample for every solvable instance and recovers a solution from every such counterexample. The path and cycle tests of Appendix D are not taken as proof dependencies here.

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), Proposition 4.6 for the expansion criterion; Theorem 5.2 in §5 for the stated undecidability result and Appendix D for the proposed reduction.
- Turlough Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), STACS 2015, §4, proof of Theorem 11: the displayed five pairs used in the reduction all have nonempty upper and lower words.
