# Characterizing atom-injective containment by expansions

Let $Q_1,Q_2$ be [conjunctive regular path queries](crpqs-under-injective-semantics.md) over the same alphabet with free tuples of equal length. The following are equivalent:

1. $Q_1$ is contained in $Q_2$ under atom-injective semantics.
2. For every [atom-injective expansion](atom-injective-quotients-of-expansions.md) $F_1$ of $Q_1$, some [ordinary expansion](crpq-expansion-profiles.md) $E_2$ of $Q_2$ has an [atom-injective homomorphism](atom-injective-homomorphisms-of-expansions.md) to $F_1$.
3. For every such $F_1$, some atom-injective expansion $F_2$ of $Q_2$ has an injective homomorphism to $F_1$.

All maps preserve the free tuples in order. In particular, a counterexample is a *left* quotient expansion $F_1$ into which no ordinary expansion of the *right* query maps atom-injectively.

## Proof sketch

View $F_1$ as a graph database. Its identity map witnesses that its free tuple answers $Q_1$, so containment gives a match for $Q_2$ there. Conversely, for an answer to $Q_1$ on a database, take the injective match of a quotient expansion $F_1$ witnessing that answer. Composing it with the match in condition 2 gives an answer to $Q_2$. The factorization lemma identifies conditions 2 and 3.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Expansion profiles of a conjunctive regular path query](crpq-expansion-profiles.md)
- [Atom-injective expansions](atom-injective-quotients-of-expansions.md)
- [Homomorphisms of expansions](atom-injective-homomorphisms-of-expansions.md)

## Proof depends on

- [Atom-injective evaluation by ordinary expansions](atom-injective-evaluation-by-ordinary-expansions.md)
- [Atom-injective evaluation by quotient expansions](atom-injective-evaluation-by-quotient-expansions.md)
- [Factoring an atom-injective match through a quotient expansion](factoring-atom-injective-matches.md)

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), Proposition 4.6, the counterexample criterion after Example 4.7, and Appendix B.
