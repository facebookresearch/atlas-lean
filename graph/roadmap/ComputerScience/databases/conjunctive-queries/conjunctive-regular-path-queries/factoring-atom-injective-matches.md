# Factoring an atom-injective match through a quotient expansion

Fix a [conjunctive regular path query](crpqs-under-injective-semantics.md) $Q$. The target is either a graph database $G$ with a tuple of vertices $\bar v$, or a conjunctive query with its free tuple. The following are equivalent:

1. Some [ordinary expansion](crpq-expansion-profiles.md) of $Q$ has an [atom-injective homomorphism](atom-injective-homomorphisms-of-expansions.md) to the target.
2. Some [atom-injective expansion](atom-injective-quotients-of-expansions.md) of $Q$ has an injective homomorphism to the target.

In both cases the homomorphism sends the free tuple to the target tuple.

## Proof sketch

Given the map in the first condition, identify exactly the variables with equal images. Atom-injectivity permits these identifications, and the induced map on the quotient is injective. Conversely, compose the quotient map of an atom-injective expansion with the injective map in the second condition.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Expansion profiles of a conjunctive regular path query](crpq-expansion-profiles.md)
- [Atom-injective homomorphisms of expansions](atom-injective-homomorphisms-of-expansions.md)
- [Atom-injective expansions](atom-injective-quotients-of-expansions.md)

## Proof depends on

None beyond these definitions.

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), Lemma 4.4 and its proof in Appendix B.
