# Atom-injective evaluation by ordinary expansions

Let $Q$ be a [conjunctive regular path query](crpqs-under-injective-semantics.md) and let $G$ be a graph database over its alphabet. A tuple $\bar v$ of vertices is an answer to $Q$ on $G$ under atom-injective semantics if and only if there is an [ordinary expansion](crpq-expansion-profiles.md) $E$ of $Q$ and an [atom-injective homomorphism](atom-injective-homomorphisms-of-expansions.md) from $E$ to $G$ sending the free tuple of $E$ to $\bar v$.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Expansion profiles of a conjunctive regular path query](crpq-expansion-profiles.md)
- [Atom-injective homomorphisms of expansions](atom-injective-homomorphisms-of-expansions.md)

## Proof depends on

None beyond these definitions.

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), Proposition 2.3 and its proof in Appendix A.
