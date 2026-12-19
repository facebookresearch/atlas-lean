# Atom-injective homomorphisms of expansions

Let $E(\bar y)$ be an [ordinary expansion](crpq-expansion-profiles.md) of a conjunctive regular path query, and let $G$ be a graph database with a designated tuple $\bar v$. A homomorphism $h$ from $E$ to $(G,\bar v)$ sends every labeled edge to an edge with the same label and sends $\bar y$ to $\bar v$ coordinate by coordinate. It is *atom-injective* if there exists an expansion profile producing $E$ such that $h(x)\ne h(y)$ for every pair of distinct atom-related variables $x,y$ for that profile. It is *injective* if it separates every pair of distinct variables of $E$.

For a [homomorphism to another conjunctive query](../conjunctive-queries-and-the-chandra-merlin-theor/hom.md), the target graph has its variables as vertices, its atoms as labeled edges and its free variables as the designated tuple.

## Depends on

- [Expansion profiles of a conjunctive regular path query](crpq-expansion-profiles.md)
- [Conjunctive-query homomorphism](../conjunctive-queries-and-the-chandra-merlin-theor/hom.md)
- [Graph databases and conjunctive regular path queries](crpqs-under-injective-semantics.md)

## Proof depends on

None (definition).

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), §2 (homomorphisms and designated tuples) and §2.2, immediately before Proposition 2.3.
