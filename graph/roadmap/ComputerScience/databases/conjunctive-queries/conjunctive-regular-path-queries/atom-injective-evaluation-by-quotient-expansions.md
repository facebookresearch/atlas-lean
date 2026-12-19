# Atom-injective evaluation by quotient expansions

Let $Q$ be a [conjunctive regular path query](crpqs-under-injective-semantics.md), $G$ a graph database over its alphabet, and $\bar v$ a tuple of vertices. Then $\bar v$ is an answer to $Q$ on $G$ under atom-injective semantics if and only if there exists an [atom-injective expansion](atom-injective-quotients-of-expansions.md) $F$ of $Q$ with an [injective homomorphism](atom-injective-homomorphisms-of-expansions.md) to $G$ that sends its free tuple to $\bar v$. The map out of $F$ is injective on all its variables, not just on the individual atom expansions.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Atom-injective expansions](atom-injective-quotients-of-expansions.md)
- [Homomorphisms of expansions](atom-injective-homomorphisms-of-expansions.md)

## Proof depends on

- [Atom-injective evaluation by ordinary expansions](atom-injective-evaluation-by-ordinary-expansions.md)
- [Factoring an atom-injective match through a quotient expansion](factoring-atom-injective-matches.md)

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), Corollary 4.5, following Proposition 2.3 and Lemma 4.4.
