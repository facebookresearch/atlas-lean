# Fundamental groups acting on finite fibers

Let $C$ be a Galois category, $F$ a functor from $C$ to finite sets, and $G$ a compact topological group acting on each $F(X)$. The fundamental group condition requires four things. Each $F(f)$ is equivariant; every action on the discrete set $F(X)$ is continuous; for a Galois object $X$ and any two elements of $F(X)$, some element of $G$ takes the first to the second; and a group element fixing every point of every $F(X)$ must be the identity.

## Idea

For the usual action of a group on its coset sets, a single coset action can have a nontrivial kernel. Looking at a family of actions can distinguish elements that one permutation representation misses.

## Statements

- [The fundamental group condition on a system of actions (`CategoryTheory.PreGaloisCategory.IsFundamentalGroup`)](statement.md)

## In Mathlib

- Evaluation embeds the automorphism group as a closed subgroup of the product of the permutation groups of the fibers: [`CategoryTheory.PreGaloisCategory.autEmbedding_isClosedEmbedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Topology.lean#L103 "CategoryTheory.PreGaloisCategory.autEmbedding_isClosedEmbedding").
- For a fiber functor the induced group isomorphism is a homeomorphism: [`CategoryTheory.PreGaloisCategory.toAutMulEquiv_isHomeomorph`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/IsFundamentalgroup.lean#L275 "CategoryTheory.PreGaloisCategory.toAutMulEquiv_isHomeomorph").
