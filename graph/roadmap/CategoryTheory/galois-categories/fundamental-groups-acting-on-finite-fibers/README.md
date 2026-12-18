# Fundamental groups acting on finite fibers

A compact topological group acts as a fundamental group for a functor to finite sets when its fiber actions are natural, continuous, transitive on Galois objects and jointly faithful.

## Idea

For the usual action of a group on its coset sets, a single coset action can have a nontrivial kernel. Looking at a family of actions can distinguish elements that one permutation representation misses.

## Statements

- [The fundamental group condition on a system of actions (`CategoryTheory.PreGaloisCategory.IsFundamentalGroup`)](statement.md)

## In Mathlib

- Evaluation embeds the automorphism group as a closed subgroup of the product of the permutation groups of the fibers: [`CategoryTheory.PreGaloisCategory.autEmbedding_isClosedEmbedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Topology.lean#L103 "CategoryTheory.PreGaloisCategory.autEmbedding_isClosedEmbedding").
- For a fiber functor the induced group isomorphism is a homeomorphism: [`CategoryTheory.PreGaloisCategory.toAutMulEquiv_isHomeomorph`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/IsFundamentalgroup.lean#L275 "CategoryTheory.PreGaloisCategory.toAutMulEquiv_isHomeomorph").
