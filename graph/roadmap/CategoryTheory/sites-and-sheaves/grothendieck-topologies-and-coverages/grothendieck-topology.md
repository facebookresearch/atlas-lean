# Grothendieck topologies

A sieve on an object X of a category C is a collection of morphisms with target X
closed under precomposition. A Grothendieck topology assigns to each X a collection
J(X) of covering sieves satisfying three axioms:

1. The maximal sieve covers X.
2. Pullback of a covering sieve along any morphism Y → X covers Y.
3. If S covers X and a sieve T on X pulls back to a covering sieve along every
   morphism in S, then T covers X.

The pair (C,J) is a site. The sieve formulation treats covers without assuming that
C has a particular choice of finite products or pullbacks.

## Sources

- The mathlib Community, *mathlib4*, pinned revision
  [fc4f59e5](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Grothendieck.lean),
  `CategoryTheory.GrothendieckTopology` and its three covering-sieve axioms.
