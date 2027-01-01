# Bounded-below complexes of injectives are K-injective

Let $I$ be an integer-graded cochain complex in an abelian category, and let $d$ be an integer.
Suppose $I^n$ is [injective](../../resolutions-and-derived-functors/projective-and-injective-resolutions/injective-objects-by-extension/statement.md) for every $n$ and is a zero object for $n<d$.
Then $I$ is [K-injective](../homotopy-category-of-complexes/homotopically-injective-complexes/the-k-injective-condition.md): every cochain map from an acyclic complex to $I$ is homotopic to zero.

## Sources

- The mathlib Community, *mathlib4*, [`CochainComplex.isKInjective_of_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory/KInjective.lean#L133 "CochainComplex.isKInjective_of_injective") at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
