# Spectral objects in a pretriangulated category

Let $C$ be preadditive and pretriangulated, with a zero object and additive shifts by all integers. A spectral object indexed by a category $I$ is a functor $W$ from its arrows and commutative squares to $C$, with maps $W(g)\to W(f)[1]$ natural in composable pairs $f,g$. For each pair the sequence $W(f)\to W(gf)\to W(g)\to W(f)[1]$, whose first two arrows come from the canonical squares, must be a distinguished triangle.

## Idea

An arrow in a filtration can be represented by its cone. For two successive arrows, the cones of the two arrows and their composite are the three vertices one expects from the octahedral axiom.

## Statements

- [Spectral objects in a pretriangulated category: definition](statement.md) (`CategoryTheory.Triangulated.SpectralObject`)

## In Mathlib

- [Use a t-structure and an object to produce an extended-integer-indexed spectral object (`CategoryTheory.Triangulated.TStructure.spectralObject`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/TStructure/SpectralObject.lean#L131 "CategoryTheory.Triangulated.TStructure.spectralObject")
