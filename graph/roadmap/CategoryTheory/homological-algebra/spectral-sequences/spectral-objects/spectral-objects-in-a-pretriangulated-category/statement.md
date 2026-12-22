# Spectral objects in a pretriangulated category: definition

Let $C$ be preadditive and pretriangulated, with a zero object and additive shifts by all integers. A spectral object indexed by a category $I$ is a functor $W$ from its arrows and commutative squares to $C$, with maps $W(g)\to W(f)[1]$ natural in composable pairs $f,g$. For each pair the sequence $W(f)\to W(gf)\to W(g)\to W(f)[1]$, whose first two arrows come from the canonical squares, must be a distinguished triangle.

Source: Mathlib, [`CategoryTheory.Triangulated.SpectralObject`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/SpectralObject.lean#L43 "CategoryTheory.Triangulated.SpectralObject").
