# Page terms from two connecting maps

Let $H$ be a spectral object in an abelian category. For three arrows $f,g,h$ composable in that order in its index category and an integer $n$, its term $E^n(f,g,h)$ is the middle homology of $H^{n-1}(h)\to H^n(g)\to H^{n+1}(f)$, with both arrows given by the connecting maps of $H$.

## Idea

If both connecting maps vanish, every class in the middle object survives. A nonzero incoming map identifies classes, while a nonzero outgoing map prevents some from being cycles.

## Statements

- [Page terms from two connecting maps: definition](statement.md) (`CategoryTheory.Abelian.SpectralObject.E`)

## In Mathlib

- [Successive differentials on page terms compose to zero (`CategoryTheory.Abelian.SpectralObject.d_d`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/SpectralObject/Differentials.lean#L93 "CategoryTheory.Abelian.SpectralObject.d_d")
- [An epimorphism criterion for the induced map between page terms (`CategoryTheory.Abelian.SpectralObject.epi_map`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/SpectralObject/EpiMono.lean#L42 "CategoryTheory.Abelian.SpectralObject.epi_map")
- [Identify the homology of consecutive differentials with the next term (`CategoryTheory.Abelian.SpectralObject.dHomologyIso`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/SpectralObject/Homology.lean#L154 "CategoryTheory.Abelian.SpectralObject.dHomologyIso")
