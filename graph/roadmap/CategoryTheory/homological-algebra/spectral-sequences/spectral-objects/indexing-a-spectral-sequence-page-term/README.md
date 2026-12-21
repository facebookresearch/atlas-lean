# Indexing a spectral sequence page term

Let $H$ be a spectral object in an abelian category with a preordered index type. Fix spectral sequence indexing data, an integer starting page $r_0$, an integer page $r\ge r_0$, and a position $k$ in its indexing type. The data specify a cohomological degree $n=\mathrm{deg}(k)$ and indices $i_0(r,k)\le i_1(k)\le i_2(k)\le i_3(r,k)$. The page object assigned to $k$ is the degree-$n$ middle homology term $E^n$ of $H$ for those three consecutive order arrows.

## Idea

Fixing the position fixes the middle interval. A larger page can change which classes survive by widening the window of incoming or outgoing differentials without changing that interval.

## Statements

- [Indexing a spectral sequence page term: definition](statement.md) (`CategoryTheory.Abelian.SpectralObject.SpectralSequence.pageX`)

## In Mathlib

- [Extra indexing conditions for computing the first page (`CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore.HasFirstPageComputation`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/SpectralObject/FirstPage.lean#L46 "CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore.HasFirstPageComputation")
- [Specify the degrees and index windows used to extract the pages (`CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/SpectralObject/HasSpectralSequence.lean#L66 "CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore")
