# Total complexes of bicomplexes

For a bicomplex in a preadditive category, fix a compatible total shape with a total-degree function and signs for the two directions. Assume decidable equality of total degrees and existence of the required coproducts. The term in degree $n$ is the coproduct over bidegrees of total degree $n$. Its differential is the sum of the two signed maps induced by the horizontal and vertical differentials.

## Idea

The component differentials in a complex of complexes commute. The signs in the total differential make the two mixed terms cancel on squaring.

## Statements

- [Total complexes of bicomplexes — definition](statement.md) (`HomologicalComplex₂.total`)

## In Mathlib

- [Specify how degrees and differential signs combine (`TotalComplexShape`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ComplexShapeSigns.lean#L41 "TotalComplexShape")
- [Regard the bicomplex as a complex in a category of complexes (`HomologicalComplex₂`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalBicomplex.lean#L37 "HomologicalComplex₂")
- [Compare summands after shifting the first complex direction (`HomologicalComplex₂.totalShift₁XIso`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/TotalComplexShift.lean#L124 "HomologicalComplex₂.totalShift₁XIso")
- [Interchange the two directions of totalisation (`HomologicalComplex₂.totalFlipIso`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/TotalComplexSymmetry.lean#L112 "HomologicalComplex₂.totalFlipIso")
