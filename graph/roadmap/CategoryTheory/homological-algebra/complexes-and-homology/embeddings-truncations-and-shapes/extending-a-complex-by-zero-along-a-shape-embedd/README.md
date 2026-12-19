# Extending a complex by zero along a shape embedding

Let $e$ embed one complex shape in another, and let the coefficient category have a zero object and zero morphisms. Extending a complex along $e$ puts its original terms and differentials at their image degrees and zero objects elsewhere. Differentials with an endpoint outside the image are zero.

## Idea

For a complex on a finite interval this is the familiar way to view it as an unbounded complex without adding any new terms. Restriction in the other direction needs the embedding to reflect the shape relation.

## Statements

- [Extending a complex by zero along a shape embedding — definition](statement.md) (`HomologicalComplex.extend`)

## In Mathlib

- [Identify homology at an image degree before and after extension (`HomologicalComplex.extendHomologyIso`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Embedding/ExtendHomology.lean#L316 "HomologicalComplex.extendHomologyIso")
- [Extend a chain homotopy along the embedding (`Homotopy.extend`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Embedding/ExtendHomotopy.lean#L70 "Homotopy.extend")
- [Compare maps of extensions with maps satisfying the lifting condition (`ComplexShape.Embedding.homEquiv`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Embedding/HomEquiv.lean#L208 "ComplexShape.Embedding.homEquiv")
- [Extend a splitting of a short complex degreewise (`ComplexShape.Embedding.splittingExtend`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Embedding/Splitting.lean#L29 "ComplexShape.Embedding.splittingExtend")
