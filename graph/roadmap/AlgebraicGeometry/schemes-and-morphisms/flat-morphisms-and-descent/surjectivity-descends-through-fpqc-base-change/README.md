# Surjectivity descends through fpqc base change

Let $f:X→Y$ and $g:Y′→Y$ be scheme morphisms. Suppose $g$ is flat on local rings, surjective on points, and quasi-compact (the inverse image of every quasi-compact open is quasi-compact). If the projection $X×_Y Y′→Y′$ is surjective on points, so is $f$.

## Idea

Changing the base along a surjective morphism cannot hide a point missed by the original map. The fpqc descent statement records this test in the language of properties of morphisms.

## Statements

- [Descent of surjectivity](descent-of-surjectivity.md) — `AlgebraicGeometry.Flat.surjective_descendsAlong_surjective_inf_flat_inf_quasicompact`.

## In Mathlib

- [A descent criterion from affine tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Descent.lean#L61 "AlgebraicGeometry.IsZariskiLocalAtTarget.descendsAlong")
- [Descent of smoothness along the same base changes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/LocalFlatDescent.lean#L40 "AlgebraicGeometry.instDescendsAlongSchemeSmoothMinMorphismPropertySurjectiveFlatQuasiCompact")
- [Surjectivity of a morphism on points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/UnderlyingMap.lean#L57 "AlgebraicGeometry.Surjective")
