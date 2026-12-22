# Finiteness from integrality and local finite type

A scheme map $f:X→Y$ is finite exactly when it is integral and locally of finite type. For an affine open $U⊆Y$, finiteness requires its inverse image to be affine with section ring a finitely generated module over the sections on $U$. Integrality keeps the affineness condition but asks each element of that ring to satisfy a monic polynomial over the base ring. Local finite type asks for finite generation as an algebra on each affine chart of $X$ mapping into an affine chart of $Y$.

## Idea

Over an affine base, integrality puts monic equations on the algebra generators. With only finitely many generators these equations give finitely many monomials that span the whole algebra.

## Statements

- [Finiteness from integrality and local finite type](statement.md) — `AlgebraicGeometry.IsFinite.iff_isIntegralHom_and_locallyOfFiniteType`.

## In Mathlib

- [Integrality on rings of sections over affine opens, with affine inverse images](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Integral.lean#L33 "AlgebraicGeometry.IsIntegralHom")
- [When the inverse image of every affine open is affine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Affine.lean#L46 "AlgebraicGeometry.IsAffineHom")
- [Combining an affine source with a condition on the ring map of global sections over an affine target](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/AffineAnd.lean#L40 "AlgebraicGeometry.affineAnd")
