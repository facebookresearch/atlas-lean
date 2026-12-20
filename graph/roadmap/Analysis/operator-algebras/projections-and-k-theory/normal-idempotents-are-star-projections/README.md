# Normal idempotents are star projections

Let $A$ be a possibly nonunital topological star ring with a compatible complex module structure and nonunital continuous functional calculus for normal elements. An element $p$ is a star projection if and only if $pp=p$ and $p$ commutes with its adjoint $p^{\ast}$. A star projection is a self-adjoint idempotent.

## Idea

Idempotence alone need not give an orthogonal projection. Within this calculus the added commutation with the adjoint suffices for self-adjointness.

## Statements

- [Normality characterises the self-adjoint idempotents](normality-characterises-the-self-adjoint-idempot.md) (`isStarProjection_iff_isIdempotentElem_and_isStarNormal`)

## In Mathlib

- [Recognising idempotents through their quasispectrum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Projection.lean#L23 "isIdempotentElem_iff_quasispectrum_subset") (`Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Projection`)
