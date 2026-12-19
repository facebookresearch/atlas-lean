# Restriction of scalars for module presheaves

A map of ring presheaves $R\to S$ induces a functor from presheaves of $S$-modules to presheaves of $R$-modules. It restricts scalars at each object and keeps the underlying additive restrictions and maps.

## Idea

Naturality of the coefficient map ensures that changing scalars is compatible with every restriction.

## Statements

- [Restriction of scalars for module presheaves — definition](statement.md) (`PresheafOfModules.restrictScalars`)

## In Mathlib

- [Change sheaf coefficients without changing the underlying sheaf of groups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Sheaf/ChangeOfRings.lean#L34 "SheafOfModules.restrictScalars")
