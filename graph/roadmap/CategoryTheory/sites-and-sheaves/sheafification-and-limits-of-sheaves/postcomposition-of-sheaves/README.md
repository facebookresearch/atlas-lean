# Postcomposition of sheaves

Let J be a topology on C and F:A → B a functor. Assume postcomposing the underlying presheaf of any A-valued J-sheaf with F gives a B-valued J-sheaf. There is then a functor between the sheaf categories sending each sheaf to this composite and applying F componentwise to maps.

## Idea

The sections acquire new coefficients, while the base category and its covering sieves do not change.

## Statements

- [Postcomposition of sheaves](statement.md) — `CategoryTheory.sheafCompose`.

## In Mathlib

- [An adjunction between functors changing sheaf coefficients — `CategoryTheory.Sheaf.adjunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Adjunction.lean#L47 "CategoryTheory.Sheaf.adjunction")
