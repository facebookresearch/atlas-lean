# Multiforks

In a multicospan diagram, each right-hand object receives two specified arrows from left-hand objects. A multifork is a cone on this diagram: an object with a map to every vertex such that, for each diagram arrow, composing the map to its source with that arrow gives the map to its target.

## Idea

A multifork can impose many equations on a family of maps, each comparing the two composites that reach the same right-hand object.

## Statements

- [A cone on a multicospan](a-cone-on-a-multicospan.md) — `CategoryTheory.Limits.Multifork`.

## In Mathlib

- [Finite walking multicospan categories](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/FiniteMultiequalizer.lean#L31 "CategoryTheory.Limits.WalkingMulticospan.instFinCategoryOfLOfDecidableEqR")
