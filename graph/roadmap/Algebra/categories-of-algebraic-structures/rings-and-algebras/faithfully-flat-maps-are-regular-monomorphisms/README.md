# Faithfully flat maps are regular monomorphisms

Every faithfully flat ring homomorphism between commutative rings is a regular monomorphism in their category: it exhibits its domain as the equalizer of a parallel pair out of its codomain.

## Idea

The two maps into the self-pushout give an explicit witness. Their equalizer picks out exactly the elements descending to the base ring.

## Statements

- [Faithfully flat maps are regular monomorphisms — statement](statement.md) (`CommRingCat.isRegularMono_of_faithfullyFlat`)

## In Mathlib

- [Construct the equalizer witness from the self-pushout](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/EqualizerPushout.lean#L62 "CommRingCat.regularMonoOfFaithfullyFlat").
