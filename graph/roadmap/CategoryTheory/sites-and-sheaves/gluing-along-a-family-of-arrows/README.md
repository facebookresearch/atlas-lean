# Gluing along a family of arrows

Let P be a type-valued presheaf and πᵢ:Xᵢ → B any family in its index category. P satisfies the sheaf condition on the presieve of these arrows exactly when every choice of sections on the Xᵢ agreeing on all common refinements has a unique section on B restricting to them.

## Idea

Using two maps from a common domain avoids choosing pullbacks: their composites to B only need to be equal.

## Statements

- [Gluing along a family of arrows](statement.md) — `CategoryTheory.Presieve.isSheafFor_arrows_iff`.

## In Mathlib

- [Comparing the family condition with the one for a coproduct map — `CategoryTheory.Presieve.isSheafFor_sigmaDesc_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/CoproductSheafCondition.lean#L83 "CategoryTheory.Presieve.isSheafFor_sigmaDesc_iff")
- [The equalizer test for a sieve of arrows — `CategoryTheory.Equalizer.Sieve.equalizer_sheaf_condition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/EqualizerSheafCondition.lean#L153 "CategoryTheory.Equalizer.Sieve.equalizer_sheaf_condition")
