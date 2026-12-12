/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.AmadioCardelli

/-!
# Tests for recursive types and their trees

* Type substitution under a nested `mu` leaves the inner bound variable alone, shifts the
  substituted type, and lowers free variables.
* Unfolding a recursive type substitutes the type itself for the bound variable.
* The rank of each label.
* The single-node tree labeled `Label.bot` satisfies the three `Tree` conditions.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.AmadioCardelli.Tests

/-! ### Type substitution -/

/-- The inner bound variable of `μt. t` is kept. -/
example : Ty.subst (.mu (.var 0)) .bot = .mu (.var 0) := by decide

/-- The outer variable under `mu` is replaced. -/
example : Ty.subst (.mu (.arr (.var 1) (.var 0))) .bot =
    .mu (.arr .bot (.var 0)) := by decide

/-- Unfolding `μt. t → ⊤` gives `(μt. t → ⊤) → ⊤`. -/
example : Ty.unfold (.arr (.var 0) .top) =
    .arr (.mu (.arr (.var 0) .top)) .top := by decide

/-! ### Labels -/

/-- The arrow label has rank `2`. -/
example : Label.arr.rank = 2 := rfl

/-- The bottom, top and variable labels have rank `0`. -/
example : Label.bot.rank = 0 ∧ Label.top.rank = 0 ∧ (Label.var 3).rank = 0 := ⟨rfl, rfl, rfl⟩

/-! ### Trees -/

/-- The single-node tree labeled `Label.bot`. -/
def botTree : Tree where
  label p := if p = [] then some .bot else none
  nonempty := by simp
  prefix_closed := by
    intro p q h
    by_cases hpq : p ++ q = []
    · have hp : p = [] := (List.append_eq_nil_iff.mp hpq).1
      simp [hp]
    · simp [hpq] at h
  children := by
    intro p l hl i
    by_cases hp : p = []
    · subst hp
      simp only [ite_true] at hl
      obtain rfl := Option.some.inj hl
      simp [Label.rank]
    · simp [hp] at hl

/-- `botTree` labels only the root path, with `Label.bot`. -/
example : botTree.label [] = some .bot := rfl

/-- `botTree` has no children: the root's label has rank `0`. -/
example : botTree.label [0] = none := rfl

end Cslib.Languages.LambdaCalculus.AmadioCardelli.Tests
