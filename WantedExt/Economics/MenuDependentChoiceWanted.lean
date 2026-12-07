/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Preference.Basic
public import Domains.Economics.Preference.ContractionConsistency

@[expose] public section

namespace MathlibExt.Economics.MenuDependentChoiceWanted

/-- The menu-dependent choice rule on `Fin 3`, where `0`, `1`, and `2` represent
`x`, `y`, and `z`. The rule returns the empty set on the empty menu. -/
noncomputable def menuDependentChoice (B : Set (Fin 3)) : Set (Fin 3) := by
  classical
  exact if B = {0, 1, 2} then {0}
    else if B = {0, 1} then {1}
    else if B = {0, 2} then {0}
    else if B = {1, 2} then {1}
    else B

/-- **A menu-dependent choice rule that is not rationalizable.** On the three distinct
alternatives `x = 0`, `y = 1`, and `z = 2` in `Fin 3`, the full menu chooses `x`,
`{x, y}` chooses `y`, `{x, z}` chooses `x`, `{y, z}` chooses `y`, and each singleton
chooses its own element. Every nonempty menu has a nonempty choice contained in it.
The rule violates contraction consistency: `x` is chosen from the full menu and
belongs to `{x, y}`, but is not chosen from `{x, y}`. Consequently, no complete and
transitive preference has this rule as its maximal-element correspondence on every
nonempty menu.

Source: Ariel Rubinstein, *Lecture Notes in Microeconomic Theory*, Princeton
University Press (2006), Lecture 3 (Choice), “Violation of condition ∗” (the
second-best procedure), <https://assets.press.princeton.edu/rubinstein/lecture3.pdf>.
The source gives the contraction-consistency counterexample; non-rationalizability
is its consequence using `Preference.maximal_eq_choice` and
`Preference.choice_inter_subset_choice`. -/
theorem_wanted menuDependentChoice_not_rationalizable :
    menuDependentChoice {0, 1, 2} = {0} ∧
    menuDependentChoice {0, 1} = {1} ∧
    menuDependentChoice {0, 2} = {0} ∧
    menuDependentChoice {1, 2} = {1} ∧
    (∀ w : Fin 3, menuDependentChoice {w} = {w}) ∧
    (∀ B : Set (Fin 3), B.Nonempty →
      (menuDependentChoice B).Nonempty ∧ menuDependentChoice B ⊆ B) ∧
    ((0 : Fin 3) ∈ menuDependentChoice {0, 1, 2} ∩ {0, 1} ∧
      (0 : Fin 3) ∉ menuDependentChoice {0, 1}) ∧
    ¬ ∃ P : Preference (Fin 3),
      ∀ B : Set (Fin 3), B.Nonempty → P.maximal B = menuDependentChoice B

end MathlibExt.Economics.MenuDependentChoiceWanted
