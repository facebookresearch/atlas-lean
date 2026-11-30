/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.Basic

/-!
# Contraction consistency of preference-maximizing choice

For a complete and transitive preference, an alternative chosen from a menu is still chosen
from any smaller menu that contains it. The choice rule keeps all greatest elements, including
ties, and neither menu needs to be finite or nonempty.

## References

* Ariel Rubinstein, *Lecture Notes in Microeconomic Theory*, Princeton University Press (2006),
  Lecture 3 (Choice), Condition ∗ and the observation following it, p. 27.
  <https://assets.press.princeton.edu/rubinstein/lecture3.pdf>
  Rubinstein states the implication for single-valued choice with a unique best alternative;
  here it applies to the correspondence of all greatest alternatives.
-/

public section

namespace MathlibExt.Economics.Preference

/-- **Choice by preference maximization satisfies contraction consistency.** For a complete and
transitive preference `P` on `α` and menus `A ⊆ B`, every greatest alternative in `B` that lies
in `A` is also greatest in `A`, so `P.choice B ∩ A ⊆ P.choice A` (Sen's property α).
The choice rule keeps every tied greatest alternative and returns the empty set from an empty menu.
The implication holds for arbitrary menus, extending the single-valued case in Ariel Rubinstein,
*Lecture Notes in Microeconomic Theory*, Lecture 3, Condition ∗ and the observation following it
(p. 27). No converse is asserted. -/
theorem choice_inter_subset_choice {α : Type*} (P : Preference α) {A B : Set α}
    (hAB : A ⊆ B) : P.choice B ∩ A ⊆ P.choice A := by
  rintro x ⟨⟨_, hxBest⟩, hxA⟩
  exact ⟨hxA, fun y hy => hxBest y (hAB hy)⟩

end MathlibExt.Economics.Preference
