/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.Submodularity
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Diminishing marginal returns tests

Counting satisfies both sides of the characterization independently. A reward that requires
both elements of a two-element ground set violates both sides. The independent marginal-gain
checks use an overlapping coverage reward and include incomparable inputs and an empty
set difference.
-/

namespace Cslib.Algorithms.Lean.Submodularity

open Finset MaxNTimesCoverage

private def counting (S : Finset Bool) : ℝ := S.card

private theorem counting_union_inter (A B : Finset Bool) :
    counting (A ∪ B) + counting (A ∩ B) = counting A + counting B := by
  unfold counting
  exact_mod_cast card_union_add_card_inter A B

private theorem counting_isSubmodular : IsSubmodular counting := by
  intro A B x hAB hxB
  have hxA : x ∉ A := fun hx => hxB (hAB hx)
  simp [counting, card_insert_of_notMem hxA, card_insert_of_notMem hxB]

private def both (S : Finset Bool) : ℝ := if S.card = 2 then 1 else 0

example : ¬ ∀ A B : Finset Bool, both (A ∪ B) + both (A ∩ B) ≤ both A + both B := by
  intro h
  have hUnion : ({false} : Finset Bool) ∪ {true} = {false, true} := by decide
  have hInter : ({false} : Finset Bool) ∩ {true} = ∅ := by decide
  have hCard : ({false, true} : Finset Bool).card = 2 := by decide
  have h' := h {false} {true}
  rw [hUnion, hInter] at h'
  norm_num [both, hCard] at h'

example : ¬ IsSubmodular both := by
  intro h
  have hx : false ∉ ({true} : Finset Bool) := by decide
  have hCard : (insert false ({true} : Finset Bool)).card = 2 := by decide
  have h' := h ∅ {true} false (empty_subset _) hx
  norm_num [both, hCard] at h'

private def covers (S : Finset ℕ) : ℝ := if 0 ∈ S ∨ 1 ∈ S then 1 else 0

-- The gains are 1 jointly and 2 in the sum, although neither input contains the other.
example : covers {0, 1} - covers {2} <
    ∑ x ∈ ({0, 1} : Finset ℕ) \ {2}, (covers (insert x {2}) - covers {2}) := by
  have hDiff : ({0, 1} : Finset ℕ) \ {2} = {0, 1} := by decide
  rw [hDiff, sum_insert (by decide : 0 ∉ ({1} : Finset ℕ)), sum_singleton]
  norm_num [covers]

example : covers {2} - covers {2} ≤
    ∑ x ∈ ({2} : Finset ℕ) \ {2}, (covers (insert x {2}) - covers {2}) := by simp

-- Clients use the equivalence and the marginal-sum conclusion separately.
example : IsSubmodular counting :=
  (isSubmodular_iff_union_inter_le_and_marginal_sum counting).1.mpr
    fun A B => (counting_union_inter A B).le

example : counting {true} - counting {false} ≤
    ∑ x ∈ ({true} : Finset Bool) \ {false}, (counting (insert x {false}) - counting {false}) :=
  (isSubmodular_iff_union_inter_le_and_marginal_sum counting).2
    (fun _ _ h => by
      unfold counting
      exact_mod_cast card_le_card h)
    counting_isSubmodular {false} {true}

#print axioms isSubmodular_iff_union_inter_le_and_marginal_sum

end Cslib.Algorithms.Lean.Submodularity
