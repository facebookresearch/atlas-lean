/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.AntichainGrowth
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Lex

open Cslib.Language Filter
open scoped ENat

example : LexLE ([0] : List ℕ) [0, 1] := .inr (.cons .nil)
example : LexLE ([0, 1] : List ℕ) [0, 2] := .inr (.cons (.rel (by decide)))

-- An arbitrary suffix cannot make incomparable first differing letters comparable.
example : ¬ LexLE ([(0, 1), (0, 0)] : List (ℕ × ℕ)) [(1, 0), (9, 9)] := by
  rintro (h | h)
  · cases h
  · cases h with
    | rel h => exact (by decide : ¬ 1 ≤ (0 : ℕ)) h.le.2

private theorem unary_word_eq_of_length_eq {u v : List Unit} (hlen : u.length = v.length) :
    u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      obtain rfl : a = b := Subsingleton.elim _ _
      exact congrArg (List.cons a) (ih (by simpa using hlen))

-- The unary language is an antichain family, but not an antichain across lengths.
example : IsAntichainFamily (⊤ : Language Unit) := by
  intro n u hu v hv huv
  exact (huv (unary_word_eq_of_length_eq (hu.2.trans hv.2.symm))).elim

example : ¬ IsAntichain LexLE (Set.univ : Set (List Unit)) := by
  intro h
  exact h (x := []) (y := [()]) trivial trivial (by simp) (.inr .nil)

private theorem empty_fiber (n : ℕ) : lengthFiber (⊥ : Language Bool) n = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.1

example : HasPolynomialGrowth (⊥ : Language Bool) :=
  ⟨0, by simp [countAtLength, empty_fiber]⟩

example : ¬ HasExponentialGrowth (⊥ : Language Bool) := by
  rintro ⟨ε, _, h⟩
  simp [countAtLength, empty_fiber] at h

private theorem all_binary_count (n : ℕ) : (countAtLength (⊤ : Language Bool) n).toNat = 2 ^ n := by
  let e : ↥(lengthFiber (⊤ : Language Bool) n) ≃ List.Vector Bool n :=
    { toFun := fun w => ⟨w.val, w.property.2⟩
      invFun := fun v => ⟨v.val, trivial, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [countAtLength, Set.encard, ENat.card_congr e, ENat.card_eq_coe_fintype_card]
  simp [card_vector]

-- The whole binary language is exponential: the exponent-one normalized counts are all one.
example : HasExponentialGrowth (⊤ : Language Bool) := by
  refine ⟨1, one_pos, ?_⟩
  have h (n : ℕ) : ENNReal.ofReal
      (((countAtLength (⊤ : Language Bool) n).toNat : ℝ) / (2 : ℝ) ^ ((1 : ℝ) * n)) = 1 := by
    rw [all_binary_count, one_mul, Real.rpow_natCast]
    push_cast
    rw [div_self (by positivity), ENNReal.ofReal_one]
  simp only [h, limsup_const]
  exact one_pos

-- Over the ordinary linear order on Bool, distinct same-length words are comparable.
-- Thus even the full binary language has polynomial antichain growth.
example : HasPolynomialAntichainGrowth (⊤ : Language Bool) := by
  intro K _ hK
  have hc (n : ℕ) : countAtLength K n ≤ 1 := by
    apply Set.encard_le_one_iff.mpr
    intro u v hu hv
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hK n hu hv hne (.inr ((List.lt_iff_lex_lt _ _).mp h))
    · exact hK n hv hu (Ne.symm hne) (.inr ((List.lt_iff_lex_lt _ _).mp h))
  refine ⟨0, lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) ENNReal.one_lt_top⟩
  apply Eventually.of_forall
  intro n
  have hcast : ((lengthFiber K n).ncard : ℕ∞) ≤ 1 :=
    (lengthFiber K n).ncard_le_encard.trans (hc n)
  have hn : (countAtLength K n).toNat ≤ 1 := by
    change (lengthFiber K n).ncard ≤ 1
    exact_mod_cast hcast
  simpa using ENNReal.ofReal_le_ofReal (show ((countAtLength K n).toNat : ℝ) ≤ 1 by exact_mod_cast hn)
