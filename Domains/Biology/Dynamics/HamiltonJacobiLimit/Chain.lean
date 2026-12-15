/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Grid

/-!
# Chaining nearest-neighbour bounds around the grid

Draft. If a vector on the periodic grid moves by at most `D` between neighbours in both
directions, it moves by at most `D |rep (trait ℓ)| / δ` across any offset `ℓ`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set

open Fin.NatCast

namespace Chain

variable {m : ℕ+}

instance neZero (m : ℕ+) : NeZero (m : ℕ) := ⟨m.ne_zero⟩

theorem forward_le (v : Fin (m : ℕ) → ℝ) {D : ℝ} (hf : ∀ j, v (j + 1) - v j ≤ D) (j : Fin (m : ℕ))
    (k : ℕ) : v (j + (k : Fin (m : ℕ))) - v j ≤ k * D := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hf (j + (k : Fin (m : ℕ)))
    rw [Nat.cast_succ, ← add_assoc]
    push_cast
    linarith

theorem backward_le (v : Fin (m : ℕ) → ℝ) {D : ℝ} (hb : ∀ j, v (j - 1) - v j ≤ D) (j : Fin (m : ℕ))
    (k : ℕ) : v (j - (k : Fin (m : ℕ))) - v j ≤ k * D := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hb (j - (k : Fin (m : ℕ)))
    rw [Nat.cast_succ, sub_add_eq_sub_sub]
    push_cast
    linarith

theorem abs_rep_trait (ℓ : Fin (m : ℕ)) :
    |Grid.rep (trait m ℓ)| = min ((ℓ : ℕ) * spacing m) (1 - (ℓ : ℕ) * spacing m) := by
  have h := Grid.dist_eq_abs_rep (trait m ℓ) 0
  rw [sub_zero] at h
  rw [← h, dist_zero_right, trait, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  set x := ((ℓ : ℕ) : ℝ) * spacing m
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (by unfold spacing; positivity)
  have hx1 : x < 1 := by
    simp only [x, spacing]; rw [mul_one_div, div_lt_one (by positivity)]; exact_mod_cast ℓ.prop
  rcases lt_or_ge x (1 / 2) with hx | hx
  · have hr : round x = 0 := by
      rw [round_eq, Int.floor_eq_zero_iff]; constructor <;> linarith
    rw [hr, Int.cast_zero, sub_zero, abs_of_nonneg hx0, min_eq_left (by linarith)]
  · have hr : round x = 1 := by
      rw [round_eq, Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    rw [hr, Int.cast_one, abs_of_neg (by linarith), min_eq_right (by linarith)]
    ring

/-- **Chaining.** -/
theorem sub_le (v : Fin (m : ℕ) → ℝ) {D : ℝ} (hf : ∀ j, v (j + 1) - v j ≤ D)
    (hb : ∀ j, v (j - 1) - v j ≤ D) (j ℓ : Fin (m : ℕ)) :
    v (j + ℓ) - v j ≤ D * (|Grid.rep (trait m ℓ)| / spacing m) := by
  have hδ : 0 < spacing m := by unfold spacing; positivity
  have hm : (m : ℝ) ≠ 0 := by positivity
  rw [abs_rep_trait]
  have hℓ : ((ℓ : ℕ) : Fin (m : ℕ)) = ℓ := Fin.cast_val_eq_self ℓ
  rcases le_total ((ℓ : ℕ) * spacing m) (1 - (ℓ : ℕ) * spacing m) with h | h
  · rw [min_eq_left h, mul_div_cancel_right₀ _ hδ.ne']
    have := forward_le v hf j (ℓ : ℕ)
    rw [hℓ] at this
    linarith
  · rw [min_eq_right h]
    have hℓm : (ℓ : ℕ) ≤ (m : ℕ) := ℓ.prop.le
    have h0 : (((m : ℕ) - (ℓ : ℕ) : ℕ) : Fin (m : ℕ)) + ℓ = 0 := by
      calc (((m : ℕ) - (ℓ : ℕ) : ℕ) : Fin (m : ℕ)) + ℓ =
            (((m : ℕ) - (ℓ : ℕ) : ℕ) : Fin (m : ℕ)) + (((ℓ : ℕ) : ℕ) : Fin (m : ℕ)) := by
            rw [hℓ]
        _ = (((m : ℕ) - (ℓ : ℕ) + (ℓ : ℕ) : ℕ) : Fin (m : ℕ)) := (Nat.cast_add _ _).symm
        _ = 0 := by rw [Nat.sub_add_cancel hℓm, Fin.natCast_self]
    have hj : j - (((m : ℕ) - (ℓ : ℕ) : ℕ) : Fin (m : ℕ)) = j + ℓ := by
      rw [sub_eq_add_neg, ← eq_neg_of_add_eq_zero_right h0]
    have := backward_le v hb j ((m : ℕ) - (ℓ : ℕ))
    rw [hj] at this
    have hval : (1 - (ℓ : ℕ) * spacing m) / spacing m = (((m : ℕ) - (ℓ : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hℓm]; unfold spacing; field_simp
    rw [hval]
    linarith [mul_comm D (((m : ℕ) - (ℓ : ℕ) : ℕ) : ℝ)]

theorem abs_rep_trait_one_le : |Grid.rep (trait m 1)| ≤ spacing m := by
  rw [abs_rep_trait]
  refine (min_le_left _ _).trans ?_
  have h1 : ((1 : Fin (m : ℕ)) : ℕ) ≤ 1 := by
    rcases Nat.lt_or_ge 1 (m : ℕ) with h | h
    · rw [Fin.val_one']; exact Nat.mod_le _ _
    · have : (m : ℕ) = 1 := le_antisymm h m.pos
      simp [this]
  have hδ : 0 ≤ spacing m := by unfold spacing; positivity
  calc (((1 : Fin (m : ℕ)) : ℕ) : ℝ) * spacing m ≤ 1 * spacing m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hδ
    _ = spacing m := one_mul _

theorem abs_rep_trait_neg_one_le : |Grid.rep (trait m (-1))| ≤ spacing m := by
  rw [abs_rep_trait]
  have hδ : 0 < spacing m := by unfold spacing; positivity
  rcases Nat.lt_or_ge 1 (m : ℕ) with h | h
  · have hv : ((-1 : Fin (m : ℕ)) : ℕ) = (m : ℕ) - 1 := by
      rw [Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [hv, Nat.cast_sub (by omega)]; unfold spacing; push_cast; field_simp; ring
  · have : (m : ℕ) = 1 := le_antisymm h m.pos
    refine (min_le_left _ _).trans ?_
    have hz : ((-1 : Fin (m : ℕ)) : ℕ) = 0 := by
      have := ((-1 : Fin (m : ℕ))).prop; omega
    rw [hz]; simp [hδ.le]

end Chain

end WantedExt.Biology.HamiltonJacobiLimitWanted
