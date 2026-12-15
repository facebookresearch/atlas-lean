/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Model
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Grid offsets on the circle

Draft. The centred representative of the offset between two grid traits is an integer multiple
of the spacing, its absolute value is their distance, and distinct targets give distinct
multiples; sums over the grid become sums over a finite set of integers.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set

namespace Grid

/-- The centred representative in `[-1/2, 1/2)`. -/
noncomputable def rep (x : Trait) : ℝ := ((AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ))) x).val

theorem coe_rep (x : Trait) : ((rep x : ℝ) : Trait) = x := by
  unfold rep
  nth_rewrite 2 [← (AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ))).symm_apply_apply x]
  rfl

theorem rep_mem (x : Trait) : rep x ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  have := ((AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ))) x).prop
  unfold rep
  convert this using 2
  norm_num

theorem dist_eq_abs_rep (x y : Trait) : dist x y = |rep (x - y)| := by
  rw [dist_eq_norm]
  conv_lhs => rw [← coe_rep (x - y)]
  rw [AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero]
  have h := rep_mem (x - y)
  rw [abs_le]
  constructor <;> norm_num <;> linarith [h.1, h.2]

theorem trait_injective (m : ℕ+) : Function.Injective (trait m) := by
  intro i j hij
  unfold trait at hij
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)] at hij
  · simpa [spacing, (show (m : ℝ) ≠ 0 by positivity), Fin.val_inj] using hij
  · constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (by unfold spacing; positivity)
    · rw [spacing, zero_add, mul_one_div, div_lt_one (by positivity)]; exact_mod_cast i.prop
  · constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (by unfold spacing; positivity)
    · rw [spacing, zero_add, mul_one_div, div_lt_one (by positivity)]; exact_mod_cast j.prop

theorem exists_int_rep (m : ℕ+) (i j : Fin (m : ℕ)) :
    ∃ ℓ : ℤ, rep (trait m j - trait m i) = ℓ * spacing m := by
  have h1 : trait m j - trait m i = (((j : ℝ) - i) * spacing m : ℝ) := by
    unfold trait; rw [← AddCircle.coe_sub]; ring_nf
  have h2 := coe_rep (trait m j - trait m i)
  rw [h1] at h2 ⊢
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h2)
  refine ⟨((j : ℤ) - i) - n * m, ?_⟩
  have hm : (m : ℝ) ≠ 0 := by positivity
  simp only [zsmul_eq_mul, mul_one] at hn
  push_cast
  unfold spacing at hn ⊢
  field_simp at hn ⊢
  linarith

/-- Sums over the grid of a function of the centred offset are sums over a finite set of
integer multiples of the spacing. -/
theorem exists_sum_eq (m : ℕ+) (i : Fin (m : ℕ)) (F : ℝ → ℝ) :
    ∃ s : Finset ℤ, ∑ j, F (rep (trait m j - trait m i)) = ∑ ℓ ∈ s, F (ℓ * spacing m) := by
  classical
  choose ℓ hℓ using exists_int_rep m i
  have hinj : Function.Injective ℓ := by
    intro j j' h
    have h1 : rep (trait m j - trait m i) = rep (trait m j' - trait m i) := by
      rw [hℓ, hℓ, h]
    have h2 : trait m j - trait m i = trait m j' - trait m i := by
      rw [← coe_rep (trait m j - trait m i), ← coe_rep (trait m j' - trait m i), h1]
    exact trait_injective m (sub_left_injective h2)
  refine ⟨Finset.univ.image ℓ, ?_⟩
  rw [Finset.sum_image fun j _ j' _ h => hinj h]
  exact Finset.sum_congr rfl fun j _ => by rw [hℓ]

theorem trait_add (m : ℕ+) (i ℓ : Fin (m : ℕ)) : trait m (i + ℓ) = trait m i + trait m ℓ := by
  unfold trait
  rw [← AddCircle.coe_add, Fin.val_add]
  rcases lt_or_ge ((i : ℕ) + ℓ) m with h | h
  · rw [Nat.mod_eq_of_lt h]; push_cast; ring_nf
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have hm : (m : ℝ) ≠ 0 := by positivity
    have : (((i : ℕ) + ℓ - m : ℕ) : ℝ) * spacing m =
        ((i : ℕ) * spacing m + (ℓ : ℕ) * spacing m) - 1 := by
      rw [Nat.cast_sub h]; push_cast; unfold spacing; field_simp
    rw [this, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

end Grid

end WantedExt.Biology.HamiltonJacobiLimitWanted
