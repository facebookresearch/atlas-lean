/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionFrozenStep

/-! # Shape of a path with at most one firing on a physical cell -/

@[expose] public section

open Set
open scoped NNReal ENNReal BigOperators

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionFrozenStep

/-- A path is constant on the cell or steps once from its left value to its right value.
The step may occur at the right endpoint but not at the left endpoint. -/
def HasAtMostOneStep {E : Type*} (u v : ℝ≥0) (X : ℝ≥0 → E) : Prop :=
  (∀ t ∈ Icc u v, X t = X u) ∨
    ∃ t₀ ∈ Ioc u v, ∀ t ∈ Icc u v, X t = if t < t₀ then X u else X v

lemma HasAtMostOneStep.comp {E F : Type*} {u v : ℝ≥0} {X : ℝ≥0 → E}
    (h : HasAtMostOneStep u v X) (g : E → F) : HasAtMostOneStep u v (g ∘ X) := by
  rcases h with h | ⟨t₀, ht₀, h⟩
  · exact Or.inl fun t ht ↦ congrArg g (h t ht)
  · refine Or.inr ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    change g (X t) = _
    rw [h t ht]
    split <;> rfl

lemma HasAtMostOneStep.congr {E : Type*} {u v : ℝ≥0} {X Y : ℝ≥0 → E}
    (h : HasAtMostOneStep u v X) (huv : u ≤ v) (he : EqOn X Y (Icc u v)) :
    HasAtMostOneStep u v Y := by
  have hleft := he (show u ∈ Icc u v from ⟨le_rfl, huv⟩)
  have hright := he (show v ∈ Icc u v from ⟨huv, le_rfl⟩)
  rcases h with h | ⟨t₀, ht₀, h⟩
  · exact Or.inl fun t ht ↦ (he ht).symm.trans ((h t ht).trans hleft)
  · refine Or.inr ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    rw [← he ht, ← hleft, ← hright]
    exact h t ht

lemma HasAtMostOneStep.of_shift {E : Type*} {u v : ℝ≥0} {X : ℝ≥0 → E} (huv : u ≤ v)
    (h : HasAtMostOneStep 0 (v - u) (fun t ↦ X (u + t))) : HasAtMostOneStep u v X := by
  have hs {t : ℝ≥0} (ht : t ∈ Icc u v) : t - u ∈ Icc 0 (v - u) :=
    ⟨zero_le, tsub_le_tsub_right ht.2 _⟩
  rcases h with h | ⟨a, ha, h⟩
  · refine Or.inl fun t ht ↦ ?_
    simpa only [add_tsub_cancel_of_le ht.1, add_zero] using h (t - u) (hs ht)
  · refine Or.inr ⟨u + a, ⟨lt_add_of_pos_right u ha.1,
      (add_le_add_right ha.2 u).trans_eq (add_tsub_cancel_of_le huv)⟩, fun t ht ↦ ?_⟩
    have he := h (t - u) (hs ht)
    simp only [add_tsub_cancel_of_le ht.1, add_tsub_cancel_of_le huv, add_zero] at he
    have hc : t - u < a ↔ t < u + a := by
      rw [← add_lt_add_iff_right u, tsub_add_cancel_of_le ht.1, add_comm a u]
    simpa only [hc] using he

/-- **A frozen path with one allowed count is a single step.** At most one count among all the
frozen clocks through the right endpoint forces the state to be constant or a step with the
same left and right endpoint states as the original path.

Source: derived here from the first threshold of the unique positive count. -/
theorem frozenPath_hasAtMostOneStep {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (w : ι → ℝ≥0 → ℕ) (a : ι → ℝ≥0) (ζ : ι → E) (x₀ : E) (T : ℝ≥0)
    (hm : ∀ i, Monotone (w i)) (hr : ∀ i, IsRightContinuous (w i)) (h0 : ∀ i, w i 0 = 0)
    (hcap : ∑ i, w i (a i * T) ≤ 1) :
    HasAtMostOneStep 0 T (fun t ↦ x₀ + ∑ i, w i (a i * t) • ζ i) := by
  classical
  let X (t : ℝ≥0) := x₀ + ∑ i, w i (a i * t) • ζ i
  have hx0 : X 0 = x₀ := by simp [X, h0]
  have hle (i : ι) (t : ℝ≥0) (ht : t ≤ T) : w i (a i * t) ≤ w i (a i * T) :=
    hm i (mul_le_mul_of_nonneg_left ht zero_le)
  by_cases h : ∃ i, 0 < w i (a i * T)
  · obtain ⟨i, hi⟩ := h
    have he : w i (a i * T) = 1 := by
      have hn := (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (w j (a j * T)))
        (Finset.mem_univ i)).trans hcap
      omega
    have hz (j : ι) (hji : j ≠ i) : w j (a j * T) = 0 := by
      have hsum : w j (a j * T) + w i (a i * T) ≤ ∑ k, w k (a k * T) := by
        rw [← Finset.sum_pair (f := fun k ↦ w k (a k * T)) hji]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ zero_le)
      omega
    let b := waitTime (w i) 0 (a i)
    have hevent (t : ℝ≥0) : b ≤ (t : ℝ≥0∞) ↔ 0 < w i (a i * t) := by
      simpa only [b, h0 i, zero_add] using waitTime_le_iff (hm i) (hr i) 0 (a i) t
    have hb : b ≤ (T : ℝ≥0∞) := (hevent T).mpr hi
    have hbt : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    let u := b.toNNReal
    have hu : (u : ℝ≥0∞) = b := ENNReal.coe_toNNReal hbt
    have hu₀ : 0 < u := ENNReal.coe_pos.mp (hu.symm ▸ waitTime_pos (hm i) (hr i) 0 (a i))
    have huT : u ≤ T := ENNReal.coe_le_coe.mp (hu.symm ▸ hb)
    have huth (t : ℝ≥0) : u ≤ t ↔ 0 < w i (a i * t) := by
      rw [← hevent t, ← hu, ENNReal.coe_le_coe]
    have hx (t : ℝ≥0) (ht : t ≤ T) : X t = x₀ + w i (a i * t) • ζ i := by
      unfold X
      rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)]
      have hv := hle j t ht
      rw [hz j hji] at hv
      simp [le_antisymm hv zero_le]
    refine Or.inr ⟨u, ⟨hu₀, huT⟩, fun t ht ↦ ?_⟩
    change X t = if t < u then X 0 else X T
    rw [hx t ht.2, hx0, hx T le_rfl, he]
    by_cases ht' : t < u
    · have hn : w i (a i * t) = 0 := Nat.eq_zero_of_not_pos fun h ↦ ht'.not_ge ((huth t).mpr h)
      simp [ht', hn]
    · have h₁ := hle i t ht.2
      rw [he] at h₁
      have h₂ := (huth t).mp (le_of_not_gt ht')
      have hn : w i (a i * t) = 1 := by omega
      simp [ht', hn]
  · refine Or.inl fun t ht ↦ ?_
    have hz (i : ι) : w i (a i * t) = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
      h ⟨i, hpos.trans_le (hle i t ht.2)⟩
    change X t = X 0
    simp only [X, hx0, hz, zero_nsmul, Finset.sum_const_zero, add_zero]

end WantedExt.Biology.LocalCommonReactionPathWanted
