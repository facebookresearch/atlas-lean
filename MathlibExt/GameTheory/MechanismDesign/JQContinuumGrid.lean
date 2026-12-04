/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the LICENSE file in the root directory
of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite triangular grids defining Cont(γ)

Jin, Lu, Qi, Tang and Xiao, *Tight Approximation Ratio of Anonymous Pricing*,
arXiv:1811.00763, Definition 1 (§3.2 and Appendix D). We index by `n : ℕ` with paper
mesh size `n+1`, and reverse the paper's order: `k = 0` is the lowest price.
The last grid cell ends at infinity, where `R(∞) = 0`.
-/

@[expose] public section

open Real Set Filter Topology Finset

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-- Last index in the increasing grid; there are `(n+1)^2` buyers. -/
def contGridLast (n : ℕ) : ℕ := n * (n + 2)

/-- The price `γ + (k + 1)/(n + 1)` at grid position `k`, in increasing order. -/
noncomputable def contGridPrice (γ : ℝ) (n k : ℕ) : ℝ := γ + ((k : ℝ) + 1) / ((n : ℝ) + 1)

/-- The increase in potential from adding this triangular buyer, with zero potential
at the upper endpoint of the last cell, infinity. -/
noncomputable def contGridIncrement (γ : ℝ) (n k : ℕ) : ℝ :=
  R (contGridPrice γ n k) - if k < contGridLast n then R (contGridPrice γ n (k + 1)) else 0

/-- Monopoly quantile of the triangular buyer with price `v` and potential increment `d`. -/
noncomputable def triangularMonopolyQuantile (v d : ℝ) : ℝ :=
  (Real.exp d - 1) / (v + (Real.exp d - 1))

/-- Buyers whose positive virtual value exceeds `x`, as in Appendix D, Eq. (28). -/
noncomputable def contGridActive (γ : ℝ) (n : ℕ) (x : ℝ) : Finset ℕ :=
  (range (contGridLast n + 1)).filter fun k => x < contGridPrice γ n k

/-- The CDF of the maximum positive virtual value of the finite triangular instance, on
`x > 1`: buyer `k` contributes its atom `q_k` at value `v_k`, independently of other buyers.
The nonpositive branch of each triangular curve does not affect this CDF. -/
noncomputable def contGridVirtualCDF (γ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ contGridActive γ n x,
    (1 - triangularMonopolyQuantile (contGridPrice γ n k) (contGridIncrement γ n k))

/-- Negative log of a triangular buyer's virtual CDF below its positive atom. -/
noncomputable def triangularLogTerm (v d : ℝ) : ℝ := Real.log (1 + (Real.exp d - 1) / v)

/-- The sum of negative log CDF terms of the active grid buyers. -/
noncomputable def contGridLog (γ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ contGridActive γ n x, triangularLogTerm (contGridPrice γ n k) (contGridIncrement γ n k)

lemma contGridLast_count (n : ℕ) : contGridLast n + 1 = (n + 1) ^ 2 := by
  unfold contGridLast
  ring

lemma contGridPrice_last (γ : ℝ) (n : ℕ) :
    contGridPrice γ n (contGridLast n) = γ + (n + 1 : ℕ) := by
  unfold contGridPrice contGridLast
  push_cast
  have hn : 0 < (n : ℝ) + 1 := by positivity
  field_simp
  ring

lemma contGridPrice_gt {γ : ℝ} (hγ : 1 ≤ γ) (n k : ℕ) : 1 < contGridPrice γ n k := by
  unfold contGridPrice
  exact hγ.trans_lt (lt_add_of_pos_right _ (by positivity))

lemma contGridPrice_succ (γ : ℝ) (n k : ℕ) :
    contGridPrice γ n (k + 1) = contGridPrice γ n k + 1 / ((n : ℝ) + 1) := by
  simp only [contGridPrice, Nat.cast_add, Nat.cast_one, add_div]
  ring

lemma contGridIncrement_pos {γ : ℝ} (hγ : 1 ≤ γ) (n k : ℕ) :
    0 < contGridIncrement γ n k := by
  unfold contGridIncrement
  split_ifs
  · apply sub_pos.mpr
    apply strictAntiOn_R (contGridPrice_gt hγ n k) (contGridPrice_gt hγ n (k + 1))
    rw [contGridPrice_succ]
    exact lt_add_of_pos_right _ (by positivity)
  · simpa using R_pos (contGridPrice_gt hγ n k)

lemma contGridIncrement_nonneg {γ : ℝ} (hγ : 1 ≤ γ) (n k : ℕ) :
    0 ≤ contGridIncrement γ n k := (contGridIncrement_pos hγ n k).le

lemma triangularMonopolyQuantile_mem {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) :
    triangularMonopolyQuantile v d ∈ Set.Ico (0 : ℝ) 1 := by
  have h : 0 ≤ Real.exp d - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd)
  have ht : 0 < v + (Real.exp d - 1) := add_pos_of_pos_of_nonneg hv h
  exact ⟨div_nonneg h ht.le, (div_lt_one ht).mpr (lt_add_of_pos_left _ hv)⟩

lemma one_sub_triangularMonopolyQuantile_eq_exp {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) :
    1 - triangularMonopolyQuantile v d = Real.exp (-triangularLogTerm v d) := by
  have h : 0 ≤ Real.exp d - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd)
  have ht : 0 < v + (Real.exp d - 1) := add_pos_of_pos_of_nonneg hv h
  have hz : 0 < 1 + (Real.exp d - 1) / v := add_pos_of_pos_of_nonneg one_pos (div_nonneg h hv.le)
  rw [triangularLogTerm, Real.exp_neg, Real.exp_log hz, triangularMonopolyQuantile]
  field_simp
  ring

/-- The sum of finite log terms really is the negative logarithm of the CDF product. -/
theorem contGridVirtualCDF_eq_exp {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ) (x : ℝ) :
    contGridVirtualCDF γ n x = Real.exp (-contGridLog γ n x) := by
  unfold contGridVirtualCDF contGridLog
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun k _ => one_sub_triangularMonopolyQuantile_eq_exp
    (zero_lt_one.trans (contGridPrice_gt hγ n k)) (contGridIncrement_nonneg hγ n k)

/-- First potentially active grid index at price `x` (which may lie above the last buyer). -/
noncomputable def contGridStart (γ : ℝ) (n : ℕ) (x : ℝ) : ℕ :=
  ⌊((n : ℝ) + 1) * max (x - γ) 0⌋₊

lemma contGridStart_lower (γ : ℝ) (n : ℕ) (x : ℝ) :
    max x γ < contGridPrice γ n (contGridStart γ n x) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h := Nat.lt_floor_add_one (((n : ℝ) + 1) * max (x - γ) 0)
  change _ < (contGridStart γ n x : ℝ) + 1 at h
  have he : max x γ = γ + max (x - γ) 0 := by
    rcases le_total x γ with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  rw [he, contGridPrice, add_lt_add_iff_left, lt_div_iff₀ hn, mul_comm]
  exact h

lemma contGridStart_upper (γ : ℝ) (n : ℕ) (x : ℝ) :
    contGridPrice γ n (contGridStart γ n x) ≤ max x γ + 1 / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h := Nat.floor_le (show 0 ≤ ((n : ℝ) + 1) * max (x - γ) 0 by positivity)
  change (contGridStart γ n x : ℝ) ≤ _ at h
  have he : max x γ = γ + max (x - γ) 0 := by
    rcases le_total x γ with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  rw [he, contGridPrice, add_assoc, add_le_add_iff_left, div_le_iff₀ hn]
  field_simp
  nlinarith

lemma contGridActive_eq_Ico (γ : ℝ) (n : ℕ) (x : ℝ) :
    contGridActive γ n x = Finset.Ico (contGridStart γ n x) (contGridLast n + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  ext k
  simp only [contGridActive, mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hbound, h⟩
    refine ⟨?_, hbound⟩
    by_contra! hk
    have hcast : (k : ℝ) + 1 ≤ (contGridStart γ n x : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hk
    have hfloor := Nat.floor_le (show 0 ≤ ((n : ℝ) + 1) * max (x - γ) 0 by positivity)
    change (contGridStart γ n x : ℝ) ≤ _ at hfloor
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    have hx : γ ≤ x := by
      by_contra! hl
      rw [max_eq_right (sub_nonpos.mpr hl.le), mul_zero] at hfloor
      linarith
    rw [max_eq_left (sub_nonneg.mpr hx)] at hfloor
    unfold contGridPrice at h
    have hh : (x - γ) * ((n : ℝ) + 1) < (k : ℝ) + 1 :=
      (lt_div_iff₀ hn).mp (by linarith)
    nlinarith [hcast.trans hfloor]
  · rintro ⟨h, hbound⟩
    refine ⟨hbound, ?_⟩
    have hv : contGridPrice γ n (contGridStart γ n x) ≤ contGridPrice γ n k := by
      unfold contGridPrice
      gcongr
    exact (le_max_left x γ).trans_lt ((contGridStart_lower γ n x).trans_le hv)

lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub', Finset.sum_range_sub']
  ring

/-- Definition 1's potential budget telescopes exactly, including its top cell at infinity. -/
theorem sum_contGridIncrement_Ico (γ : ℝ) (n a : ℕ) (ha : a ≤ contGridLast n) :
    ∑ k ∈ Finset.Ico a (contGridLast n + 1), contGridIncrement γ n k = R (contGridPrice γ n a) := by
  rw [Finset.sum_Ico_succ_top ha]
  have he : (∑ k ∈ Finset.Ico a (contGridLast n), contGridIncrement γ n k) =
      R (contGridPrice γ n a) - R (contGridPrice γ n (contGridLast n)) := by
    rw [← sum_Ico_sub_succ (fun k => R (contGridPrice γ n k)) ha]
    exact Finset.sum_congr rfl fun k hk => by
      rw [contGridIncrement, ite_eq_left (Finset.mem_Ico.mp hk).2]
  rw [he, contGridIncrement, ite_eq_right (lt_irrefl _), sub_zero, sub_add_cancel]

/-- The potential of a single triangular grid buyer at its monopoly price is its
specified increment, so the explicit quantile realizes Definition 1's constraint. -/
lemma triangularMonopolyQuantile_potential {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) :
    Real.log (1 + v * triangularMonopolyQuantile v d /
      (1 - triangularMonopolyQuantile v d)) = d := by
  let a := Real.exp d - 1
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd)
  have ht : 0 < v + a := add_pos_of_pos_of_nonneg hv ha
  change Real.log (1 + v * (a / (v + a)) / (1 - a / (v + a))) = d
  have he : 1 - a / (v + a) = v / (v + a) := by
    field_simp
    ring
  rw [he]
  have he' : v * (a / (v + a)) / (v / (v + a)) = a := by
    field_simp
  rw [he']
  have hs : 1 + a = Real.exp d := by dsimp [a]; ring
  rw [hs, Real.log_exp]

/-- Definition 1's prefix potential constraint in increasing-grid coordinates. -/
theorem sum_triangularMonopolyQuantile_potential_eq_R {γ : ℝ} (hγ : 1 ≤ γ)
    (n a : ℕ) (ha : a ≤ contGridLast n) :
    ∑ k ∈ Finset.Ico a (contGridLast n + 1),
      Real.log (1 + contGridPrice γ n k *
        triangularMonopolyQuantile (contGridPrice γ n k) (contGridIncrement γ n k) /
        (1 - triangularMonopolyQuantile (contGridPrice γ n k) (contGridIncrement γ n k))) =
      R (contGridPrice γ n a) := by
  simp_rw [triangularMonopolyQuantile_potential
    (zero_lt_one.trans (contGridPrice_gt hγ n _)) (contGridIncrement_nonneg hγ n _)]
  exact sum_contGridIncrement_Ico γ n a ha

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
