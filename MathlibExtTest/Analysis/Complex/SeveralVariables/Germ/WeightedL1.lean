/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.WeightedL1

@[expose] public section

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables

/-! The weighted norm of `X₀ X₁ + 3` for the polyradius `r` is at most `r₀ r₁ + 3`, by
subadditivity and submultiplicativity. -/

example (r : Fin 2 → ℝ) (hr : ∀ i, 0 ≤ r i) :
    l1Norm r (MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.C 3 :
      MvPowerSeries (Fin 2) ℂ) ≤ r 0 * r 1 + 3 := by
  refine (l1Norm_add_le hr ((hasL1Bound_X 0 r).mul hr (hasL1Bound_X 1 r)) (hasL1Bound_C 3 r)).trans
    ?_
  rw [l1Norm_C]
  have h := l1Norm_mul_le hr (hasL1Bound_X (0 : Fin 2) r) (hasL1Bound_X 1 r)
  rw [l1Norm_X, l1Norm_X] at h
  norm_num
  linarith

/-! Powers: `‖Φ ^ k‖_r ≤ ‖Φ‖_r ^ k`. -/

example {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {Φ : MvPowerSeries (Fin n) ℂ}
    (hΦ : HasL1Bound r Φ) : l1Norm r (Φ ^ 3) ≤ l1Norm r Φ ^ 3 :=
  l1Norm_pow_le hr hΦ 3

/-! The Taylor series of every convergent germ has a finite weighted `ℓ¹` norm on a small
polydisc. -/

example {n : ℕ} (g : holomorphicGerms n) :
    ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ HasL1Bound r (holomorphicGerms.taylorMap g) :=
  holomorphicGerms.mem_range_taylorMap_iff_exists_hasL1Bound.1 ⟨g, rfl⟩

/-! A Cauchy sequence for a geometric rate has a limit, within `C θ ^ K / (1 - θ)` of the
`K`-th term. Here the partial sums of `∑ₖ (X₀ / 2) ^ k` for the polyradius `1`. -/

example : ∃ Φ : MvPowerSeries (Fin 1) ℂ, HasL1Bound (fun _ => 1) Φ ∧
    ∀ K : ℕ, l1Norm (fun _ => 1) (Φ - ∑ k ∈ Finset.range K,
      (MvPowerSeries.C (1 / 2) * MvPowerSeries.X 0) ^ k) ≤ (1 / 2) ^ K / (1 - 1 / 2) := by
  have hr0 : ∀ i : Fin 1, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) i := fun _ => zero_le_one
  set Y : MvPowerSeries (Fin 1) ℂ := MvPowerSeries.C (1 / 2) * MvPowerSeries.X 0
  have hY : HasL1Bound (fun _ => 1) Y := (hasL1Bound_C _ _).mul hr0 (hasL1Bound_X 0 _)
  have hYn : l1Norm (fun _ => 1) Y ≤ 1 / 2 := by
    refine (l1Norm_mul_le hr0 (hasL1Bound_C _ _) (hasL1Bound_X 0 _)).trans ?_
    norm_num
  obtain ⟨Φ, hΦ, hlim⟩ := exists_l1Limit_of_geometric (fun _ => one_pos)
    (fun K => ∑ k ∈ Finset.range K, Y ^ k)
    (fun K => hasL1Bound_finset_sum _ hr0 fun k _ => hY.pow hr0 k)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) zero_le_one (fun k => by
      rw [Finset.sum_range_succ, add_sub_cancel_left, one_mul]
      exact (l1Norm_pow_le hr0 hY k).trans (pow_le_pow_left₀ (l1Norm_nonneg hr0 Y) hYn k))
  refine ⟨Φ, hΦ, fun K => ?_⟩
  simpa using (hlim K).2

/-! Series with finite weighted norm form a subring: `X₀ ^ 2 - 3 X₁` belongs to it. -/

example (R : Fin 2 → ℝ) (hR : ∀ i, 0 < R i) :
    (MvPowerSeries.X 0 ^ 2 - MvPowerSeries.C 3 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) ∈
      l1Subring R hR :=
  sub_mem (pow_mem (hasL1Bound_X 0 R) 2) (mul_mem (hasL1Bound_C 3 R) (hasL1Bound_X 1 R))

end MathlibExtTest.SeveralComplexVariables
