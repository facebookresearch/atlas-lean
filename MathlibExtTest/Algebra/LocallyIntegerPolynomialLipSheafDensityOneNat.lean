/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LocallyIntegerPolynomialLipSheafDensityOneNat
import Mathlib.Data.Nat.Sqrt

/-!
# Tests of the positive-integer density-one sheaf theorem

Positive nonsquares form a density-one domain with infinitely many missing positive integers.
A quadratic polynomial has density-one LIP neighborhoods, while values differing by one at
`3` and `5` obstruct such neighborhoods.
-/

open Filter Topology MetaMathlibExt

namespace MathlibExtTest.Algebra.LocallyIntegerPolynomialLipSheafDensityOneNat

private def positiveNonsquares : Set ℤ :=
  {z | 0 < z} ∩ (Set.range fun n : ℕ ↦ (n : ℤ) ^ 2)ᶜ

private theorem positiveNonsquares_densityOne :
    Tendsto (fun x : ℕ ↦ ((positiveNonsquares ∩ Set.Icc 1 (x : ℤ)).ncard : ℝ) / x)
      atTop (𝓝 1) := by
  let Q := Set.range fun n : ℕ ↦ (n : ℤ) ^ 2
  let I (x : ℕ) := Set.Icc 1 (x : ℤ)
  have bound (x : ℕ) : ((I x ∩ Q).ncard : ℝ) ≤ √(x : ℝ) + 1 := by
    let R := Finset.range (x.sqrt + 1)
    have sub : I x ∩ Q ⊆ (fun n : ℕ ↦ (n : ℤ) ^ 2) '' (R : Set ℕ) := by
      rintro _ ⟨hz, n, rfl⟩
      have hz' : (n : ℤ) ^ 2 ≤ x := hz.2
      have hn : n ^ 2 ≤ x := by exact_mod_cast hz'
      exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hn)), rfl⟩
    have h := (Set.ncard_le_ncard sub (R.finite_toSet.image _)).trans
      (Set.ncard_image_le R.finite_toSet)
    have hc : (I x ∩ Q).ncard ≤ x.sqrt + 1 := by
      simpa only [Set.ncard_coe_finset, R, Finset.card_range] using h
    have hs : (x.sqrt : ℝ) ≤ √(x : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' x)
    exact (show ((I x ∩ Q).ncard : ℝ) ≤ x.sqrt + 1 by exact_mod_cast hc).trans (by linarith)
  have hroot : Tendsto (fun x : ℕ ↦ √(x : ℝ) / x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_div_self, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hzero : Tendsto (fun x : ℕ ↦ ((I x ∩ Q).ncard : ℝ) / x) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun x ↦ by positivity) ?_
      (by simpa only [zero_add] using hroot.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    filter_upwards [eventually_gt_atTop 0] with x hx
    change _ ≤ √(x : ℝ) / x + 1 / x
    rw [← add_div]
    exact div_le_div_of_nonneg_right (bound x) (by positivity)
  have ht : Tendsto (fun x : ℕ ↦ 1 - ((I x ∩ Q).ncard : ℝ) / x) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hcard : (I x).ncard = x := by
    simp only [I, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  have hsum : ((I x ∩ Q).ncard : ℝ) + (I x \ Q).ncard = x := by
    exact_mod_cast (Set.ncard_inter_add_ncard_sdiff_eq_ncard (I x) Q
      (Set.finite_Icc ..)).trans hcard
  have he : positiveNonsquares ∩ I x = I x \ Q := by
    ext z
    constructor
    · rintro ⟨⟨_, hzQ⟩, hzI⟩
      exact ⟨hzI, hzQ⟩
    · rintro ⟨hzI, hzQ⟩
      exact ⟨⟨lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hzI.1, hzQ⟩, hzI⟩
  change 1 - ((I x ∩ Q).ncard : ℝ) / x = ((positiveNonsquares ∩ I x).ncard : ℝ) / x
  rw [he]
  apply (eq_div_iff (by positivity : (x : ℝ) ≠ 0)).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity : (x : ℝ) ≠ 0)]
  linarith

example : ({z : ℤ | 0 < z} \ positiveNonsquares).Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ ((n : ℤ) + 1) ^ 2) := by
    intro i j hij
    have hi : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    have : (i : ℤ) = j := by nlinarith
    exact_mod_cast this
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  refine ⟨by change 0 < ((n : ℤ) + 1) ^ 2; positivity, ?_⟩
  intro h
  exact h.2 ⟨n + 1, by push_cast; rfl⟩

example :
    let f : ℤ → ℤ := fun z ↦ (z + 1) ^ 2
    ∀ a ∈ positiveNonsquares, ∃ W ⊆ positiveNonsquares, a ∈ W ∧
      Tendsto (fun x : ℕ ↦ ((W ∩ Set.Icc 1 (x : ℤ)).ncard : ℝ) / x) atTop (𝓝 1) ∧
      W.domRestrict f ∈ lipSubring W := by
  dsimp only
  apply (lip_sheaf_densityOne_nat positiveNonsquares (fun _ h ↦ h.1)
    positiveNonsquares_densityOne (fun z ↦ (z + 1) ^ 2)).mpr
  apply mem_lipSubring_iff.mpr
  intro S
  exact ⟨(Polynomial.X + 1) ^ 2, by simp [Set.domRestrict]⟩

example :
    let f := fun z : ℤ ↦ if z = 5 then (1 : ℤ) else 0
    ¬ ∀ a ∈ positiveNonsquares, ∃ W ⊆ positiveNonsquares, a ∈ W ∧
      Tendsto (fun x : ℕ ↦ ((W ∩ Set.Icc 1 (x : ℤ)).ncard : ℝ) / x) atTop (𝓝 1) ∧
      W.domRestrict f ∈ lipSubring W := by
  dsimp only
  let f := fun z : ℤ ↦ if z = 5 then (1 : ℤ) else 0
  intro hlocal
  have hf := (lip_sheaf_densityOne_nat positiveNonsquares (fun _ h ↦ h.1)
    positiveNonsquares_densityOne f).mp hlocal
  have haU : (3 : ℤ) ∈ positiveNonsquares := by
    refine ⟨by norm_num, ?_⟩
    rintro ⟨n, hn⟩
    have hn' : n ≤ 1 := by nlinarith
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn' with rfl | rfl <;> norm_num at hn
  have hbU : (5 : ℤ) ∈ positiveNonsquares := by
    refine ⟨by norm_num, ?_⟩
    rintro ⟨n, hn⟩
    have hn' : n ≤ 2 := by nlinarith
    have hn'' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn'' with rfl | rfl | rfl <;> norm_num at hn
  let a : positiveNonsquares := ⟨3, haU⟩
  let b : positiveNonsquares := ⟨5, hbU⟩
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf {a, b}
  have ha : p.eval 3 = 0 := by simpa [a, f, Set.domRestrict] using hp a (by simp)
  have hb : p.eval 5 = 1 := by simpa [b, f, Set.domRestrict] using hp b (by simp)
  have hd := Polynomial.sub_dvd_eval_sub (5 : ℤ) 3 p
  rw [ha, hb] at hd
  norm_num at hd

end MathlibExtTest.Algebra.LocallyIntegerPolynomialLipSheafDensityOneNat
