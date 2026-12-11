/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Limits of the scaled log-mean-exp

For a nonempty finite family of reals `a : ι → ℝ`, consider the scaled log-mean-exp
`γ ↦ -(1 / γ) * log ((∑ i, exp (-γ * a i)) / |ι|)`. As `γ → 0` (with `γ ≠ 0`) it tends to the
arithmetic mean of the `a i`, as `γ → +∞` to their minimum, and as `γ → -∞` to their maximum.
Minus the mean is the derivative at `0` of the unscaled
`γ ↦ log ((∑ i, exp (-γ * a i)) / |ι|)`; it is the outer minus in the scaled expression that
makes the limit plus the mean. The extreme limits
follow from the bounds `min a ≤ f γ ≤ min a + log |ι| / γ` for `γ > 0` (and their mirror images for
`γ < 0`).
-/

@[expose] public section

open Filter Topology Finset

namespace Real

section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma univ_nonempty_aux : (Finset.univ : Finset ι).Nonempty :=
  ⟨Classical.choice ‹Nonempty ι›, Finset.mem_univ _⟩

private lemma card_pos_aux : (0 : ℝ) < (Fintype.card ι : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

omit [Fintype ι] [Nonempty ι] in
private lemma hasDerivAt_neg_mul_const (c : ℝ) :
    HasDerivAt (fun γ : ℝ => -γ * c) (-c) 0 := by
  have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (-1 : ℝ)).mul_const c
  simp only [neg_mul, one_mul] at h2 ⊢; exact h2

omit [Fintype ι] [Nonempty ι] in
private lemma hasDerivAt_exp_neg (c : ℝ) :
    HasDerivAt (fun γ : ℝ => Real.exp (-γ * c)) (-c) 0 := by
  have hexp := (hasDerivAt_neg_mul_const c).exp
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hexp; exact hexp

omit [Nonempty ι] in
private lemma hasDerivAt_sum_exp (a : ι → ℝ) :
    HasDerivAt (fun γ : ℝ => ∑ i : ι, Real.exp (-γ * a i))
      (∑ i : ι, -(a i)) 0 := by
  have hsm := HasDerivAt.sum (u := Finset.univ) (fun i _ => hasDerivAt_exp_neg (a i))
  rwa [show (∑ i ∈ Finset.univ, fun γ : ℝ => Real.exp (-γ * a i)) =
      (fun γ : ℝ => ∑ i : ι, Real.exp (-γ * a i)) from
    funext (fun _ => by simp [Finset.sum_apply])] at hsm

private lemma hasDerivAt_log_mean_exp_zero (a : ι → ℝ) :
    HasDerivAt
      (fun γ => Real.log ((∑ i : ι, Real.exp (-γ * a i)) / (Fintype.card ι : ℝ)))
      (-(∑ i : ι, a i) / (Fintype.card ι : ℝ))
      0 := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := card_pos_aux
  have h_div := (hasDerivAt_sum_exp a).div_const (Fintype.card ι : ℝ)
  have hval_ne : (fun γ : ℝ => (∑ i : ι, Real.exp (-γ * a i)) / (Fintype.card ι : ℝ)) 0 ≠ 0 := by
    positivity
  have hlog := h_div.log hval_ne
  have hsimpl : (∑ i : ι, Real.exp (-(0 : ℝ) * a i)) / (Fintype.card ι : ℝ) = 1 := by
    simp [Finset.card_univ, ne_of_gt hn]
  rw [hsimpl] at hlog
  simp only [div_one, Finset.sum_neg_distrib] at hlog
  exact hlog

private lemma lower_bound_top (a : ι → ℝ) (γ : ℝ) (hγ : (0 : ℝ) < γ) :
    Finset.univ.inf' univ_nonempty_aux a ≤
      -(1 / γ) * Real.log ((∑ i : ι, Real.exp (-γ * a i)) / (Fintype.card ι : ℝ)) := by
  set m := Finset.univ.inf' univ_nonempty_aux a
  set S := ∑ i : ι, Real.exp (-γ * a i)
  set n := (Fintype.card ι : ℝ)
  have hn : (0 : ℝ) < n := card_pos_aux
  have hS : (0 : ℝ) < S := Finset.sum_pos (fun i _ => Real.exp_pos _) univ_nonempty_aux
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hle : S ≤ n * Real.exp (-γ * m) := by
    calc S = ∑ i : ι, Real.exp (-γ * a i) := rfl
    _ ≤ ∑ _i : ι, Real.exp (-γ * m) := by
        apply Finset.sum_le_sum; intro i _
        apply Real.exp_le_exp.mpr
        nlinarith [Finset.inf'_le a (Finset.mem_univ i)]
    _ = n * Real.exp (-γ * m) := by
        simp [Finset.sum_const, n, nsmul_eq_mul]
  have hdiv : S / n ≤ Real.exp (-γ * m) := by
    rw [div_le_iff₀ hn]; linarith [mul_comm n (Real.exp (-γ * m))]
  have hlog : Real.log (S / n) ≤ -γ * m := by
    calc Real.log (S / n) ≤ Real.log (Real.exp (-γ * m)) :=
          Real.log_le_log (div_pos hS hn) hdiv
    _ = -γ * m := Real.log_exp _
  rw [show -(1 / γ) = -γ⁻¹ from by ring]
  rw [show m = -γ⁻¹ * (-γ * m) from by field_simp]
  apply mul_le_mul_of_nonpos_left hlog
  simp [le_of_lt hγ]

private lemma upper_bound_top (a : ι → ℝ) (γ : ℝ) (hγ : (0 : ℝ) < γ) :
    -(1 / γ) * Real.log ((∑ i : ι, Real.exp (-γ * a i)) / (Fintype.card ι : ℝ)) ≤
      Finset.univ.inf' univ_nonempty_aux a + Real.log (Fintype.card ι : ℝ) / γ := by
  set m := Finset.univ.inf' univ_nonempty_aux a
  set S := ∑ i : ι, Real.exp (-γ * a i)
  set n := (Fintype.card ι : ℝ)
  have hn : (0 : ℝ) < n := card_pos_aux
  have hS : (0 : ℝ) < S := Finset.sum_pos (fun i _ => Real.exp_pos _) univ_nonempty_aux
  have hγne : γ ≠ 0 := ne_of_gt hγ
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty_aux a
  have hm_eq : m = a i₀ := hi₀
  have hge : Real.exp (-γ * m) ≤ S := by
    rw [hm_eq]
    change Real.exp (-γ * a i₀) ≤ ∑ i : ι, Real.exp (-γ * a i)
    apply Finset.single_le_sum (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)
  have hdiv : Real.exp (-γ * m) / n ≤ S / n :=
    div_le_div_of_nonneg_right hge (le_of_lt hn)
  have hlogge : -γ * m - Real.log n ≤ Real.log (S / n) := by
    calc -γ * m - Real.log n = Real.log (Real.exp (-γ * m) / n) := by
          rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hn), Real.log_exp]
    _ ≤ Real.log (S / n) := Real.log_le_log (div_pos (Real.exp_pos _) hn) hdiv
  rw [show -(1 / γ) = -γ⁻¹ from by ring]
  rw [show m + Real.log n / γ = -γ⁻¹ * (-γ * m - Real.log n) from by field_simp; ring]
  apply mul_le_mul_of_nonpos_left hlogge
  simp [le_of_lt hγ]

private lemma upper_bound_bot (a : ι → ℝ) (γ : ℝ) (hγ : γ < 0) :
    -(1 / γ) * Real.log ((∑ i : ι, Real.exp (-γ * a i)) / (Fintype.card ι : ℝ)) ≤
      Finset.univ.sup' univ_nonempty_aux a := by
  set M := Finset.univ.sup' univ_nonempty_aux a
  set S := ∑ i : ι, Real.exp (-γ * a i)
  set n := (Fintype.card ι : ℝ)
  have hn : (0 : ℝ) < n := card_pos_aux
  have hS : (0 : ℝ) < S := Finset.sum_pos (fun i _ => Real.exp_pos _) univ_nonempty_aux
  have hγne : γ ≠ 0 := ne_of_lt hγ
  have hle : S ≤ n * Real.exp (-γ * M) := by
    calc S = ∑ i : ι, Real.exp (-γ * a i) := rfl
    _ ≤ ∑ _i : ι, Real.exp (-γ * M) := by
        apply Finset.sum_le_sum; intro i _
        apply Real.exp_le_exp.mpr
        nlinarith [Finset.le_sup' a (Finset.mem_univ i)]
    _ = n * Real.exp (-γ * M) := by
        simp [Finset.sum_const, n, nsmul_eq_mul]
  have hdiv : S / n ≤ Real.exp (-γ * M) := by
    rw [div_le_iff₀ hn]; linarith [mul_comm n (Real.exp (-γ * M))]
  have hlog : Real.log (S / n) ≤ -γ * M := by
    calc Real.log (S / n) ≤ Real.log (Real.exp (-γ * M)) :=
          Real.log_le_log (div_pos hS hn) hdiv
    _ = -γ * M := Real.log_exp _
  rw [show -(1 / γ) = -γ⁻¹ from by ring]
  rw [show M = -γ⁻¹ * (-γ * M) from by field_simp]
  apply mul_le_mul_of_nonneg_left hlog
  simp; linarith

private lemma lower_bound_bot (a : ι → ℝ) (γ : ℝ) (hγ : γ < 0) :
    Finset.univ.sup' univ_nonempty_aux a - Real.log (Fintype.card ι : ℝ) / (-γ) ≤
      -(1 / γ) * Real.log ((∑ i : ι, Real.exp (-γ * a i)) / (Fintype.card ι : ℝ)) := by
  set M := Finset.univ.sup' univ_nonempty_aux a
  set S := ∑ i : ι, Real.exp (-γ * a i)
  set n := (Fintype.card ι : ℝ)
  have hn : (0 : ℝ) < n := card_pos_aux
  have hS : (0 : ℝ) < S := Finset.sum_pos (fun i _ => Real.exp_pos _) univ_nonempty_aux
  have hγne : γ ≠ 0 := ne_of_lt hγ
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' univ_nonempty_aux a
  have hM_eq : M = a i₀ := hi₀
  have hge : Real.exp (-γ * M) ≤ S := by
    rw [hM_eq]
    change Real.exp (-γ * a i₀) ≤ ∑ i : ι, Real.exp (-γ * a i)
    apply Finset.single_le_sum (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)
  have hdiv : Real.exp (-γ * M) / n ≤ S / n :=
    div_le_div_of_nonneg_right hge (le_of_lt hn)
  have hlogge : -γ * M - Real.log n ≤ Real.log (S / n) := by
    calc -γ * M - Real.log n = Real.log (Real.exp (-γ * M) / n) := by
          rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hn), Real.log_exp]
    _ ≤ Real.log (S / n) := Real.log_le_log (div_pos (Real.exp_pos _) hn) hdiv
  rw [show -(1 / γ) = -γ⁻¹ from by ring]
  rw [show M - Real.log n / (-γ) = -γ⁻¹ * (-γ * M - Real.log n) from by field_simp; ring]
  apply mul_le_mul_of_nonneg_left hlogge
  simp; linarith

end

/-- The scaled log-mean-exp `γ ↦ -(1 / γ) * log ((∑ i, exp (-γ * a i)) / |ι|)` of a nonempty
finite family tends to the mean of the family as `γ → 0`, to its minimum as `γ → +∞`, and to its
maximum as `γ → -∞`. -/
theorem tendsto_neg_one_div_mul_log_mean_exp {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    Tendsto
        (fun γ : ℝ =>
          -(1 / γ) * Real.log ((∑ i : ι, Real.exp (-γ * a i)) / (Fintype.card ι : ℝ)))
        (𝓝[≠] (0 : ℝ))
        (𝓝 ((∑ i : ι, a i) / (Fintype.card ι : ℝ))) ∧
    Tendsto
        (fun γ : ℝ =>
          -(1 / γ) * Real.log ((∑ i : ι, Real.exp (-γ * a i)) / (Fintype.card ι : ℝ)))
        atTop
        (𝓝 (Finset.univ.inf'
          ⟨Classical.choice ‹Nonempty ι›, Finset.mem_univ _⟩ a)) ∧
    Tendsto
        (fun γ : ℝ =>
          -(1 / γ) * Real.log ((∑ i : ι, Real.exp (-γ * a i)) / (Fintype.card ι : ℝ)))
        atBot
        (𝓝 (Finset.univ.sup'
          ⟨Classical.choice ‹Nonempty ι›, Finset.mem_univ _⟩ a)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hderiv := hasDerivAt_log_mean_exp_zero a
    have hslope := hderiv.tendsto_slope_zero
    have hf0 : Real.log ((∑ i : ι, Real.exp (-(0 : ℝ) * a i)) / (Fintype.card ι : ℝ)) = 0 := by
      simp [Finset.card_univ, ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)))]
    simp only [zero_add, hf0, sub_zero, smul_eq_mul] at hslope
    have hneg := hslope.neg
    simp only [neg_neg, neg_div] at hneg
    exact hneg.congr (fun γ => by ring)
  · set m := Finset.univ.inf' ⟨Classical.choice ‹Nonempty ι›, Finset.mem_univ _⟩ a
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds
        (show Tendsto (fun γ => m + Real.log (Fintype.card ι : ℝ) / γ) atTop (𝓝 m) from by
          have : Tendsto (fun γ : ℝ => Real.log (Fintype.card ι : ℝ) / γ) atTop (𝓝 0) :=
            Tendsto.div_atTop tendsto_const_nhds tendsto_id
          have h := this.const_add m
          simpa only [add_zero] using h)
    · filter_upwards [Filter.eventually_gt_atTop 0] with γ hγ
      exact lower_bound_top a γ hγ
    · filter_upwards [Filter.eventually_gt_atTop 0] with γ hγ
      exact upper_bound_top a γ hγ
  · set M := Finset.univ.sup' ⟨Classical.choice ‹Nonempty ι›, Finset.mem_univ _⟩ a
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun γ => M - Real.log (Fintype.card ι : ℝ) / (-γ)) atBot (𝓝 M) from by
          have h1 : Tendsto (fun γ : ℝ => -γ) atBot atTop := tendsto_neg_atBot_atTop
          have h2 : Tendsto (fun γ : ℝ => Real.log (Fintype.card ι : ℝ) / (-γ)) atBot (𝓝 0) :=
            Tendsto.div_atTop tendsto_const_nhds h1
          have h3 := h2.const_sub M
          simpa only [sub_zero] using h3)
        tendsto_const_nhds
    · filter_upwards [Filter.eventually_lt_atBot 0] with γ hγ
      exact lower_bound_bot a γ hγ
    · filter_upwards [Filter.eventually_lt_atBot 0] with γ hγ
      exact upper_bound_bot a γ hγ

end Real
