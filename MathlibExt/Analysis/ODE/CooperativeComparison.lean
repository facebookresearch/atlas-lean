/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison for finite cooperative differential inequalities

At first contact with the boundary of the positive orthant, a small positive exponential barrier
forces the derivative in every vanishing coordinate to be positive. This gives the non-strict
comparison after the barrier is removed.

Sources: Kozlov, Radosavljevic, Tkachev and Wennergren, arXiv:1608.04492v1, §3, Lemma 2;
doi:10.1007/s00285-021-01701-3, §3.1, Proposition 1. Differentiable case derived here.
-/

@[expose] public section

open Set Filter Real
open scoped Topology BigOperators

namespace CooperativeComparison

private lemma impossible_left_contact {u : ℝ → ℝ} {v x l : ℝ} (hl : l < x)
    (h : HasDerivAt u v x) (hv : 0 < v) (hz : u x = 0)
    (hp : ∀ y ∈ Ico l x, 0 ≤ u y) : False := by
  have H := (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)).eventually (Ioi_mem_nhds hv)
  obtain ⟨y, hy, hs⟩ := (Filter.Eventually.and (Ico_mem_nhdsLT hl) H).exists
  have hsl : 0 < (u y - u x) / (y - x) := by simpa only [slope_def_field, mem_Ioi] using hs
  exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (by rw [hz, sub_zero]; exact hp y hy)
    (sub_nonpos.mpr hy.2.le))) hsl

private lemma positive_on_box {ι : Type*} [Finite ι] {b : ℝ} {u du : ℝ → ι → ℝ}
    (hu : ∀ i, ContinuousOn (fun s => u s i) (Icc 0 b))
    (hd : ∀ s ∈ Ioc 0 b, ∀ i, HasDerivAt (fun t => u t i) (du s i) s)
    (h0 : ∀ i, 0 < u 0 i)
    (hin : ∀ s ∈ Ioc 0 b, 0 ≤ u s → ∀ i, u s i = 0 → 0 < du s i) :
    ∀ s ∈ Icc 0 b, ∀ i, 0 < u s i := by
  classical
  let bad (i : ι) := {s ∈ Icc (0 : ℝ) b | u s i ≤ 0}
  have hcl : IsClosed (⋃ i, bad i) := isClosed_iUnion_of_finite fun i =>
    isClosed_Icc.isClosed_le (hu i) continuousOn_const
  have hsub : (⋃ i, bad i) ⊆ Icc 0 b := by
    intro x hx; obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact hi.1
  intro t ht j
  by_contra! hn
  have hne : (⋃ i, bad i).Nonempty := ⟨t, mem_iUnion.mpr ⟨j, ht, hn⟩⟩
  obtain ⟨s, hs, hleast⟩ := (isCompact_Icc.of_isClosed_subset hcl hsub).exists_isLeast hne
  obtain ⟨k, hk⟩ := mem_iUnion.mp hs
  have hx : s ∈ Icc 0 b := hsub hs
  have hs0 : 0 < s := hx.1.lt_of_ne (by rintro rfl; exact (h0 k).not_ge hk.2)
  have before (x : ℝ) (h : x ∈ Ico 0 s) (i : ι) : 0 < u x i := by
    by_contra! hh
    exact h.2.not_ge (hleast (mem_iUnion.mpr ⟨i, ⟨h.1, h.2.le.trans hx.2⟩, hh⟩))
  have hnon (i : ι) : 0 ≤ u s i := by
    have hh := (hd s ⟨hs0,hx.2⟩ i).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s))
    apply ge_of_tendsto hh
    filter_upwards [Ico_mem_nhdsLT hs0] with x h using (before x h i).le
  have hz := le_antisymm hk.2 (hnon k)
  exact impossible_left_contact hs0 (hd s ⟨hs0,hx.2⟩ k) (hin s ⟨hs0,hx.2⟩ hnon k hz) hz
    (fun x h => (before x h k).le)

/-- A supersolution of a cooperative linear system stays nonnegative on `[0,b]`.
Hypotheses: the coordinate type is finite.
Hypotheses: `u` is coordinatewise continuous on `[0,b]`, differentiable on `(0,b]` with
 derivative `du`, and `u(0) ≥ 0`.
Hypotheses: on `(0,b]`, `du ≥ A u`, all off-diagonal entries of `A` are nonnegative, and
 every row sum of `A` is at most the same real constant `C`.
Sources: arXiv:1608.04492v1, §3, Lemma 2; differentiable comparison proved by a barrier. -/
theorem nonneg_of_mulVec_le_deriv {ι : Type*} [Fintype ι] {b C : ℝ}
    (A : ℝ → Matrix ι ι ℝ) (u du : ℝ → ι → ℝ)
    (hu : ∀ i, ContinuousOn (fun s => u s i) (Icc 0 b))
    (hd : ∀ s ∈ Ioc 0 b, ∀ i, HasDerivAt (fun t => u t i) (du s i) s)
    (h0 : 0 ≤ u 0) (hcmp : ∀ s ∈ Ioc 0 b, (A s).mulVec (u s) ≤ du s)
    (hA : ∀ s ∈ Ioc 0 b, ∀ i j, i ≠ j → 0 ≤ A s i j)
    (hC : ∀ s ∈ Ioc 0 b, ∀ i, ∑ j, A s i j ≤ C) : ∀ s ∈ Icc 0 b, 0 ≤ u s := by
  classical
  let E (t : ℝ) := exp ((C+1)*t)
  have hE (t : ℝ) : HasDerivAt E ((C+1)*E t) t := by
    unfold E
    convert (((hasDerivAt_id t).const_mul (C+1)).exp) using 1 <;> dsimp <;> ring
  intro t ht i
  change 0 ≤ u t i
  by_contra! hn
  let ε := -(u t i) / (2 * E t)
  have he : 0 < ε := div_pos (neg_pos.mpr hn) (mul_pos (by norm_num) (exp_pos _))
  let g (s : ℝ) (j : ι) := u s j + ε * E s
  let dg (s : ℝ) (j : ι) := du s j + ε * ((C+1) * E s)
  have hg := positive_on_box (u := g) (du := dg) (b := b)
    (fun j => (hu j).add ((continuous_const.mul (continuous_iff_continuousAt.mpr
      fun s => (hE s).continuousAt)).continuousOn))
    (fun s hs j => (hd s hs j).add ((hE s).const_mul ε))
    (fun j => add_pos_of_nonneg_of_pos (h0 j) (mul_pos he (exp_pos _))) (by
      intro s hs hg j hj
      have hn' : 0 ≤ (A s).mulVec (g s) j := by
        apply Finset.sum_nonneg; intro k _
        by_cases h : k = j
        · subst k; simp [hj]
        · exact mul_nonneg (hA s hs j k (Ne.symm h)) (hg k)
      have heq : (A s).mulVec (g s) j = (A s).mulVec (u s) j + (∑ k, A s j k) * (ε * E s) := by
        simp only [Matrix.mulVec, dotProduct, g, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      have hδ : 0 < ε * E s := mul_pos he (exp_pos _)
      have hrow := mul_le_mul_of_nonneg_right (hC s hs j) hδ.le
      have hc := hcmp s hs j
      change 0 < du s j + ε * ((C + 1) * E s)
      rw [heq] at hn'
      linarith [show 0 < ε * E s from mul_pos he (exp_pos _),
        show ε * ((C+1)*E s) = C*(ε*E s) + ε*E s by ring])
  have hp := hg t ht i
  change 0 < u t i + (-(u t i) / (2 * E t)) * E t at hp
  have hEt : E t ≠ 0 := (exp_pos _).ne'
  have hc : (-(u t i) / (2 * E t)) * E t = -(u t i) / 2 := by
    rw [← div_div, div_mul_cancel₀ _ hEt]
  rw [hc] at hp; linarith

end CooperativeComparison
