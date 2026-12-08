/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Sparsifying positive weights while preserving finitely many moments

Given `K` real test functions `φ k` on `N > K` points and positive weights `w`, there are
nonnegative weights `w'` with at least one zero entry and the same moments `∑ n, w' n * φ k n`. A
nonzero vector in the kernel of the `K × N` moment map exists since `N > K`; moving `w` along it
until the first coordinate reaches zero preserves every moment (the Carathéodory/Tchakaloff
reduction step).

## Main results

* `exists_nonneg_weights_eq_zero_moments_eq`
-/

@[expose] public section

/-- If `N > K` and `w n > 0` for all `n`, there is `w' ≥ 0` with some `w' n = 0` and
`∑ n, w' n * φ k n = ∑ n, w n * φ k n` for every `k`. -/
theorem exists_nonneg_weights_eq_zero_moments_eq
    {K N : ℕ} (hKN : N > K)
    (φ : Fin K → Fin N → ℝ) (w : Fin N → ℝ)
    (hw : ∀ n, w n > 0) :
    ∃ w' : Fin N → ℝ,
      (∀ n, 0 ≤ w' n) ∧
      (∃ n, w' n = 0) ∧
      (∀ k, ∑ n, w' n * φ k n = ∑ n, w n * φ k n) := by
  classical
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
    { toFun := fun a k => ∑ n, a n * φ k n
      map_add' := by
        intro a b
        funext k
        change (∑ n, (a n + b n) * φ k n) =
          (∑ n, a n * φ k n) + ∑ n, b n * φ k n
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n hn
        ring
      map_smul' := by
        intro c a
        funext k
        change (∑ n, (c * a n) * φ k n) =
          c * ∑ n, a n * φ k n
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        ring }
  have hnotinj : ¬Function.Injective T := by
    intro hT
    have hdim := LinearMap.finrank_le_finrank_of_injective hT
    have hbad : N ≤ K := by
      simpa using hdim
    omega
  simp only [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨x, y, hxy, hne⟩ := hnotinj
  let a : Fin N → ℝ := x - y
  have hane : a ≠ 0 := by
    dsimp [a]
    exact sub_ne_zero.mpr hne
  have hTa : T a = 0 := by
    dsimp [a]
    rw [map_sub, hxy, sub_self]
  have hacoord : ∃ p, a p ≠ 0 := by
    by_contra h
    push Not at h
    apply hane
    funext p
    exact h p
  obtain ⟨p, hap⟩ := hacoord
  let b : Fin N → ℝ := if a p > 0 then a else -a
  have hbpos : b p > 0 := by
    dsimp [b]
    split_ifs with hp
    · exact hp
    · have hlt : 0 > a p :=
        lt_of_le_of_ne (le_of_not_gt hp) hap
      exact neg_pos.mpr hlt
  have hTb : T b = 0 := by
    dsimp [b]
    split_ifs
    · exact hTa
    · rw [map_neg, hTa, neg_zero]
  have hb0 (k : Fin K) : ∑ n, b n * φ k n = 0 := by
    have hk := congrFun hTb k
    simpa [T] using hk
  let q : Fin N → ℝ := fun n => b n / w n
  let S : Finset ℝ := Finset.univ.image q
  have hS : S.Nonempty := by
    refine ⟨q p, ?_⟩
    simp [S]
  let σ : ℝ := S.max' hS
  have hq_le (n : Fin N) : q n ≤ σ := by
    dsimp [σ]
    exact Finset.le_max' S (q n) (by simp [S])
  have hσmem : σ ∈ S := by
    dsimp [σ]
    exact Finset.max'_mem S hS
  obtain ⟨j, hj, hqj⟩ := Finset.mem_image.mp hσmem
  have hqpos : q p > 0 := by
    dsimp [q]
    exact div_pos hbpos (hw p)
  have hσpos : σ > 0 :=
    lt_of_lt_of_le hqpos (hq_le p)
  let w' : Fin N → ℝ := fun n => w n - b n / σ
  have hw' (n : Fin N) : 0 ≤ w' n := by
    have hratio := hq_le n
    dsimp [q] at hratio
    have hbn : b n ≤ σ * w n :=
      (div_le_iff₀ (hw n)).mp hratio
    have hdiv : b n / σ ≤ w n := by
      apply (div_le_iff₀ hσpos).2
      simpa [mul_comm] using hbn
    dsimp [w']
    linarith
  have hqjeq : b j / w j = σ := by
    simpa [q] using hqj
  have hbjeq : b j = σ * w j :=
    (div_eq_iff (ne_of_gt (hw j))).mp hqjeq
  have hwj : w' j = 0 := by
    dsimp [w']
    apply sub_eq_zero.mpr
    apply (eq_div_iff (ne_of_gt hσpos)).2
    rw [hbjeq]
    ring
  refine ⟨w', hw', ⟨j, hwj⟩, ?_⟩
  intro k
  dsimp [w']
  calc
    ∑ n, (w n - b n / σ) * φ k n =
        ∑ n, (w n * φ k n - (b n * φ k n) / σ) := by
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = (∑ n, w n * φ k n) - (∑ n, b n * φ k n) / σ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    _ = ∑ n, w n * φ k n := by
      rw [hb0 k, zero_div, sub_zero]
