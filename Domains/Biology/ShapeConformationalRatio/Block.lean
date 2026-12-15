/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-! # Moments of sums of scores over independent coordinates -/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Block

variable {n : ℕ} {φ α : ℝ → ℝ}

/- `∏ i, φ (x i) * α (x i) ^ e i` and its integral. -/
theorem integral_term (e : Fin n → ℕ) :
    ∫ x : Fin n → ℝ, ∏ j, (φ (x j) * α (x j) ^ e j) = ∏ j, ∫ y : ℝ, φ y * α y ^ e j :=
  integral_fintype_prod_volume_eq_prod (fun j y => φ y * α y ^ e j)

theorem integrable_term (e : Fin n → ℕ) (h : ∀ j, Integrable (fun y => φ y * α y ^ e j)) :
    Integrable (fun x : Fin n → ℝ => ∏ j, (φ (x j) * α (x j) ^ e j)) :=
  Integrable.fintype_prod_dep (μ := fun _ => volume) (f := fun j y => φ y * α y ^ e j) h

theorem pair_term (x : Fin n → ℝ) (i i' : Fin n) :
    (∏ j, φ (x j)) * (α (x i) * α (x i')) =
      ∏ j, (φ (x j) * α (x j) ^ ((if j = i then 1 else 0) + (if j = i' then 1 else 0))) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  · simp_rw [pow_ite, pow_one, pow_zero]
    simp
  · simp_rw [pow_ite, pow_one, pow_zero]
    simp

theorem single_term (x : Fin n → ℝ) (i : Fin n) :
    (∏ j, φ (x j)) * α (x i) = ∏ j, (φ (x j) * α (x j) ^ (if j = i then 1 else 0)) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [pow_ite, pow_one, pow_zero]
  simp


/- The hypotheses on one coordinate: a probability density `φ`, with a mean-zero square
integrable score `α`. -/
structure Data (φ α : ℝ → ℝ) : Prop where
  int0 : Integrable φ
  one : ∫ y, φ y = 1
  int1 : Integrable (fun y => φ y * α y)
  mean : ∫ y, φ y * α y = 0
  int2 : Integrable (fun y => φ y * α y ^ 2)

theorem Data.neg (h : Data φ α) : Data φ (fun y => -α y) where
  int0 := h.int0
  one := h.one
  int1 := by simpa using h.int1.neg
  mean := by simp [integral_neg, h.mean]
  int2 := by simpa using h.int2

theorem Data.int_pow (h : Data φ α) {m : ℕ} (hm : m ≤ 2) :
    Integrable (fun y => φ y * α y ^ m) := by
  interval_cases m
  · simpa using h.int0
  · simpa using h.int1
  · exact h.int2

theorem Data.integral_pow_zero (h : Data φ α) : ∫ y, φ y * α y ^ 0 = 1 := by simpa using h.one
theorem Data.integral_pow_one (h : Data φ α) : ∫ y, φ y * α y ^ 1 = 0 := by simpa using h.mean

theorem integral_P (h : Data φ α) :
    ∫ x : Fin n → ℝ, ∏ j, φ (x j) = 1 := by
  have := integral_term (φ := φ) (α := α) (n := n) (fun _ => 0)
  simp only [pow_zero, mul_one] at this
  rw [this]; simp [h.one]

theorem integrable_P (h : Data φ α) : Integrable (fun x : Fin n → ℝ => ∏ j, φ (x j)) := by
  have := integrable_term (φ := φ) (α := α) (n := n) (fun _ => 0)
    (fun j => by simpa using h.int0)
  simpa using this

theorem integral_PA (h : Data φ α) :
    ∫ x : Fin n → ℝ, (∏ j, φ (x j)) * ∑ i, α (x i) = 0 := by
  have e : (fun x : Fin n → ℝ => (∏ j, φ (x j)) * ∑ i, α (x i)) =
      fun x => ∑ i, ∏ j, (φ (x j) * α (x j) ^ (if j = i then 1 else 0)) := by
    funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => single_term x i
  have hint : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ =>
      ∏ j, (φ (x j) * α (x j) ^ (if j = i then 1 else 0))) := fun i =>
    integrable_term _ fun j => h.int_pow (by split_ifs <;> norm_num)
  rw [e, integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_term]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h.mean)

theorem integrable_PA (h : Data φ α) :
    Integrable (fun x : Fin n → ℝ => (∏ j, φ (x j)) * ∑ i, α (x i)) := by
  have e : (fun x : Fin n → ℝ => (∏ j, φ (x j)) * ∑ i, α (x i)) =
      fun x => ∑ i, ∏ j, (φ (x j) * α (x j) ^ (if j = i then 1 else 0)) := by
    funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => single_term x i
  rw [e]
  exact integrable_finsetSum _ fun i _ =>
    integrable_term _ fun j => h.int_pow (by split_ifs <;> norm_num)

theorem pair_expand (x : Fin n → ℝ) :
    (∏ j, φ (x j)) * (∑ i, α (x i)) ^ 2 = ∑ i, ∑ i', ∏ j, (φ (x j) *
      α (x j) ^ ((if j = i then 1 else 0) + (if j = i' then 1 else 0))) := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ => pair_term x i i'

theorem integrable_PA2 (h : Data φ α) :
    Integrable (fun x : Fin n → ℝ => (∏ j, φ (x j)) * (∑ i, α (x i)) ^ 2) := by
  simp_rw [pair_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
    integrable_term _ fun j => h.int_pow (by split_ifs <;> norm_num)

theorem integral_PA2 (h : Data φ α) :
    ∫ x : Fin n → ℝ, (∏ j, φ (x j)) * (∑ i, α (x i)) ^ 2 = n * ∫ y, φ y * α y ^ 2 := by
  simp_rw [pair_expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
    integrable_term _ fun j => h.int_pow (by split_ifs <;> norm_num)]
  have hi : ∀ i : Fin n, ∫ x : Fin n → ℝ, ∑ i', ∏ j, (φ (x j) *
      α (x j) ^ ((if j = i then 1 else 0) + (if j = i' then 1 else 0))) =
      ∫ y, φ y * α y ^ 2 := by
    intro i
    rw [integral_finsetSum _ fun i' _ => integrable_term _ fun j => h.int_pow
      (by split_ifs <;> norm_num)]
    simp_rw [integral_term]
    rw [Finset.sum_eq_single i]
    · rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj, h.one]
      · simp
    · intro i' _ hi'
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have : i ≠ i' := fun e => hi' e.symm
      simpa [this] using h.mean
    · simp
  simp_rw [hi]
  simp

end Domains.Biology.ShapeConformationalRatio.Block
