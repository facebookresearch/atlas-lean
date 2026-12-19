/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bounded unit response gives decay for positive linear recurrences

For time-varying positive linear maps on a space of real-valued functions, the
response to the constant-one input supplies a time-dependent weight. A uniform
upper bound on that response makes its weighted homogeneous step contractive.
Applying this comparison to both signs of a trajectory gives a coordinatewise
geometric bound from any positive restart, without a finiteness assumption on
the index type.
-/

public section

variable {ι : Type*}

private theorem monotone_of_nonnegative
    (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hA : ∀ u, 0 ≤ u → 0 ≤ A u) : Monotone A := by
  intro u v huv i
  have h : 0 ≤ v - u := fun j ↦ sub_nonneg.mpr (huv j)
  simpa only [map_sub, Pi.zero_apply, Pi.sub_apply, sub_nonneg] using hA (v - u) h i

private theorem le_scaled_unitResponse
    (A : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (r x : ℕ → ι → ℝ)
    (hA : ∀ k u, 0 ≤ u → 0 ≤ A k u) {M rate : ℝ} (hM : 0 ≤ M) (hRate : 0 ≤ rate)
    (weighted : ∀ k, A k (r k) ≤ rate • r (k + 1))
    (step : ∀ k, x (k + 1) = A k (x k)) (N : ℕ) (initial : x N ≤ M • r N) (n : ℕ) :
    x (N + n) ≤ (M * rate ^ n) • r (N + n) := by
  induction n with
  | zero => simpa only [Nat.add_zero, pow_zero, mul_one] using initial
  | succ n ih =>
    rw [Nat.add_succ, step (N + n), pow_succ]
    calc
      A (N + n) (x (N + n)) ≤ A (N + n) ((M * rate ^ n) • r (N + n)) :=
        monotone_of_nonnegative (A (N + n)) (hA (N + n)) ih
      _ = (M * rate ^ n) • A (N + n) (r (N + n)) := map_smul _ _ _
      _ ≤ (M * rate ^ n) • (rate • r (N + n + 1)) := by
        intro i
        simpa only [Pi.smul_apply, smul_eq_mul] using
          mul_le_mul_of_nonneg_left (weighted (N + n) i) (mul_nonneg hM (pow_nonneg hRate n))
      _ = (M * (rate ^ n * rate)) • r (N + n + 1) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        ring

/-- For a bounded zero-initial response to unit input and a homogeneous recurrence on
real-valued functions, the same coordinatewise geometric estimate holds at every
coordinate from every positive restart. The map need only preserve nonnegativity. -/
theorem abs_le_geometric_of_bounded_positive_unit_response
    (A : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (r x : ℕ → ι → ℝ)
    (hA : ∀ k u, 0 ≤ u → 0 ≤ A k u) (rzero : r 0 = 0)
    (rstep : ∀ k, r (k + 1) = A k (r k) + (fun _ ↦ 1))
    (xstep : ∀ k, x (k + 1) = A k (x k)) {C M : ℝ} (hC : 1 ≤ C) (hM : 0 ≤ M)
    (bounded : ∀ k i, r k i ≤ C) (N : ℕ) (hN : 0 < N) (initial : ∀ i, |x N i| ≤ M)
    (n : ℕ) (i : ι) : |x (N + n) i| ≤ (M * (1 - 1 / C) ^ n) * C := by
  let rate : ℝ := 1 - 1 / C
  have Cpos : 0 < C := zero_lt_one.trans_le hC
  have rate0 : 0 ≤ rate := sub_nonneg.mpr (by
    simpa only [div_one] using one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) hC)
  have r0 (k : ℕ) : 0 ≤ r k := by
    induction k with
    | zero => rw [rzero]
    | succ k ih =>
      rw [rstep k]
      intro j
      change 0 ≤ A k (r k) j + 1
      exact add_nonneg (hA k _ ih j) zero_le_one
  have one_le_restart (j : ι) : 1 ≤ r N j := by
    cases N with
    | zero => exact (Nat.lt_irrefl 0 hN).elim
    | succ k =>
      rw [rstep k]
      change 1 ≤ A k (r k) j + 1
      exact le_add_of_nonneg_left (hA k _ (r0 k) j)
  have weighted (k : ℕ) : A k (r k) ≤ rate • r (k + 1) := by
    intro j
    have hdiv : r (k + 1) j / C ≤ 1 := (div_le_iff₀ Cpos).mpr (by
      simpa only [one_mul] using bounded (k + 1) j)
    have h := congrFun (rstep k) j
    change r (k + 1) j = A k (r k) j + 1 at h
    change A k (r k) j ≤ (1 - 1 / C) * r (k + 1) j
    rw [sub_mul, one_mul, one_div_mul_eq_div]
    linarith
  have upperStart (j : ι) : M ≤ (M • r N) j := by
    change M ≤ M * r N j
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_restart j) hM
  have initPos : x N ≤ M • r N := fun j ↦ (abs_le.mp (initial j)).2.trans (upperStart j)
  have initNeg : -x N ≤ M • r N :=
    fun j ↦ (neg_le.mp (abs_le.mp (initial j)).1).trans (upperStart j)
  have stepNeg (k : ℕ) : -x (k + 1) = A k (-x k) := by
    rw [xstep k, (A k).map_neg]
  have hi := le_scaled_unitResponse A r x hA hM rate0 weighted xstep N initPos n i
  have hn := le_scaled_unitResponse A r (fun k ↦ -x k) hA hM rate0 weighted
    stepNeg N initNeg n i
  have bound : ((M * rate ^ n) • r (N + n)) i ≤ (M * rate ^ n) * C :=
    mul_le_mul_of_nonneg_left (bounded (N + n) i) (mul_nonneg hM (pow_nonneg rate0 n))
  exact abs_le.mpr ⟨neg_le.mp (hn.trans bound), hi.trans bound⟩
