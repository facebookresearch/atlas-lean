/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRRecovered

/-!
# Bounds on the survival products

Elementary bounds on `π_k(j) = ∏_{i < j} (1 - k / (X₀ - 2 i - 1))`, writing `a_j = X₀ - 2 j` for
the number of free half-edges after `j` firings:

* `sq_survProd_one_le`: `π₁(j)² ≤ a_j / X₀`;
* `div_le_sq_survProd_one`: `a_j / X₀ ≤ π₁(j)² (1 + 1 / (a_j - 2))`;
* `survProd_ge`: `π_k(j) ≥ π₁(j)^k (1 - k² / (2 (a_j - 1)))`;
* `sumInv_ge`: `∑_{i < j} 1 / π₁(i) ≥ X₀ (1 - 1 / (a_j - 1)) (1 - π₁(j))`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset

theorem survProd_zero (X₀ k : ℕ) : survProd X₀ k 0 = 1 := by simp [survProd]

-- `π₁(j)² ≤ a_j / X₀`.
theorem sq_survProd_one_le {X₀ j : ℕ} (hX : 0 < X₀) (hj : 2 * j ≤ X₀) :
    survProd X₀ 1 j ^ 2 ≤ ((X₀ : ℝ) - 2 * j) / X₀ := by
  have hX' : (0 : ℝ) < X₀ := by exact_mod_cast hX
  induction j with
  | zero => simp [survProd_zero, div_self hX'.ne']
  | succ j ih =>
    have ih := ih (by omega)
    set a : ℝ := (X₀ : ℝ) - 2 * j
    have ha : (2 : ℝ) ≤ a := by
      have : ((2 * (j + 1) : ℕ) : ℝ) ≤ X₀ := by exact_mod_cast hj
      push_cast at this; simp only [a]; linarith
    rw [survProd_succ]
    have hfac : 1 - ((1 : ℕ) : ℝ) / ((X₀ : ℝ) - 2 * j - 1) = (a - 2) / (a - 1) := by
      simp only [a]; push_cast
      field_simp [show (X₀ : ℝ) - 2 * j - 1 ≠ 0 by linarith]
      ring
    rw [hfac, mul_pow]
    have h1 : ((a - 2) / (a - 1)) ^ 2 * a ≤ a - 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by linarith) 2)]
      nlinarith
    calc survProd X₀ 1 j ^ 2 * ((a - 2) / (a - 1)) ^ 2
        ≤ a / X₀ * ((a - 2) / (a - 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ((a - 2) / (a - 1)) ^ 2 * a / X₀ := by ring
      _ ≤ (a - 2) / X₀ := div_le_div_of_nonneg_right h1 hX'.le
      _ = ((X₀ : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) / X₀ := by simp only [a]; push_cast; ring

-- `a_j / X₀ ≤ π₁(j)² (1 + 1 / (a_j - 2))`.
theorem div_le_sq_survProd_one {X₀ j : ℕ} (hj : 2 * j + 3 ≤ X₀) :
    ((X₀ : ℝ) - 2 * j) / X₀ ≤ survProd X₀ 1 j ^ 2 * (1 + 1 / ((X₀ : ℝ) - 2 * j - 2)) := by
  have hX' : (3 : ℝ) ≤ X₀ := by exact_mod_cast (by omega : 3 ≤ X₀)
  induction j with
  | zero =>
    simp only [survProd_zero, Nat.cast_zero, mul_zero, sub_zero, one_pow, one_mul]
    rw [div_self (by linarith)]
    have : 0 ≤ 1 / ((X₀ : ℝ) - 2) := by apply div_nonneg <;> linarith
    linarith
  | succ j ih =>
    have ih := ih (by omega)
    set a : ℝ := (X₀ : ℝ) - 2 * j
    have ha : (5 : ℝ) ≤ a := by
      have : ((2 * (j + 1) + 3 : ℕ) : ℝ) ≤ X₀ := by exact_mod_cast hj
      push_cast at this; simp only [a]; linarith
    rw [survProd_succ]
    have hfac : 1 - ((1 : ℕ) : ℝ) / ((X₀ : ℝ) - 2 * j - 1) = (a - 2) / (a - 1) := by
      simp only [a]; push_cast
      field_simp [show (X₀ : ℝ) - 2 * j - 1 ≠ 0 by linarith]
      ring
    rw [hfac, mul_pow,
      show (X₀ : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) = a - 2 by simp only [a]; push_cast; ring,
      show a - 2 - 2 = a - 4 by ring]
    have hXpos : (0 : ℝ) < X₀ := by linarith
    have hstep : (a - 2) / X₀ = a / X₀ * ((a - 2) / a) := by
      field_simp
    rw [hstep]
    have hih : a / X₀ * ((a - 2) / a) ≤
        survProd X₀ 1 j ^ 2 * (1 + 1 / (a - 2)) * ((a - 2) / a) :=
      mul_le_mul_of_nonneg_right ih (by apply div_nonneg <;> linarith)
    refine hih.trans ?_
    have hπ : 0 ≤ survProd X₀ 1 j ^ 2 := sq_nonneg _
    have key : (1 + 1 / (a - 2)) * ((a - 2) / a) ≤
        ((a - 2) / (a - 1)) ^ 2 * (1 + 1 / (a - 4)) := by
      have h2 : a - 2 ≠ 0 := by linarith
      have h4 : a - 4 ≠ 0 := by linarith
      have h1 : a - 1 ≠ 0 := by linarith
      have h0 : a ≠ 0 := by linarith
      rw [show (1 + 1 / (a - 2)) * ((a - 2) / a) = (a - 1) / a by field_simp; ring,
        show ((a - 2) / (a - 1)) ^ 2 * (1 + 1 / (a - 4)) =
          (a - 2) ^ 2 * (a - 3) / ((a - 1) ^ 2 * (a - 4)) by field_simp; ring]
      rw [div_le_div_iff₀ (by linarith) (mul_pos (pow_pos (by linarith) 2) (by linarith))]
      nlinarith [sq_nonneg (a - 2)]
    calc survProd X₀ 1 j ^ 2 * (1 + 1 / (a - 2)) * ((a - 2) / a)
        = survProd X₀ 1 j ^ 2 * ((1 + 1 / (a - 2)) * ((a - 2) / a)) := by ring
      _ ≤ survProd X₀ 1 j ^ 2 * (((a - 2) / (a - 1)) ^ 2 * (1 + 1 / (a - 4))) :=
          mul_le_mul_of_nonneg_left key hπ
      _ = survProd X₀ 1 j ^ 2 * ((a - 2) / (a - 1)) ^ 2 * (1 + 1 / (a - 4)) := by ring

/-- The factor inequality `(1 - y)^k (1 - k² y²) ≤ 1 - k y` for `0 ≤ y ≤ 1`, `k y ≤ 1`. -/
private theorem one_sub_pow_mul_le (k : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hky : k * y ≤ 1) :
    (1 - y) ^ k * (1 - k ^ 2 * y ^ 2) ≤ 1 - k * y := by
  have hb : 1 + k * y ≤ (1 + y) ^ k := one_add_mul_le_pow (by linarith) k
  have hprod : (1 - y) ^ k * (1 + y) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h1 : (1 - y) ^ k * (1 + k * y) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) k)) hprod
  have h2 : 0 ≤ 1 - k * y := by linarith
  calc (1 - y) ^ k * (1 - k ^ 2 * y ^ 2) = (1 - y) ^ k * (1 + k * y) * (1 - k * y) := by ring
    _ ≤ 1 * (1 - k * y) := mul_le_mul_of_nonneg_right h1 h2
    _ = 1 - k * y := one_mul _

/-- `π_k(j) ≥ π₁(j)^k (1 - k² ∑_{i < j} 1 / (a_i - 1)²)`. -/
private theorem survProd_ge_aux {X₀ k j : ℕ} (hj : (k : ℝ) + 3 < (X₀ : ℝ) - 2 * j) :
    survProd X₀ 1 j ^ k * (1 - (k : ℝ) ^ 2 *
        ∑ i ∈ range j, 1 / ((X₀ : ℝ) - 2 * i - 1) ^ 2) ≤ survProd X₀ k j := by
  induction j with
  | zero => simp [survProd_zero]
  | succ j ih =>
    have hj' : (k : ℝ) + 3 < (X₀ : ℝ) - 2 * j := by push_cast at hj; linarith
    have ih' := ih hj'
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    set a : ℝ := (X₀ : ℝ) - 2 * j
    set y : ℝ := 1 / (a - 1)
    have ha1 : 0 < a - 1 := by linarith
    have hy0 : 0 ≤ y := by positivity
    have hky : (k : ℝ) * y ≤ 1 := by
      simp only [y]; rw [mul_one_div, div_le_one ha1]; linarith
    have hy1 : y ≤ 1 := by
      simp only [y]; rw [div_le_one ha1]; linarith
    set S : ℝ := ∑ i ∈ range j, 1 / ((X₀ : ℝ) - 2 * i - 1) ^ 2
    have hS0 : 0 ≤ S := sum_nonneg fun i _ => by positivity
    rw [survProd_succ, survProd_succ, sum_range_succ]
    have hfk : 1 - (k : ℝ) / ((X₀ : ℝ) - 2 * j - 1) = 1 - k * y := by
      simp only [y, a]; ring
    have hf1 : 1 - ((1 : ℕ) : ℝ) / ((X₀ : ℝ) - 2 * j - 1) = 1 - y := by
      simp only [y, a]; push_cast; ring
    have hlast : 1 / ((X₀ : ℝ) - 2 * j - 1) ^ 2 = y ^ 2 := by
      simp only [y, a]; rw [div_pow, one_pow]
    rw [hfk, hf1, hlast, mul_pow]
    have hπk : 0 < survProd X₀ k j := survProd_pos (by linarith)
    have hπ1 : 0 < survProd X₀ 1 j := survProd_pos (by push_cast; linarith)
    have h1y : 0 ≤ (1 - y) ^ k := pow_nonneg (by linarith) k
    have h1ky : 0 ≤ 1 - k * y := by linarith
    by_cases hA : 0 ≤ 1 - (k : ℝ) ^ 2 * S
    · have hB : 0 ≤ 1 - (k : ℝ) ^ 2 * y ^ 2 := by
        have hky0 : 0 ≤ (k : ℝ) * y := mul_nonneg hk hy0
        have h : (k * y) * (k * y) ≤ 1 * 1 := mul_le_mul hky hky hky0 zero_le_one
        have he : (k : ℝ) ^ 2 * y ^ 2 = (k * y) * (k * y) := by ring
        linarith
      have hfac := one_sub_pow_mul_le k hy0 hy1 hky
      calc survProd X₀ 1 j ^ k * (1 - y) ^ k * (1 - (k : ℝ) ^ 2 * (S + y ^ 2))
          ≤ survProd X₀ 1 j ^ k * (1 - y) ^ k *
              ((1 - (k : ℝ) ^ 2 * S) * (1 - (k : ℝ) ^ 2 * y ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hπ1.le k) h1y)
            nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) hS0)
              (mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg y))]
        _ = (survProd X₀ 1 j ^ k * (1 - (k : ℝ) ^ 2 * S)) *
              ((1 - y) ^ k * (1 - (k : ℝ) ^ 2 * y ^ 2)) := by ring
        _ ≤ (survProd X₀ 1 j ^ k * (1 - (k : ℝ) ^ 2 * S)) * (1 - k * y) :=
            mul_le_mul_of_nonneg_left hfac (mul_nonneg (pow_nonneg hπ1.le k) hA)
        _ ≤ survProd X₀ k j * (1 - k * y) := mul_le_mul_of_nonneg_right ih' h1ky
    · push Not at hA
      have hneg : survProd X₀ 1 j ^ k * (1 - y) ^ k * (1 - (k : ℝ) ^ 2 * (S + y ^ 2)) ≤ 0 := by
        refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hπ1.le k) h1y) ?_
        nlinarith [sq_nonneg (k : ℝ), sq_nonneg y]
      exact hneg.trans (mul_nonneg hπk.le h1ky)

/-- `∑_{i < j} 1 / (a_i - 1)² ≤ 1 / (2 (a_j - 1))`. -/
private theorem sum_inv_sq_le {X₀ j : ℕ} (hj : (2 : ℝ) < (X₀ : ℝ) - 2 * j) :
    ∑ i ∈ range j, 1 / ((X₀ : ℝ) - 2 * i - 1) ^ 2 ≤ 1 / (2 * ((X₀ : ℝ) - 2 * j - 1)) := by
  have key : ∀ m ≤ j, ∑ i ∈ range m, 1 / ((X₀ : ℝ) - 2 * i - 1) ^ 2 ≤
      1 / (2 * ((X₀ : ℝ) - 2 * m - 1)) - 1 / (2 * ((X₀ : ℝ) - 1)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : (m : ℝ) + 1 ≤ j := by exact_mod_cast hm
      have ih := ih (by omega)
      rw [sum_range_succ]
      set a : ℝ := (X₀ : ℝ) - 2 * m
      have ha : 4 < a := by simp only [a]; linarith
      have hstep : 1 / (a - 1) ^ 2 ≤ 1 / (2 * (a - 2 - 1)) - 1 / (2 * (a - 1)) := by
        have h1 : 0 < a - 1 := by linarith
        have h3 : 0 < a - 3 := by linarith
        have h3' : a - 2 - 1 ≠ 0 := by linarith
        have h1' : a - 1 ≠ 0 := by linarith
        rw [show 1 / (2 * (a - 2 - 1)) - 1 / (2 * (a - 1)) = 1 / ((a - 1) * (a - 3)) by
          rw [div_sub_div _ _ (by positivity) (by positivity), show a - 3 = a - 2 - 1 by ring]
          field_simp
          ring]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      push_cast
      rw [show (X₀ : ℝ) - 2 * ((m : ℝ) + 1) = a - 2 by simp only [a]; ring]
      linarith
  have h := key j le_rfl
  have : 0 ≤ 1 / (2 * ((X₀ : ℝ) - 1)) := by
    apply div_nonneg zero_le_one; nlinarith
  linarith

-- **Lower bound on `π_k`.** `π_k(j) ≥ π₁(j)^k (1 - k² / (2 (a_j - 1)))`.
theorem survProd_ge {X₀ k j : ℕ} (hj : (k : ℝ) + 3 < (X₀ : ℝ) - 2 * j) :
    survProd X₀ 1 j ^ k * (1 - (k : ℝ) ^ 2 / (2 * ((X₀ : ℝ) - 2 * j - 1))) ≤
      survProd X₀ k j := by
  refine le_trans ?_ (survProd_ge_aux hj)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hπ1 : 0 < survProd X₀ 1 j := survProd_pos (by push_cast; linarith)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hπ1.le k)
  have h := sum_inv_sq_le (X₀ := X₀) (j := j) (by linarith)
  have : (k : ℝ) ^ 2 * ∑ i ∈ range j, 1 / ((X₀ : ℝ) - 2 * i - 1) ^ 2 ≤
      (k : ℝ) ^ 2 / (2 * ((X₀ : ℝ) - 2 * j - 1)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  linarith

-- **Lower bound on `∑ 1 / π₁`.** `∑_{i < J} 1 / π₁(i) ≥ X₀ (1 - 1 / (a_J - 1)) (1 - π₁(J))`,
-- from the exact identity `1 / π₁(i) = a_{i+1} (1 / π₁(i+1) - 1 / π₁(i))` and
-- `a_{i+1} ≥ X₀ π₁(i+1)²`.
theorem sumInv_ge {X₀ J : ℕ} (hJ : 2 * J + 3 ≤ X₀) :
    (X₀ : ℝ) * (1 - 1 / ((X₀ : ℝ) - 2 * J - 1)) * (1 - survProd X₀ 1 J) ≤ sumInv X₀ J := by
  set c : ℝ := 1 - 1 / ((X₀ : ℝ) - 2 * J - 1)
  have hJr : (2 * J + 3 : ℝ) ≤ X₀ := by exact_mod_cast hJ
  have hX0 : (0 : ℝ) < X₀ := by linarith
  have hc0 : 0 ≤ c := by
    simp only [c]
    have : 1 / ((X₀ : ℝ) - 2 * J - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hterm : ∀ i ∈ range J, (X₀ : ℝ) * c * (survProd X₀ 1 i - survProd X₀ 1 (i + 1)) ≤
      1 / survProd X₀ 1 i := by
    intro i hi
    have hiJ : i + 1 ≤ J := mem_range.mp hi
    have hir : (i : ℝ) + 1 ≤ J := by exact_mod_cast hiJ
    set a : ℝ := (X₀ : ℝ) - 2 * i
    have ha5 : 5 ≤ a := by simp only [a]; linarith
    set p := survProd X₀ 1 i
    have hp : 0 < p := survProd_pos (by push_cast; linarith)
    have hnext : survProd X₀ 1 (i + 1) = p * ((a - 2) / (a - 1)) := by
      rw [survProd_succ]
      congr 1
      simp only [a]; push_cast
      field_simp [show (X₀ : ℝ) - 2 * i - 1 ≠ 0 by linarith]
      ring
    have hsq := sq_survProd_one_le (X₀ := X₀) (j := i + 1) (by omega) (by omega)
    rw [hnext, show (X₀ : ℝ) - 2 * ((i + 1 : ℕ) : ℝ) = a - 2 by simp only [a]; push_cast; ring]
      at hsq
    rw [hnext]
    have ha1 : 0 < a - 1 := by linarith
    have ha2 : 0 < a - 2 := by linarith
    -- `X₀ p² (a - 2) ≤ (a - 1)²`
    have h1 : (X₀ : ℝ) * p ^ 2 * (a - 2) ≤ (a - 1) ^ 2 := by
      rw [mul_pow, div_pow, le_div_iff₀ hX0] at hsq
      have h' : p ^ 2 * (a - 2) ^ 2 * X₀ ≤ (a - 2) * (a - 1) ^ 2 := by
        have e : p ^ 2 * (a - 2) ^ 2 * X₀ = (p ^ 2 * ((a - 2) ^ 2 / (a - 1) ^ 2) * X₀) *
            (a - 1) ^ 2 := by field_simp
        rw [e]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have h'' : ((X₀ : ℝ) * p ^ 2 * (a - 2)) * (a - 2) ≤ (a - 1) ^ 2 * (a - 2) := by
        nlinarith
      exact le_of_mul_le_mul_right h'' ha2
    have hcle : c ≤ (a - 2) / (a - 1) := by
      simp only [c]
      rw [show (a - 2) / (a - 1) = 1 - 1 / (a - 1) by field_simp; ring]
      have : 1 / (a - 1) ≤ 1 / ((X₀ : ℝ) - 2 * J - 1) :=
        one_div_le_one_div_of_le (by linarith) (by simp only [a]; linarith)
      linarith
    have hdiff : p - p * ((a - 2) / (a - 1)) = p / (a - 1) := by field_simp; ring
    rw [hdiff]
    calc (X₀ : ℝ) * c * (p / (a - 1)) ≤ X₀ * ((a - 2) / (a - 1)) * (p / (a - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hp.le ha1.le)
          exact mul_le_mul_of_nonneg_left hcle hX0.le
      _ = (X₀ * p ^ 2 * (a - 2)) / ((a - 1) ^ 2 * p) := by field_simp
      _ ≤ (a - 1) ^ 2 / ((a - 1) ^ 2 * p) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / p := by field_simp
  calc (X₀ : ℝ) * c * (1 - survProd X₀ 1 J)
      = ∑ i ∈ range J, (X₀ : ℝ) * c * (survProd X₀ 1 i - survProd X₀ 1 (i + 1)) := by
        rw [← mul_sum, sum_range_sub', survProd_zero]
    _ ≤ ∑ i ∈ range J, 1 / survProd X₀ 1 i := sum_le_sum hterm
    _ = sumInv X₀ J := rfl

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
