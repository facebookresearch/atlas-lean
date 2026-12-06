/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ModifiedCenteredLogRatio
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the modified centered log-ratio transform

The sample `x₀ = (0, 1, 4)`, whose non-zero entries have the geometric mean `2`, its counts
`(0, 3, 12)`, the data-driven shift on the data set of the one sample `x₀`, and two examples
showing that `c > 0` and the nonnegativity of the samples are needed.
-/

open Finset MathlibExt.Biology.Omics.Normalization
open Domains.Biology.Omics.ModifiedCenteredLogRatio

/-- The sample `(0, 1, 4)`. -/
private abbrev x₀ : Fin 3 → ℝ := ![0, 1, 4]

private theorem hx₀ : ∀ k, 0 ≤ x₀ k := by
  intro k
  fin_cases k <;> norm_num [x₀]

/-- The geometric mean of the non-zero entries `1` and `4` of `x₀` is `2`. -/
private theorem gm₀ :
    (∏ k ∈ ({k | x₀ k ≠ 0} : Finset (Fin 3)), x₀ k) ^ (1 / (#{k | x₀ k ≠ 0} : ℝ)) = 2 := by
  have hN : ({k | x₀ k ≠ 0} : Finset (Fin 3)) = {1, 2} := by
    ext k
    fin_cases k <;> simp [x₀]
  rw [hN, prod_pair (by decide), card_pair (by decide)]
  norm_num [x₀]

/-- The transform of `x₀` with shift `ε`, from the definition: `(0, log (1 / 2) + ε,
log (4 / 2) + ε) = (0, -log 2 + ε, log 2 + ε)`. -/
private theorem mclr_x₀ (ε : ℝ) :
    mclr ε x₀ 0 = 0 ∧ mclr ε x₀ 1 = -Real.log 2 + ε ∧ mclr ε x₀ 2 = Real.log 2 + ε := by
  refine ⟨by simp [mclr, x₀], ?_, ?_⟩
  · simp only [mclr, gm₀]
    norm_num [x₀]
    rw [← Real.log_inv, inv_eq_one_div]
  · simp only [mclr, gm₀]
    norm_num [x₀]

/-- The least value of `mclr 0 x₀ j` over the non-zero entries of `x₀` is `-log 2`. -/
private theorem isLeast₀ :
    IsLeast {z | ∃ (i : Fin 1) (j : Fin 3), (fun _ => x₀) i j ≠ 0 ∧ mclr 0 ((fun _ => x₀) i) j = z}
      (-Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⟨0, 1, by simp [x₀], by simp [(mclr_x₀ 0).2.1]⟩, ?_⟩
  rintro z ⟨i, j, hj, rfl⟩
  fin_cases j
  · simp [x₀] at hj
  · exact ((mclr_x₀ 0).2.1).symm.le.trans' (by simp)
  · exact ((mclr_x₀ 0).2.2).symm.le.trans' (by linarith)

private theorem hx₀₂ : x₀ 2 ≠ 0 := by norm_num [x₀]

/-- Item 1 of `mclr_spec` on `x₀`: the coordinate of `clr`, at the entry `4`, of the positive
composition `(1, 4)` of the non-zero entries of `x₀` is `mclr 0 x₀ 2 = log 2`. -/
example : clr ⟨fun k : {k // x₀ k ≠ 0} => x₀ k, fun k => (hx₀ k).lt_of_ne' k.2⟩ ⟨2, hx₀₂⟩ =
    Real.log 2 := by
  rw [← mclr_spec.1 x₀ hx₀ 2 hx₀₂, (mclr_x₀ 0).2.2, add_zero]

/-- Scale invariance: the counts `(0, 3, 12) = 3 • x₀` have the same transform as `x₀`, for every
shift `ε`. -/
example (ε : ℝ) : mclr ε ![0, 3, 12] = mclr ε x₀ := by
  rw [show (![0, 3, 12] : Fin 3 → ℝ) = (3 : ℝ) • x₀ by
    ext i
    fin_cases i <;> norm_num [x₀]]
  exact mclr_spec.2.1 ε 3 x₀ hx₀ (by norm_num)

/-- Non-vacuity of the data-driven shift: for the data set of the one sample `x₀`, with `c = 1`
and `z_min = -log 2`, the shift `ε = |z_min| + c` maps `x₀` to `(0, 1, 2 log 2 + 1)`, the smallest
non-zero entry going to `c = 1` exactly, and the spec gives that the zero entry stays strictly
below the entry `1` and that the order `x₀ 1 ≤ x₀ 2` is kept. -/
example :
    (mclr (|-Real.log 2| + 1) x₀ 0 = 0 ∧ mclr (|-Real.log 2| + 1) x₀ 1 = 1 ∧
      mclr (|-Real.log 2| + 1) x₀ 2 = 2 * Real.log 2 + 1) ∧
      mclr (|-Real.log 2| + 1) x₀ 0 < mclr (|-Real.log 2| + 1) x₀ 1 ∧
      mclr (|-Real.log 2| + 1) x₀ 1 ≤ mclr (|-Real.log 2| + 1) x₀ 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := mclr_spec.2.2 1 (fun _ => x₀) 1 (-Real.log 2) (fun _ => hx₀) one_pos isLeast₀
  refine ⟨?_, h.2.1 0 0 0 1 (by simp [x₀]) (by simp [x₀]), (h.2.2 0 1 2).1 (by norm_num [x₀])⟩
  rw [(mclr_x₀ _).1, (mclr_x₀ _).2.1, (mclr_x₀ _).2.2, abs_neg, abs_of_pos hlog]
  refine ⟨rfl, ?_, ?_⟩ <;> ring

/-- The constant `c` must be positive: with `c = 0`, that is `ε = |z_min| = log 2`, the zero entry
and the entry `1` of `x₀` are both mapped to `0`, and the order of the entries of `x₀` is not
kept: `x₀ 1 ≤ x₀ 0` fails while `mclr ε x₀ 1 ≤ mclr ε x₀ 0` holds. -/
example :
    mclr (|-Real.log 2| + 0) x₀ 0 = 0 ∧ mclr (|-Real.log 2| + 0) x₀ 1 = 0 ∧
      ¬ (x₀ 1 ≤ x₀ 0 ↔ mclr (|-Real.log 2| + 0) x₀ 1 ≤ mclr (|-Real.log 2| + 0) x₀ 0) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [(mclr_x₀ _).1, (mclr_x₀ _).2.1, abs_neg, abs_of_pos hlog]
  norm_num [x₀]

/-- The samples must be nonnegative: for `y = (-1, 0)`, the least value of `mclr 0 y j` over the
non-zero entries is `0`, so the shift with `c = 1` is `ε = 1`, which maps `y` to `(1, 0)` and
reverses the order of its entries: `y 0 < y 1` but `mclr ε y 1 < mclr ε y 0`. -/
example :
    IsLeast {z | ∃ (i : Fin 1) (j : Fin 2), (fun _ => (![-1, 0] : Fin 2 → ℝ)) i j ≠ 0 ∧
        mclr 0 ((fun _ => (![-1, 0] : Fin 2 → ℝ)) i) j = z} 0 ∧
      mclr (|0| + 1) ![-1, 0] 0 = 1 ∧ mclr (|0| + 1) ![-1, 0] 1 = 0 ∧
      (![-1, 0] : Fin 2 → ℝ) 0 < ![-1, 0] 1 ∧
      mclr (|0| + 1) ![-1, 0] 1 < mclr (|0| + 1) ![-1, 0] 0 := by
  have hN : ({k | (![-1, 0] : Fin 2 → ℝ) k ≠ 0} : Finset (Fin 2)) = {0} := by
    ext k
    fin_cases k <;> simp
  have h0 : ∀ ε, mclr ε ![-1, 0] 0 = ε := fun ε => by
    simp only [mclr, hN, prod_singleton, card_singleton]
    norm_num
  have h1 : ∀ ε, mclr ε ![-1, 0] 1 = 0 := fun ε => by simp [mclr]
  refine ⟨⟨⟨0, 0, by simp, h0 0⟩, ?_⟩, by rw [h0]; norm_num, h1 _, by norm_num,
    by rw [h0, h1]; norm_num⟩
  rintro z ⟨i, j, hj, rfl⟩
  fin_cases j
  · exact (h0 0).symm.le
  · simp at hj
