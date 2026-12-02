/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AllelicFoldChange
import Mathlib.Tactic.NormNum

/-! Tests for the allelic fold change: its values at concrete haplotype contributions, the additive
model with `c = 3` and `k = 4` (expected expressions `6`, `15` and `24`, allelic fold change `2`),
the change of sign when the alleles are exchanged, the affine dependence of log₂ expression on the
genotype for `k = 1` and its failure for `k = 4`, and the values of `Real.logb` it takes outside
the model. -/

namespace DomainsTest.Biology.StatisticalGenetics.AllelicFoldChange

open Domains.Biology.StatisticalGenetics.AllelicFoldChange

/-! ### Concrete haplotype contributions -/

/-- An alternative haplotype expressing twice as much as the reference one gives `aFC = 1`. -/
example : allelicFoldChange 3 6 = 1 := by
  rw [allelicFoldChange, show (6 : ℝ) / 3 = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]

/-- Allele-specific read counts `10` (reference) and `40` (alternative) give `aFC = 2`. -/
example : allelicFoldChange 10 40 = 2 := by
  rw [allelicFoldChange, show (40 : ℝ) / 10 = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Exchanging the alleles of the first example gives `aFC = -1`. -/
example : allelicFoldChange 6 3 = -1 := by
  rw [allelicFoldChange_swap, allelicFoldChange, show (6 : ℝ) / 3 = 2 by norm_num,
    Real.logb_self_eq_one (by norm_num)]

/-- Equal contributions give `aFC = 0`. -/
example : allelicFoldChange 5 5 = 0 := by
  rw [allelicFoldChange, div_self (by norm_num), Real.logb_one]

/-! ### The additive model with `c = 3` and `k = 4` -/

/-- The three genotypes have expected expression `6`, `15` and `24`. -/
example : (fun g : ℕ => (2 - (g : ℝ)) * 3 + g * 4 * 3) 0 = 6 ∧
    (fun g : ℕ => (2 - (g : ℝ)) * 3 + g * 4 * 3) 1 = 15 ∧
    (fun g : ℕ => (2 - (g : ℝ)) * 3 + g * 4 * 3) 2 = 24 := by
  obtain ⟨h0, h1, h2, -⟩ := allelicFoldChange_spec (c := 3) (k := 4) (by norm_num) (by norm_num)
    (e := fun g : ℕ => (2 - (g : ℝ)) * 3 + g * 4 * 3) (fun _ _ => rfl)
  beta_reduce
  rw [h0, h1, h2]
  norm_num

/-- The allelic fold change is `log₂ 4 = 2`, which is also `log₂ (24 / 6)`. -/
example : allelicFoldChange 3 (4 * 3) = 2 ∧ allelicFoldChange 3 (4 * 3) = Real.logb 2 (24 / 6) := by
  obtain ⟨-, -, -, hk, he, -⟩ := allelicFoldChange_spec (c := 3) (k := 4) (by norm_num)
    (by norm_num) (e := fun g : ℕ => (2 - (g : ℝ)) * 3 + g * 4 * 3) (fun _ _ => rfl)
  refine ⟨?_, ?_⟩
  · rw [hk, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  · rw [he]
    norm_num

/-- The expected expression is `6 + 9 * g`: intercept `2 * c = 6`, slope `(k - 1) * c = 9`. -/
example (g : ℕ) (hg : g ≤ 2) : (2 - (g : ℝ)) * 3 + g * 4 * 3 = 6 + 9 * g := by
  rw [(affine_and_logb_affine_iff (c := 3) (k := 4) (by norm_num) (by norm_num)
    (e := fun g : ℕ => (2 - (g : ℝ)) * 3 + g * 4 * 3) (fun _ _ => rfl)).1 g hg]
  norm_num

/-- With `k = 4`, log₂ expression is not an affine function of the genotype. -/
example : ¬ ∃ α β : ℝ, ∀ g : ℕ, g ≤ 2 →
    Real.logb 2 ((2 - (g : ℝ)) * 3 + g * 4 * 3) = α + β * g := fun h => by
  have h4 := (affine_and_logb_affine_iff (c := 3) (k := 4) (by norm_num) (by norm_num)
    (e := fun g : ℕ => (2 - (g : ℝ)) * 3 + g * 4 * 3) (fun _ _ => rfl)).2.1 h
  norm_num at h4

/-- With `k = 1`, every genotype has expected expression `6` and log₂ expression is affine. -/
example : ∃ α β : ℝ, ∀ g : ℕ, g ≤ 2 →
    Real.logb 2 ((2 - (g : ℝ)) * 3 + g * 1 * 3) = α + β * g :=
  (affine_and_logb_affine_iff (c := 3) (k := 1) (by norm_num) (by norm_num)
    (e := fun g : ℕ => (2 - (g : ℝ)) * 3 + g * 1 * 3) (fun _ _ => rfl)).2.2 rfl

/-! ### Values outside the model -/

/-- With no reference expression, `eAlt / 0 = 0` and the value is `Real.logb 2 0 = 0`. -/
example : allelicFoldChange 0 5 = 0 := by
  rw [allelicFoldChange, div_zero, Real.logb_zero]

/-- A negative ratio takes the value at its absolute value: `log₂ |-2| = 1`. -/
example : allelicFoldChange (-1) 2 = 1 := by
  rw [allelicFoldChange, show (2 : ℝ) / (-1) = -2 by norm_num, ← Real.logb_abs,
    show |(-2 : ℝ)| = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]

end DomainsTest.Biology.StatisticalGenetics.AllelicFoldChange
