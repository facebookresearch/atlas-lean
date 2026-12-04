/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Analysis.Convex.RationalLPCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Resource prices certify optimal welfare

Two workshops buy divisible quantities `s,t ≥ 0` of a production activity. The activities
use a common resource at rates `1,1` and a second resource at rates `2,1`; the supplies
are `4,5`. Their gross values per unit are `3,2`. Running the first activity at `1` and
the second at `3` creates welfare `9`. Unit prices `1,1` cover both marginal values and
exhaust both supplies, so they certify optimality even against arbitrary real allocations.

The example encodes the dual certificate from Boyd and Vandenberghe,
*Convex Optimization* (2004), §§5.2, 5.5.2, with the exact-rational Atlas checker.
-/

@[expose] public section

namespace DomainsTest.Economics.ResourcePriceCertificate

open MathlibExt.Analysis.Convex.RationalLPCertificate
open scoped Matrix

/-- Input requirements per unit of each activity, with resources as rows. -/
def requirements : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 1], ![2, 1]]

/-- Exact-rational acceptance for the proposed quantities `(1,3)` and resource prices `(1,1)`. -/
theorem pricesCertify : checksLPGap 2 2 requirements ![4, 5] ![3, 2] ![1, 3] ![1, 1] 0 := by
  decide +kernel

/-- Dropping the second price fails the dual inequalities; a negative gap budget also fails. -/
theorem rejectedCertificates :
    checksLPGap 2 2 requirements ![4, 5] ![3, 2] ![1, 3] ![1, 0] 0 = false ∧
    checksLPGap 2 2 requirements ![4, 5] ![3, 2] ![1, 3] ![1, 1] (-1) = false := by
  decide +kernel

/-- The rational certificate bounds the welfare of *every real* feasible allocation. -/
theorem welfare_le_nine (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h₁ : s + t ≤ 4)
    (h₂ : 2 * s + t ≤ 5) : 3 * s + 2 * t ≤ 9 := by
  have hopt := (optimal_of_checks_zero 2 2 requirements ![4, 5] ![3, 2] ![1, 3] ![1, 1]
    pricesCertify).2.2.1 (![s, t])
  have hp : ∀ i, 0 ≤ (![s, t] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨hs, ht⟩
  have hf : ∀ j : Fin 2,
      ((requirements.map fun q : ℚ => (q : ℝ)) *ᵥ ![s, t]) j ≤ ((![4, 5] : Fin 2 → ℚ) j : ℝ) := by
    change ∀ j : Fin 2, (∑ i, ((requirements j i : ℚ) : ℝ) * (![s, t] : Fin 2 → ℝ) i) ≤ _
    rw [Fin.forall_fin_two]
    constructor
    · simpa [requirements, Fin.sum_univ_two] using h₁
    · simpa [requirements, Fin.sum_univ_two] using h₂
  have h := hopt hp hf
  norm_num [dotProduct, Fin.sum_univ_two] at h
  exact h

/-- Both resources are exhausted by this allocation, and the welfare bound is attained. -/
theorem optimum_attained : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 4 ∧ 2 * s + t ≤ 5 ∧
    3 * s + 2 * t = 9 := by
  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end DomainsTest.Economics.ResourcePriceCertificate
