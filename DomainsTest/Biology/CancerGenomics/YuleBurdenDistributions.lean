/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.YuleBurdenDistributions

/-!
# Tests for the division and mutational burden distributions of the discrete Yule process

Specializations of `division_and_burden_distributions` after one and two steps, under any
`IsYuleModel`.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.YuleBurdenDistributions

open Domains.Biology.CancerGenomics.YuleMutationalBurden
open MeasureTheory Finset
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℝ≥0}
  {C : (j : ℕ) → Ω → Fin (j + 1)} {U : ℕ × Fin 2 → Ω → ℕ}

/-- After one step both cells have one division. -/
example (h : IsYuleModel P μ C U) :
    ∫ ω, (divisionCount (lineage 1 fun j => C j ω) 1 : ℝ) ∂P = 2 := by
  rw [(division_and_burden_distributions h 1).1 1]
  norm_num [show Nat.stirlingFirst 1 1 = 1 by decide]

/-- After one step no cell has zero divisions. -/
example (h : IsYuleModel P μ C U) :
    ∫ ω, (divisionCount (lineage 1 fun j => C j ω) 0 : ℝ) ∂P ≠ 1 := by
  rw [(division_and_burden_distributions h 1).1 0]
  norm_num [show Nat.stirlingFirst 1 0 = 0 by decide]

/-- After two steps, on average two of the three cells have two divisions. -/
example (h : IsYuleModel P μ C U) :
    ∫ ω, (divisionCount (lineage 2 fun j => C j ω) 2 : ℝ) ∂P = 2 := by
  rw [(division_and_burden_distributions h 2).1 2]
  norm_num [show Nat.stirlingFirst 2 2 = 1 by decide, Nat.factorial]

/-- After one step the expected number of mutation-free cells is `2 e^{-μ}`. -/
example (h : IsYuleModel P μ C U) :
    ∫ ω, (burdenCount (fun s => U s ω) (lineage 1 fun j => C j ω) 0 : ℝ) ∂P =
      2 * Real.exp (-μ) := by
  rw [(division_and_burden_distributions h 1).2 0]
  norm_num [Finset.sum_range_succ, show Nat.stirlingFirst 1 1 = 1 by decide,
    show Nat.stirlingFirst 1 0 = 0 by decide]

/-- After one step, with no mutations (`μ = 0`), both cells are mutation-free. -/
example {U : ℕ × Fin 2 → Ω → ℕ} (h : IsYuleModel P 0 C U) :
    ∫ ω, (burdenCount (fun s => U s ω) (lineage 1 fun j => C j ω) 0 : ℝ) ∂P = 2 := by
  rw [(division_and_burden_distributions h 1).2 0]
  norm_num [Finset.sum_range_succ, show Nat.stirlingFirst 1 1 = 1 by decide,
    show Nat.stirlingFirst 1 0 = 0 by decide]

/-- After one step, with no mutations, no cell carries one mutation. -/
example {U : ℕ × Fin 2 → Ω → ℕ} (h : IsYuleModel P 0 C U) :
    ∫ ω, (burdenCount (fun s => U s ω) (lineage 1 fun j => C j ω) 1 : ℝ) ∂P ≠ 1 := by
  rw [(division_and_burden_distributions h 1).2 1]
  norm_num [Finset.sum_range_succ, show Nat.stirlingFirst 1 1 = 1 by decide,
    show Nat.stirlingFirst 1 0 = 0 by decide]

end DomainsTest.Biology.CancerGenomics.YuleBurdenDistributions
