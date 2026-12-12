/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SEIPAHRFSuperSpreaders
import Mathlib.Tactic

/-!
# Tests for the SEIPAHRF super-spreader model

A concrete admissible parameter set `P` with integer-order dynamics (`αS = ... = αF = 1`), used to
pin `Params.ϖi`, `Params.ϖp`, `Params.ϖh`, `Params.R₀`, `Params.IsEquilibrium` and
`Params.InFeasibleRegion` against hand-computed values.
-/

@[expose] public section

open Domains.Biology.Epidemiology.SEIPAHRFSuperSpreaders

namespace DomainsTest.Biology.Epidemiology.SEIPAHRFSuperSpreaders

/-- **Test parameters.** `N = 100`, `β = 1`, `β' = 2`, `β'' = 3`, `l = 1`, `κ = 1`, `ρ₁ = 3/10`,
`ρ₂ = 1/5`, `γₐ = γᵢ = γᵣ = δᵢ = δₚ = δₕ = δₐ = 1`, and every fractional order `1`. -/
noncomputable def P : Params :=
  ⟨100, 1, 2, 3, 1, 1, 3 / 10, 1 / 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

theorem admissible_P : P.Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> norm_num [P, Set.mem_Ioc]

example : P.ϖi = 3 := by norm_num [Params.ϖi, P]

example : P.ϖp = 3 := by norm_num [Params.ϖp, P]

example : P.ϖh = 2 := by norm_num [Params.ϖh, P]

/-- `R₀ = 1 · (3/10) · (1 · 1 + 2) / (2 · 3) + (1/5) · (1 · 1 · 1 + 2 · 2) / (2 · 3)
+ 3 · (1 - 3/10 - 1/5) / 1 = 9/60 + 10/60 + 90/60 = 109/60`. -/
example : P.R₀ = 109 / 60 := by norm_num [Params.R₀, Params.ϖi, Params.ϖp, Params.ϖh, P]

-- A negative population, or a zero rate, is not admissible.
example : ¬ ({ P with N := -1 } : Params).Admissible := fun h => by
  have := h.N_pos; norm_num at this
example : ¬ ({ P with κ := 0 } : Params).Admissible := fun h => by
  have := h.κ_pos; norm_num at this
example : ¬ ({ P with δa := 0 } : Params).Admissible := fun h => by
  have := h.δa_pos; norm_num at this

-- The probabilities `ρ₁, ρ₂` must sum to at most `1`.
example : ¬ (⟨100, 1, 2, 3, 1, 1, 1, 1 / 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩ :
    Params).Admissible := fun h => by
  have := h.ρ_sum_le_one; norm_num at this

-- Each fractional order must lie in `(0, 1]`.
example : ¬ ({ P with αI := 0 } : Params).Admissible := fun h => by
  have := h.αI_mem; simp only [Set.mem_Ioc] at this; norm_num at this
example : ¬ ({ P with αH := 3 / 2 } : Params).Admissible := fun h => by
  have := h.αH_mem; simp only [Set.mem_Ioc] at this; norm_num at this

-- Every disease-free state `(s, 0, 0, 0, 0, 0, r, f)` is an equilibrium.
example {s r f : ℝ} : P.IsEquilibrium s 0 0 0 0 0 r f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

-- A state with a positive exposed class is not an equilibrium.
example {s r f : ℝ} : ¬ P.IsEquilibrium s 1 0 0 0 0 r f := fun h => by
  have := h.2.1; simp only [P] at this; norm_num at this

-- A nonnegative state whose total is at most `N` lies in the feasible region.
example : P.InFeasibleRegion 50 10 5 5 5 5 10 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [P]

-- A state with a negative coordinate, or whose total exceeds `N`, is not in the feasible region.
example : ¬ P.InFeasibleRegion (-1) 0 0 0 0 0 0 0 := fun h => by
  simp only [Params.InFeasibleRegion] at h; norm_num at h
example : ¬ P.InFeasibleRegion 60 10 10 10 10 10 10 10 := fun h => by
  simp only [Params.InFeasibleRegion, P] at h; norm_num at h

example : P.V 1 1 1 1 1 = P.b₀ + P.b₁ + P.b₂ + P.b₃ + P.b₄ := by
  simp [Params.V]

end DomainsTest.Biology.Epidemiology.SEIPAHRFSuperSpreaders
