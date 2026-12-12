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

open Domains.Biology.Epidemiology.SEIPAHRFSuperSpreaders MetaMathlibExt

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

-- Non-vacuity: every constant disease-free state is a solution, whatever the admissible orders.
theorem isSolution_const (p : Params) (hp : p.Admissible) (s r f : ℝ) :
    p.IsSolution (fun _ => s) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => r) (fun _ => f) where
  continuous_S := continuous_const
  continuous_E := continuous_const
  continuous_I := continuous_const
  continuous_P := continuous_const
  continuous_A := continuous_const
  continuous_H := continuous_const
  continuous_R := continuous_const
  continuous_F := continuous_const
  hasCaputoDerivAt_S t ht := by
    have : HasCaputoDerivAt p.αS (fun _ : ℝ => s) 0 t := by
      refine ⟨ht, ?_⟩
      split_ifs with h1
      · exact hasDerivAt_const t s
      · exact ⟨hp.αS_mem.1, lt_of_le_of_ne hp.αS_mem.2 h1, differentiableOn_const s,
          by simp, by simp⟩
    simpa using this
  hasCaputoDerivAt_E t ht := by
    have : HasCaputoDerivAt p.αE (fun _ : ℝ => (0 : ℝ)) 0 t := by
      refine ⟨ht, ?_⟩
      split_ifs with h1
      · exact hasDerivAt_const t 0
      · exact ⟨hp.αE_mem.1, lt_of_le_of_ne hp.αE_mem.2 h1, differentiableOn_const 0,
          by simp, by simp⟩
    simpa using this
  hasCaputoDerivAt_I t ht := by
    have : HasCaputoDerivAt p.αI (fun _ : ℝ => (0 : ℝ)) 0 t := by
      refine ⟨ht, ?_⟩
      split_ifs with h1
      · exact hasDerivAt_const t 0
      · exact ⟨hp.αI_mem.1, lt_of_le_of_ne hp.αI_mem.2 h1, differentiableOn_const 0,
          by simp, by simp⟩
    simpa using this
  hasCaputoDerivAt_P t ht := by
    have : HasCaputoDerivAt p.αP (fun _ : ℝ => (0 : ℝ)) 0 t := by
      refine ⟨ht, ?_⟩
      split_ifs with h1
      · exact hasDerivAt_const t 0
      · exact ⟨hp.αP_mem.1, lt_of_le_of_ne hp.αP_mem.2 h1, differentiableOn_const 0,
          by simp, by simp⟩
    simpa using this
  hasCaputoDerivAt_A t ht := by
    have : HasCaputoDerivAt p.αA (fun _ : ℝ => (0 : ℝ)) 0 t := by
      refine ⟨ht, ?_⟩
      split_ifs with h1
      · exact hasDerivAt_const t 0
      · exact ⟨hp.αA_mem.1, lt_of_le_of_ne hp.αA_mem.2 h1, differentiableOn_const 0,
          by simp, by simp⟩
    simpa using this
  hasCaputoDerivAt_H t ht := by
    have : HasCaputoDerivAt p.αH (fun _ : ℝ => (0 : ℝ)) 0 t := by
      refine ⟨ht, ?_⟩
      split_ifs with h1
      · exact hasDerivAt_const t 0
      · exact ⟨hp.αH_mem.1, lt_of_le_of_ne hp.αH_mem.2 h1, differentiableOn_const 0,
          by simp, by simp⟩
    simpa using this
  hasCaputoDerivAt_R t ht := by
    have : HasCaputoDerivAt p.αR (fun _ : ℝ => r) 0 t := by
      refine ⟨ht, ?_⟩
      split_ifs with h1
      · exact hasDerivAt_const t r
      · exact ⟨hp.αR_mem.1, lt_of_le_of_ne hp.αR_mem.2 h1, differentiableOn_const r,
          by simp, by simp⟩
    simpa using this
  hasCaputoDerivAt_F t ht := by
    have : HasCaputoDerivAt p.αF (fun _ : ℝ => f) 0 t := by
      refine ⟨ht, ?_⟩
      split_ifs with h1
      · exact hasDerivAt_const t f
      · exact ⟨hp.αF_mem.1, lt_of_le_of_ne hp.αF_mem.2 h1, differentiableOn_const f,
          by simp, by simp⟩
    simpa using this

-- Hence the equilibrium characterization is not vacuous: `(P.N, 0, 0, 0, 0, 0, 0, 0)` is a
-- solution and, by `isEquilibrium_iff_diseaseFree`, also an equilibrium.
example : P.IsEquilibrium P.N 0 0 0 0 0 0 0 :=
  (Params.isEquilibrium_iff_diseaseFree P admissible_P).2 ⟨rfl, rfl, rfl, rfl, rfl⟩

end DomainsTest.Biology.Epidemiology.SEIPAHRFSuperSpreaders
