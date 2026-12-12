/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.PowerLawMutationLogScale

/-!
# Tests for the power-law mutation model

One trait with a self-loop in the graph, `b = 2`, `d = 1`, `c = 1` and the mutation law `δ`:

* the model satisfies the conditions of `Model`;
* the graph distance from the trait to itself is `0`, and the initial exponent of the set
  `{trait}` is `1`;
* `n = 1` is a nonnegative equilibrium of the Lotka–Volterra system of `{trait}` with the
  invasion fitness `0` of the resident, and the point `1` is a fixed point of its field.
-/

open Set
open Domains.Biology.PopulationGenetics.PowerLawMutationLogScale

namespace DomainsTest.Biology.PopulationGenetics.PowerLawMutationLogScale

/-- The model with one trait and a self-loop. -/
noncomputable def model : Model Unit where
  E _ _ := True
  b _ := 2
  d _ := 1
  c _ _ := 1
  m _ _ := 1
  b_nonneg _ := by norm_num
  d_nonneg _ := by norm_num
  c_nonneg _ _ := by norm_num
  c_diag_pos _ := by norm_num
  m_nonneg _ _ := by norm_num
  m_sum _ := by simp
  m_pos_iff _ _ := by simp

/-- The distance from the trait to itself is `0`. -/
theorem graphDist_self : graphDist model () () = 0 := by
  have h : Reach model 0 () () := rfl
  unfold graphDist
  exact le_zero_iff.1 (iInf_le_of_le 0 (iInf_le_of_le h (by simp)))

/-- The initial exponent of the set `{trait}` is `1`. -/
example (α : ℝ) : initialExponent model α {()} () = 1 := by
  have h : graphDistSet model {()} () = 0 := by
    simp [graphDistSet, graphDist_self]
  simp [initialExponent, h]

/-- `n = 1` is a nonnegative equilibrium of the Lotka–Volterra system of `{trait}`. -/
example : IsLVEquilibrium model {()} (fun _ => 1) := by
  refine ⟨?_, fun w hw => absurd (by simp) hw, fun _ => zero_le_one⟩
  funext w
  simp [lvField, model]
  norm_num

/-- The resident has the invasion fitness `0` at the equilibrium. -/
example : invasionFitness model (fun _ => 1) () = 0 := by
  simp [invasionFitness, model]
  norm_num

end DomainsTest.Biology.PopulationGenetics.PowerLawMutationLogScale
