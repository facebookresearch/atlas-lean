/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TerminalMidpoints
import Mathlib.Tactic

open Finset Relation MathlibExt.GameTheory.TerminalMidpoints

-- 0 and 3 are terminal; the middle two sites can alternate forever. Their costs are
-- nevertheless determined. A third successor at 1 is its own self-loop.
private def edges : Fin 4 → Finset (Fin 4) := ![∅, {0,1,2}, {1,3}, ∅]
private noncomputable def cost : Fin 4 → ℝ := ![0,1/3,2/3,1]

private theorem good : IsCost edges 0 3 cost := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro v; fin_cases v <;> norm_num [cost,Set.mem_Icc]
  · intro v hb hr; fin_cases v
    · contradiction
    · refine ⟨0,by decide,2,by decide,?_,?_⟩
      · intro w hw; fin_cases w <;> norm_num [edges,cost] at *
      · norm_num [cost]
    · refine ⟨1,by decide,3,by decide,?_,?_⟩
      · intro w hw; fin_cases w <;> norm_num [edges,cost] at *
      · norm_num [cost]
    · contradiction

example (f : Fin 4 → ℝ) (hf : IsCost edges 0 3 f) : f 1 = 1/3 ∧ f 2 = 2/3 := by
  obtain ⟨g,_,uniq⟩ := exists_unique_cost edges 0 3 (by decide) (by
    intro v; fin_cases v
    · exact ⟨0,Or.inl rfl,.refl⟩
    · exact ⟨0,Or.inl rfl,.single (by decide)⟩
    · exact ⟨3,Or.inr rfl,.single (by decide)⟩
    · exact ⟨3,Or.inr rfl,.refl⟩)
  rw [(uniq f hf).trans (uniq cost good).symm]; exact ⟨rfl,rfl⟩
