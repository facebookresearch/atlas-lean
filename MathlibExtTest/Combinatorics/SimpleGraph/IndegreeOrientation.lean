/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.IndegreeOrientation

/-! A single edge can be oriented away from either root; edge counting alone does not fix a root. -/

open SimpleGraph Finset

private def forward (a b : Bool) : Prop := a = false ∧ b = true

example : (⊤ : SimpleGraph Bool).IsIndegreeOrientation (fun v => if v then 1 else 0) forward := by
  refine ⟨?_, Subrelation.wf (fun {a b} h => ?_) (measure Bool.toNat).wf, ?_⟩
  · unfold IsOrientation forward
    constructor <;> decide
  · obtain ⟨rfl, rfl⟩ := h
    decide
  · intro v
    have he : arcPredecessors forward v = univ.filter (fun a : Bool => a = false ∧ v = true) := by
      ext a
      simp [arcPredecessors, forward]
    rw [he]
    cases v <;> decide

example : ¬∃ M C, (⊤ : SimpleGraph Bool).IsDegreeCut false (fun _ => 1) M C := by
  rintro ⟨M, C, hM, h⟩
  obtain ⟨v, hv⟩ := hM.1
  have := h v hv
  omega
