/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.LPBridge
import Mathlib.Tactic.NormNum

/-! # Finite synthesis: empty feasible sets and signed charges

The LP and the economic specification agree even when no outcome is allowed. With the
constraint families switched off, a constant subsidy of two is an attainable negative revenue.
-/

open Convexity Finset MathlibExt.GameTheory.MechanismDesign
open FiniteSynthesis FiniteSynthesis.LPBridge

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.LPBridge

private abbrev T (_ : Unit) := Unit
private def flags : FiniteSynthesisLP.Requirements := ⟨false, false, false, false⟩
private noncomputable def model (allowed : Bool) : Model T Unit where
  prior := .single (fun _ => ())
  value _ _ _ := 0
  allowed _ _ := allowed
  benefit _ _ := 0
  chargeWeight _ _ := 1

example : ¬ ∃ x, FiniteSynthesisLP.IsLPFeasible flags (model false).data x := by
  rintro ⟨x, hx⟩
  obtain ⟨f, hf, -, -, -⟩ := exists_rule_of_point (model false) hx
  let r : Reports T := fun _ => ()
  have hzero := hf.1 r () (by simp [model])
  have hone := ((f r).1).weights_apply_eq_one ()
  exact zero_ne_one (hzero.symm.trans hone)

example : ∃ x, FiniteSynthesisLP.IsLPFeasible flags (model true).data x ∧
    dotProduct (FiniteSynthesisLP.objectiveCoeff (model true).data) x = -2 := by
  apply (attainable_iff flags (model true) (-2)).mp
  let f : Rule T Unit := diracRule (fun _ => ()) (fun _ _ => -2)
  refine ⟨f, ?_, ?_⟩
  · simp [Admissible, Respects, model, flags]
  · simp [objective, model, f, diracRule]

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.LPBridge
