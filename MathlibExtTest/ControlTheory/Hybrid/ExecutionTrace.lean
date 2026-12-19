/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.ExecutionTrace
import Mathlib.Tactic.NormNum

open ControlTheory.Hybrid ControlTheory.Hybrid.ClosedInvariantAutomaton
open scoped NNReal

private abbrev Point := EuclideanSpace ℝ (Fin 1)

private def toggle : ClosedInvariantAutomaton Bool Unit 1 where
  initial := {(false, 0)}
  invariant _ := Set.univ
  flow _ _ := {0}
  source _ := false
  target _ := true
  guard _ := Set.univ
  reset _ _ := {0}

private theorem stayPositive (mode : Bool) {r : ℝ≥0} (hr : 0 < r) :
    toggle.TimeStep r (mode, 0) (mode, 0) :=
  .segment mode r hr (fun _ => 0) continuousOn_const (fun _ _ => trivial)
    (fun t _ => ⟨0, rfl, hasDerivWithinAt_const t _ (0 : Point)⟩)

private theorem trace : toggle.ExecutionTrace [.inl 1, .inr (), .inl 3] (false, 0) (true, 0) :=
  .cons (.time (stayPositive false (by norm_num)))
    (.cons (.jump (.step 0 0 trivial rfl trivial))
      (.cons (.time (stayPositive true (by norm_num))) (.nil _)))

-- The flow steps add to duration four, and the named jump remains in the jump word.
example : traceDuration ([.inl 1, .inr (), .inl 3] : List (ℝ≥0 ⊕ Unit)) = 4 := by
  norm_num [traceDuration]

example : traceJumpEdges ([.inl 1, .inr (), .inl 3] : List (ℝ≥0 ⊕ Unit)) = [()] := rfl

example : toggle.Executes (false, 0) (true, 0) := trace.executes

-- Splitting before the jump retains the exact suffix rather than forgetting the labels.
example : ∃ t, toggle.ExecutionTrace [.inl 1] (false, 0) t ∧
    toggle.ExecutionTrace [.inr (), .inl 3] t (true, 0) :=
  (executionTrace_append_iff [.inl 1] [.inr (), .inl 3] _ _).mp trace
