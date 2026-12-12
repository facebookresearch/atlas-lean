/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CompositeNullLogEvidence
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {I : Type*} [Fintype I] [Nonempty I] (q : I → ℝ) (pq : ∀ i, 0 < q i)
    (unit : (∑ i, q i) = 1) (v : I → ℝ) (pv : ∀ i, 0 < v i) (budget : (∑ i, q i * v i) ≤ 1) :
    (∑ i, q i * log (v i)) = 0 ↔ ∀ i, v i = 1 := by
  obtain ⟨a, ha, _, _, _, _, _, optimal⟩ := composite_null_log_evidence (fun _ : Unit => q) q
    (fun _ => pq) pq (fun _ => unit) unit
  have only : a () = 1 := by simpa using ha.2
  have e := (optimal v ⟨pv, fun _ => budget⟩).2.2
  simpa [only, (pq _).ne', funext_iff] using e
