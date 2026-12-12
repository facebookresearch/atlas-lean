/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.GraphGrammarOperatorProduct

/-! # Clash, vacancy, and non-clashing regressions for graph-rule products -/

open GraphGrammarOperatorProduct

-- The empty overlap has no injective placement even if the rule asks for no links.
example : ruleMatrix (∅ : Finset (Fin 2)) ∅ = 0 := by decide

-- Double consumption is not detected by checking for double creation alone.
example :
    let L : Finset (Fin 1) := {0}
    let R : Finset (Fin 1) := ∅
    Disjoint R (R \ L) ∧ ruleMatrix L R * ruleMatrix L R ≠ overlapSum L R L R := by decide

-- Insertion followed by deletion acts as the vacancy projector, not the identity.
example :
    let e : Finset (Fin 1 × Fin 1) := {(0, 0)}
    let m := groundedEdgeMatrix e ∅ * groundedEdgeMatrix ∅ e
    m (fun _ => 0) (fun _ => 0) = 1 ∧ m (fun _ => 1) (fun _ => 1) = 0 := by decide

-- With two distinct preserved vertices, reversing one link and inserting a separate loop
-- can fire together. The visible output differs from the input on all three involved slots.
example :
    let a : Finset (Fin 2 × Fin 2) := {(0, 1)}
    let b : Finset (Fin 2 × Fin 2) := {(1, 0)}
    let d : Finset (Fin 2 × Fin 2) := {(1, 1)}
    let s : Fin 2 × Fin 2 → Fin 2 := fun e => if e ∈ a then 1 else 0
    let t : Fin 2 × Fin 2 → Fin 2 := fun e => if e ∈ b ∪ d then 1 else 0
    (groundedEdgeMatrix ∅ d * groundedEdgeMatrix a b) t s = 1 := by
  dsimp only
  rw [groundedEdgeMatrix_mul_apply]
  decide
