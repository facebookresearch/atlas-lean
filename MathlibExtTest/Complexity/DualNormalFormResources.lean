/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DualNormalFormResources
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (f : BoolCube n → Prop) (w : ℕ) :
    let lit := fun (x : BoolCube n) (l : Fin n × Bool) => x l.1=l.2
    let C := fun (D : List (List (Fin n × Bool))) x => ∀ t∈D,∃ l∈t,lit x l
    let A := fun (D : List (List (Fin n × Bool))) x => ∃ t∈D,∀ l∈t,lit x l
    let budget := fun E (g : BoolCube n → Prop) => ∃ D : List (List (Fin n × Bool)),
      D.length=2 ∧ (∀ t∈D,t.length≤w) ∧ E D=g
    budget C f ↔ budget A (fun x => ¬ f (fun i => !(x i))) := by
  intro lit C A budget
  exact Set.ext_iff.mp (((dual_normal_form_resources n f).2 w).1) 2
