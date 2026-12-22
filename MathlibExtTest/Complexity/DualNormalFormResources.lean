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

-- The empty family on zero bits: true as a CNF and false as a DNF, related by the first conjunct.
example (x : BoolCube 0) :
    let D : List (List (Fin 0 × Bool)) := []
    (∀ t∈D,∃ l∈t,x l.1=l.2) ∧ ¬(∃ t∈D,∀ l∈t,x l.1=l.2) ∧
      ((∃ t∈D,∀ l∈t,x l.1=l.2) ↔ ¬(∀ t∈D,∃ l∈t,(fun i => !(x i)) l.1=l.2)) := by
  intro D
  refine ⟨by simp [D],by simp [D],?_⟩
  exact Iff.of_eq (congrFun ((dual_normal_form_resources 0 (fun _ => True)).1 D).1 x)

-- One empty clause, even at width zero: false as a CNF and true as a DNF.
example (x : BoolCube 0) :
    let D : List (List (Fin 0 × Bool)) := [[]]
    ¬(∀ t∈D,∃ l∈t,x l.1=l.2) ∧ (∃ t∈D,∀ l∈t,x l.1=l.2) ∧ (∀ t∈D,t.length≤0) ∧
      ((∃ t∈D,∀ l∈t,x l.1=l.2) ↔ ¬(∀ t∈D,∃ l∈t,(fun i => !(x i)) l.1=l.2)) := by
  intro D
  refine ⟨by simp [D],by simp [D],by simp [D],?_⟩
  exact Iff.of_eq (congrFun ((dual_normal_form_resources 0 (fun _ => True)).1 D).1 x)
