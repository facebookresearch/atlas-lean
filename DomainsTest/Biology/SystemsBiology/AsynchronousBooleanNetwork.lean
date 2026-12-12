/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.AsynchronousBooleanNetwork
import Mathlib.Tactic.FinCases

/-! # Asynchronous Boolean networks: sinks, branching, and a cycle with an exit -/

namespace AsynchronousBooleanNetworkTest

open AsynchronousBooleanNetwork Digraph.SecondNeighborhood Function Relation
open WantedExt.Biology.AttractorsReachabilityWanted (IsAttractor)

example (F : (Fin 0 → Bool) → (Fin 0 → Bool)) (x : Fin 0 → Bool) :
    IsAttractor (transitionGraph F).Adj {x} ∧ outDegree (transitionGraph F) x = 0 := by
  have h : IsFixedPt F x := funext fun i => i.elim0
  exact ⟨(singleton_isAttractor_iff F x).2 h, (outDegree_eq_zero_iff F x).2 h⟩

private def bits (a b : Bool) (i : Fin 2) : Bool := if i = 0 then a else b

-- The synchronous rule 00 ↦ 01, 01 ↦ 10, 10 ↦ 11, 11 ↦ 11.
private def rule (x : Fin 2 → Bool) := bits (x 0 || x 1) (x 0 || !x 1)

private theorem up : (transitionGraph rule).Adj (bits false false) (bits false true) := by
  refine ⟨1, by decide, ?_⟩
  funext i; fin_cases i <;> decide

private theorem down : (transitionGraph rule).Adj (bits false true) (bits false false) := by
  refine ⟨1, by decide, ?_⟩
  funext i; fin_cases i <;> decide

private theorem exitArc : (transitionGraph rule).Adj (bits false true) (bits true true) := by
  refine ⟨0, by decide, ?_⟩
  funext i; fin_cases i <;> decide

-- Both asynchronous choices at 01 are enabled, but its synchronous successor 10 is not one.
example : (transitionGraph rule).Adj (bits false true) (bits false false) ∧
    (transitionGraph rule).Adj (bits false true) (bits true true) ∧
    ¬ (transitionGraph rule).Adj (bits false true) (bits true false) := by
  refine ⟨down, exitArc, ?_⟩
  rintro ⟨i, -, h⟩
  fin_cases i
  · exact Bool.noConfusion (congrFun h 1)
  · exact Bool.noConfusion (congrFun h 0)

private theorem fixed11 : IsFixedPt rule (bits true true) := by
  funext i; fin_cases i <;> decide

-- The two-cycle has an exit to the fixed point, so neither of its states lies in an attractor.
private theorem outside {x : Fin 2 → Bool} (h : x 0 = false)
    (r : ReflTransGen (transitionGraph rule).Adj x (bits true true)) :
    ¬ ∃ A, IsAttractor (transitionGraph rule).Adj A ∧ x ∈ A := by
  rintro ⟨A, hA, hx⟩
  have h11 : bits true true ∈ A := by rw [← hA.2 x hx]; exact r
  have hback : ReflTransGen (transitionGraph rule).Adj (bits true true) x := by
    change x ∈ WantedExt.Biology.AttractorsReachabilityWanted.forwardReachable _ _
    rwa [hA.2 _ h11]
  rcases hback.cases_head with he | ⟨w, e, -⟩
  · exact Bool.noConfusion ((congrFun he 0).trans h)
  · exact (fixedPoint_iff_sink rule _).1 fixed11 w e

-- A single infinite trajectory can avoid *all* attractors, not merely a chosen fixed point.
example : ∃ p : ℕ → (Fin 2 → Bool),
    (∀ t, (transitionGraph rule).Adj (p t) (p (t + 1))) ∧
    ∀ t, ¬ ∃ A, IsAttractor (transitionGraph rule).Adj A ∧ p t ∈ A := by
  let p (t : ℕ) := if t % 2 = 0 then bits false false else bits false true
  refine ⟨p, fun t => ?_, fun t => ?_⟩
  · by_cases h : t % 2 = 0
    · simpa [p, h, show (t + 1) % 2 ≠ 0 by omega] using up
    · simpa [p, h, show (t + 1) % 2 = 0 by omega] using down
  · by_cases h : t % 2 = 0
    · simpa [p, h] using outside (x := bits false false) rfl ((ReflTransGen.single up).tail exitArc)
    · simpa [p, h] using outside (x := bits false true) rfl (ReflTransGen.single exitArc)

end AsynchronousBooleanNetworkTest
