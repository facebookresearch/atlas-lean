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

open AsynchronousBooleanNetwork Digraph.SecondNeighborhood Function Relation MeasureTheory
open WantedExt.Biology.AttractorsReachabilityWanted (IsAttractor)

example (F : (Fin 0 → Bool) → (Fin 0 → Bool)) (x : Fin 0 → Bool) :
    IsAttractor (transitionGraph F).Adj {x} ∧ outDegree (transitionGraph F) x = 0 := by
  have h : IsFixedPt F x := funext fun i => i.elim0
  exact ⟨(singleton_isAttractor_iff F x).2 h, (outDegree_eq_zero_iff F x).2 h⟩

private def bits (a b : Bool) (i : Fin 2) : Bool := if i = 0 then a else b

-- The synchronous rule 00 ↦ 01, 01 ↦ 10, 10 ↦ 11, 11 ↦ 11.
private def rule (x : Fin 2 → Bool) := bits (x 0 || x 1) (x 0 || !x 1)

-- Both asynchronous choices at 01 are enabled, but its synchronous successor 10 is not one.
example : (transitionGraph rule).Adj (bits false true) (bits false false) ∧
    (transitionGraph rule).Adj (bits false true) (bits true true) ∧
    ¬ (transitionGraph rule).Adj (bits false true) (bits true false) := by
  refine ⟨⟨1, by decide, ?_⟩, ⟨0, by decide, ?_⟩, ?_⟩
  · funext i; fin_cases i <;> decide
  · funext i; fin_cases i <;> decide
  · rintro ⟨i, -, h⟩
    fin_cases i
    · exact Bool.noConfusion (congrFun h 1)
    · exact Bool.noConfusion (congrFun h 0)

-- For the very network that admits a forever-avoiding path, almost every path from that
-- same initial state nevertheless hits an attractor. Neither assertion implies the other.
example : ∃ F : (Fin 2 → Bool) → (Fin 2 → Bool), ∃ p : ℕ → (Fin 2 → Bool),
    (∀ t, (transitionGraph F).Adj (p t) (p (t + 1))) ∧
    (∀ t, ¬ ∃ A, IsAttractor (transitionGraph F).Adj A ∧ p t ∈ A) ∧
    ∀ᵐ ω ∂uniformWalkLaw F (p 0), ∃ k, ∃ A, IsAttractor (transitionGraph F).Adj A ∧ ω k ∈ A := by
  obtain ⟨F, p, steps, avoids⟩ := exists_trajectory_avoiding_attractors
  exact ⟨F, p, steps, avoids, ae_enters_attractor F (p 0)⟩

end AsynchronousBooleanNetworkTest
