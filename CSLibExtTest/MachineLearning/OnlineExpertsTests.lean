/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.OnlineExperts
import Mathlib.Tactic.NormNum

/-! # Full-information experts: strict prefixes, ties, and mixed decisions -/

namespace Cslib.MachineLearning.OnlineExperts

open Convexity MathlibExt.GameTheory.Regret

private def bitLoss (b : Bool) : Set.Icc (0 : ℝ) 1 := if b then ⟨1, by constructor <;> norm_num⟩
  else ⟨0, by constructor <;> norm_num⟩

-- At round zero only `false` incurs loss; at the second round the roles reverse.
private def alternating (t : ℕ) (i : Bool) : Set.Icc (0 : ℝ) 1 :=
  bitLoss (if t = 0 then !i else i)

private noncomputable def reacts : Policy Bool := ofDeterministic fun t hist =>
  if h : 0 < t then decide ((hist ⟨0, h⟩ false : ℝ) = 1) else false

example : (decision reacts alternating 0).weights false = 1 := by
  simp [decision, reacts, ofDeterministic, StdSimplex.weights_single]

example : (decision reacts alternating 1).weights true = 1 := by
  simp [decision, reacts, ofDeterministic, alternating, bitLoss, StdSimplex.weights_single]

-- Neither the current nor future losses can change round one's decision.
example (later : ℕ → Bool → Set.Icc (0 : ℝ) 1) (h : later 0 = alternating 0) :
    decision reacts later 1 = decision reacts alternating 1 := by
  apply decision_congr
  intro s hs
  simpa [Nat.lt_one_iff.mp hs] using h

private theorem boolExperts : (Finset.univ : Finset Bool) = {true, false} := by decide

example : true ∈ leaders alternating 1 ∧ false ∉ leaders alternating 1 := by
  norm_num [leaders, bestLoss, cumulativeLoss, alternating, bitLoss, boolExperts,
    Finset.inf'_insert]

example : leaders alternating 0 = Set.univ ∧ leaders alternating 2 = Set.univ := by
  constructor <;> ext i <;> cases i <;>
    norm_num [leaders, bestLoss, cumulativeLoss, alternating, bitLoss, boolExperts,
      Finset.inf'_insert, Fin.sum_univ_two]

private noncomputable def halfMix : Policy Bool := fun _ _ =>
  StdSimplex.ofWeights (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (by norm_num [boolExperts])

-- The fair randomized policy loses half a unit against a best fixed expert of loss zero.
example : externalRegret (fun (s : Fin 1) i => (decision halfMix alternating s.val).weights i)
    (fun s i => (alternating s.val i : ℝ)) = 1 / 2 := by
  rw [externalRegret_decisions]
  norm_num [decision, halfMix, bestLoss, cumulativeLoss, alternating, bitLoss, boolExperts,
    Finset.inf'_insert]

end Cslib.MachineLearning.OnlineExperts
