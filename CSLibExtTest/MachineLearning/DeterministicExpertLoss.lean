/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DeterministicExpertLoss
import Mathlib.Tactic

open Cslib.MachineLearning.OnlineExperts MathlibExt.GameTheory.Regret Finset

-- For seven rounds with three actions, the cyclic schedule incurs regret exactly five on
-- the loss sequence that charges the chosen action alone.
private def seven (t : ℕ) (j : Fin 3) : Set.Icc (0 : ℝ) 1 :=
  if t % 3 = j.val then 1 else 0

example : (∑ t : Fin 7, (seven t ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩ : ℝ)) = 7 ∧
    (∑ t : Fin 7, (seven t 1 : ℝ)) = 2 ∧ (∑ t : Fin 7, (seven t 2 : ℝ)) = 2 := by
  norm_num [Fin.sum_univ_succ, seven]

-- Zero rounds force zero regret, even for the singleton action set.
example (l : ℕ → Fin 1 → Set.Icc (0 : ℝ) 1) :
    externalRegret (fun (t : Fin 0) x =>
      (decision (ofDeterministic (X := Fin 1) (fun _ _ => 0)) l t.val).weights x)
      (fun t x => (l t.val x : ℝ)) ≤ 0 := by
  simpa using cyclic_regret_le l 0
