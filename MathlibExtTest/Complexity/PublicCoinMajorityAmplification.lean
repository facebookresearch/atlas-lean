/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PublicCoinMajorityAmplification
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {X Y R : Type*} [Fintype R] [Nonempty R] (P : PublicCoinProtocol X Y R)
    (f : X → Y → Bool) (h : ∀ x y, (P.errorProb f x y : ℝ) ≤ 1/4) :
    ∃ Q : PublicCoinProtocol X Y (Fin 128 → R), Q.cost ≤ 128*P.cost ∧
      ∀ x y, (Q.errorProb f x y : ℝ) ≤ 1/32 := by
  obtain ⟨Q,size,err⟩ := public_coin_majority_amplification P f (1/4) (by norm_num)
    (fun x y => by norm_num; exact h x y) 128 (by decide)
  refine ⟨Q,size,fun x y => ?_⟩
  have le := (err x y).1.trans (err x y).2
  norm_num at le ⊢; exact le
