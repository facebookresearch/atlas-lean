/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryWeightCoverValuation
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (A : Finset (Finset I)) (k : ℕ)
    (minimum : ∀ B ∈ A.powerset.erase ∅, k ≤ B.card-1 + (Fintype.card I-(B.biUnion id).card))
    (unique : ((A.powerset.erase ∅).filter
      (fun B => B.card-1 + (Fintype.card I-(B.biUnion id).card)=k)).card=1) :
    ¬ 2^(k+1) ∣ ((univ : Finset (Finset I)).filter (fun x => Odd (A.filter (· ⊆ x)).card)).card := by
  intro d
  have e := ((binary_weight_cover_valuation A k minimum).2.mp d)
  rw [unique] at e; exact (by decide : ¬ Even 1) e
