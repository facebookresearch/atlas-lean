/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ShortParityPredictorDNF
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (K : Fin 2 → Finset (Fin n)) (a : Fin 2 → BoolCube n) :
    let f := fun x : BoolCube n => if ∃ j, ∀ i ∈ K j, x i = a j i then (1:ℝ) else -1
    ∃ S : Finset (Fin n), 2^S.card ≤ 8 ∧ 1 ≤ 8 * |boolFourierCoeff n f S| := by
  obtain ⟨S,width,large,_⟩ := short_dnf_parity_predictor (by decide) K a
  exact ⟨S,width,by norm_num at large ⊢; exact large⟩
