/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Complexity.PairedMinCut.EmitWeightedEdge

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open CSLibExt.Complexity.NPComplete.PairedMinCut.EmitWeightedEdge

private def initial (a b w : ℕ) (suffix : List Bool) : ∀ k, List (Γ k)
  | .cnt .ia => cnt EmitSS.U a
  | .cnt .ib => cnt EmitSS.U b
  | .cnt .iw => cnt EmitSS.U w
  | .cnt .tmp => []
  | .code _ => []
  | .bool .out => suffix
  | .bool _ => []

private theorem initial_clean (a b w : ℕ) (suffix : List Bool) : Clean (initial a b w suffix) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro k hk
  cases k <;> simp_all [initial]

-- Arbitrary indices, weight, side and suffix use the public bounded-run API.
example (a b w : ℕ) (t flag : Bool) (suffix : List Bool) :
    ∃ v, RunLe (prog t) (760 * (a + b + w) + 1100)
      ⟨some .cpA, flag, initial a b w suffix⟩
      ⟨some .done, v, update (initial a b w suffix) (.bool .out)
        (delimit (bitEncode (edge a b w t)) ++ suffix)⟩ := by
  exact run t a b w flag (initial a b w suffix) rfl rfl rfl (initial_clean a b w suffix)

-- The zero-counter case still emits a full canonical list frame, not an empty payload.
example : ∃ v, RunLe (prog true) 1100 ⟨some .cpA, false, initial 0 0 0 []⟩
    ⟨some .done, v, update (initial 0 0 0 []) (.bool .out)
      (delimit (bitEncode (edge 0 0 0 true)))⟩ := by
  simpa [initial] using run true 0 0 0 false (initial 0 0 0 []) rfl rfl rfl
    (initial_clean 0 0 0 [])

-- Opposite endpoint sides and a nonempty earlier suffix are both preserved exactly.
example : ∃ v, RunLe (prog false) 8700 ⟨some .cpA, true, initial 2 3 5 [true, false]⟩
    ⟨some .done, v, update (initial 2 3 5 [true, false]) (.bool .out)
      (delimit (bitEncode (edge 2 3 5 false)) ++ [true, false])⟩ := by
  exact run false 2 3 5 true (initial 2 3 5 [true, false]) rfl rfl rfl
    (initial_clean 2 3 5 [true, false])
