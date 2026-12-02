/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.WholeGenomeDuplicationRandomLoss

/-!
# Tests for the whole-genome duplication–random loss model

Genes are numbered from `0`; the examples follow M. Bouvel and E. Pergola, Theoretical Computer
Science 411 (2010), 2487–2501, Section 1.
-/

open MetaMathlibExt Domains.Biology.ComputationalBiology.WholeGenomeDuplicationRandomLoss

-- One step from the identity `0 1 2 3` keeping the first copies of `0` and `2`.
example : IsStep [(0 : Fin 4), 1, 2, 3] [0, 2, 1, 3] :=
  ⟨fun x => x = 0 || x = 2, by decide⟩

-- A step that keeps every first copy leaves the genome unchanged.
example (g : List (Fin 4)) : IsStep g g := ⟨fun _ => true, by simp⟩

-- The genome `0 2 1 3` is obtainable in one step, and the identity in none.
example : Obtainable 4 1 [0, 2, 1, 3] :=
  ⟨List.finRange 4, rfl, fun x => x = 0 || x = 2, by decide⟩

example : Obtainable 4 0 (List.finRange 4) := rfl

-- The source's Example 1: `698413725` has the `5` maximal increasing substrings `69`, `8`, `4`,
-- `137` and `25`, and its `4` descents (Example 2) make it obtainable in `3` steps but not in `2`.
local notation "σ₁" => Equiv.ofBijective ![5, 8, 7, 3, 0, 2, 6, 1, 4] (by decide :
  Function.Bijective (![5, 8, 7, 3, 0, 2, 6, 1, 4] : Fin 9 → Fin 9))

example : increasingRuns σ₁ = 5 := by decide +kernel

example : permDescents σ₁ = 4 := by decide +kernel

example : Obtainable 9 3 (List.ofFn σ₁) := (obtainable_iff σ₁).2 (by decide +kernel)

example : ¬ Obtainable 9 2 (List.ofFn σ₁) := fun h =>
  absurd ((obtainable_iff σ₁).1 h) (by decide +kernel)
