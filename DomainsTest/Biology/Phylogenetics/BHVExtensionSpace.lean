/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.BHVExtensionSpace

/-! # Pruning a quartet to a three-leaf tree -/

open Phylogenetics.BHV

private def keepThree : Fin 3 ↪ Fin 4 :=
  ⟨Fin.castSucc, fun _ _ h => Fin.ext (congrArg (fun i : Fin 4 => i.val) h)⟩

private def newLeaf : EdgeSplit 3 := ⟨{3}, by decide⟩
private def oldLeaf : EdgeSplit 3 := ⟨{1}, by decide⟩
private def cherry : EdgeSplit 3 := ⟨{1, 3}, by decide⟩
private def keptLeaf : EdgeSplit 2 := ⟨{1}, by decide⟩

-- The discarded pendant split has an all-zero column, not a column with one nonzero entry.
example : splitProjection keepThree newLeaf = none := by decide

example (p : EdgeSplit 2) : Matrix.partialIncidence (splitProjection keepThree) ℕ p newLeaf = 0 := by
  have h : splitProjection keepThree newLeaf = none := by decide
  simp [Matrix.partialIncidence, h]

-- The two edges on either side of the point of grafting project to the same retained edge.
example : splitProjection keepThree oldLeaf = some keptLeaf ∧
    splitProjection keepThree cherry = some keptLeaf := by decide

-- A different choice of distinguished retained leaf must reorient the surviving partition.
private def skipZero : Fin 3 ↪ Fin 4 :=
  ⟨Fin.succ, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

example : splitProjection skipZero oldLeaf = some (⟨{1, 2}, by decide⟩ : EdgeSplit 2) := by decide
