/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.OuterLabeledPlanarBlobOrder
import Mathlib.Topology.Homeomorph.Lemmas

open Phylogenetics.BlobFrontier Set
open scoped unitInterval

-- The full square and its four geometric corners realize one order, but not an interlacing.
private theorem corners : HasSquareChart ((0, 0) : I × I) (1, 0) (1, 1) (0, 1) := by
  exact ⟨univ, (Homeomorph.Set.univ _).symm, fun _ ↦ ⟨trivial, trivial, trivial, trivial⟩,
    rfl, rfl, rfl, rfl⟩

example : ¬ HasSquareChart ((0, 0) : I × I) (1, 1) (0, 1) (1, 0) := corners.not_interlaced

-- With just two labels besides the anchor there are no quartet constraints.
example (s : Equiv.Perm (Fin 2)) : s = Equiv.refl _ ∨ s = Fin.revPerm := by
  apply ranks_eq_or_reverse_of_square_charts (X := Unit) () (fun _ ↦ ()) (Equiv.refl _) s
  all_goals
    intro a b c h
    simp only [uIoo_eq_union, mem_union, mem_Ioo] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
