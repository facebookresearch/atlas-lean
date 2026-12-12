/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.ResidueMapIndexObstruction

-- The three coordinate maps of the split residue algebra force an even index.
example (a : Fin 3 → ZMod 2) : 2 ∣ (Algebra.adjoin ℤ {a}).toSubring.toAddSubgroup.index := by
  apply Algebra.prime_dvd_adjoin_index_of_residue_maps (fun i : Fin 3 ↦ Pi.evalRingHom _ i)
  intro i j e
  by_contra h
  have H := DFunLike.congr_fun e (Pi.single i (1 : ZMod 2))
  simp [Pi.single_eq_of_ne' h] at H
