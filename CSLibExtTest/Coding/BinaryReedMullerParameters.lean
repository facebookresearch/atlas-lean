/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.BinaryReedMullerParameters
import Mathlib.Tactic.NormNum

open Cslib.CodingTheory.ReedMuller Finset
open scoped ENat

-- In four variables, order two has 1 + 4 + 6 independent monomials and distance four.
example : Module.finrank (ZMod 2) (code (ZMod 2) (Fin 4) 2) = 11 ∧
    (code (ZMod 2) (Fin 4) 2).minDist = 4 := by
  obtain ⟨_, _, hd, hw⟩ := binary_parameters 4 2 (by decide)
  exact ⟨hd.trans (by decide), hw.trans (by norm_num)⟩

-- With no variables there is one coordinate, and the two constant words differ there.
example : Fintype.card (Fin 0 → ZMod 2) = 1 ∧ (code (ZMod 2) (Fin 0) 0).minDist = 1 := by
  obtain ⟨h, _, _, hw⟩ := binary_parameters 0 0 le_rfl
  exact ⟨h.trans (by decide), hw.trans (by norm_num)⟩
