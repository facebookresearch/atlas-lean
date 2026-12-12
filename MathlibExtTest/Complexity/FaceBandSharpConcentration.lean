/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FaceBandSharpConcentration
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {n m : ℕ} (y : BoolCube m) (B : Finset (Finset (Fin m))) (g : BoolCube n → ℝ) :
    (∑ S : Finset (Fin n),∑ T ∈ B,(boolFourierCoeff m (fun z => boolFourierCoeff n
      (fun x => if z=y then g x else 0) S) T)^2) =
        B.card/(2:ℝ)^m*((𝔼 x,g x^2)/(2:ℝ)^m) := by
  obtain ⟨_,_,h,_⟩ := face_band_sharp_concentration y (fun _ : Finset (Fin n) => B)
  exact (h g).2.mpr (fun _ _ => rfl)
