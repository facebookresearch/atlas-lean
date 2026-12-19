/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NineteenPowerUnitImagesInTheRealNinthCyclotomicField

open Polynomial MetaMathlibExt

example :
    let B := AdjoinRoot (X ^ 3 - 3 * X - 1 : ℤ[X])
    ∃ e : Fin 3 → B →+* ZMod 361,
      (Set.range (fun (w : Bˣ) (i : Fin 3) ↦ Units.map (e i).toMonoidHom w)).ncard = 233928 := by
  obtain ⟨_, _, _, _, _, _, e, _, _, size, _⟩ :=
    nineteen_power_unit_images_in_the_real_ninth_cyclotomic_field 1
  exact ⟨e, size⟩
