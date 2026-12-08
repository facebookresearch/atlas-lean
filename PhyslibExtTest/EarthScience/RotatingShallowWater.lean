/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.RotatingShallowWater
import Mathlib.Tactic.FinCases

/-!
# Rotating shallow-water equations on the f-plane and beta-plane

Concrete consumers of `PhyslibExt.EarthScience.RotatingShallowWater`.

## i. Overview

The affine Coriolis parameter on the f-plane and the beta-plane, coordinate-slice regularity and
partial derivatives of a constant field, the material derivative and the rest residual of the
zero fields, the wave speed for `g = H = 1`, and the horizontal Coriolis acceleration at zero
velocity.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. Coriolis parameter
- B. Constant and zero fields
- C. Wave speed and Coriolis acceleration
-/

namespace EarthScience.RotatingShallowWaterTest

open EarthScience
open scoped Matrix

/-! ## A. Coriolis parameter -/

example (f₀ y : ℝ) : affineCoriolis f₀ 0 y = f₀ := by
  simp [affineCoriolis]

example (f₀ β y₁ y₂ : ℝ) :
    affineCoriolis f₀ β y₂ - affineCoriolis f₀ β y₁ = β * (y₂ - y₁) := by
  simp only [affineCoriolis]
  ring

/-! ## B. Constant and zero fields -/

example (c : ℝ) : sliceRegular (fun _ _ _ => c) := fun _ _ _ =>
  ⟨differentiableAt_const c, differentiableAt_const c, differentiableAt_const c⟩

example (c t x y : ℝ) : partialT (fun _ _ _ => c) t x y = 0 := by
  simp [partialT]

example (t x y : ℝ) :
    materialDerivative (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) t x y = 0 := by
  simp [materialDerivative, partialT, partialX, partialY]

example (g H f₀ β t x y : ℝ) :
    restResidual g H f₀ β (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) t x y = 0 := by
  funext i
  fin_cases i <;> simp [restResidual, partialT, partialX, partialY]

/-! ## C. Wave speed and Coriolis acceleration -/

example : (waveSpeed 1 1 one_pos one_pos).val = 1 := by
  simp [waveSpeed]

example (f : ℝ) (a r : Fin 3 → ℝ) :
    let Ω : Fin 3 → ℝ := ![0, 0, f / 2]
    let V : Fin 3 → ℝ := ![0, 0, 0]
    (a + Ω ⨯₃ V) + Ω ⨯₃ (V + Ω ⨯₃ r) =
      a + ![-f * 0, f * 0, 0] + Ω ⨯₃ (Ω ⨯₃ r) :=
  local_coriolis_acceleration f 0 0 a r

end EarthScience.RotatingShallowWaterTest
