/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourFenceTriangularCalibration
import Mathlib.Tactic

open InformationTheory

-- Four voltages from the support [-2,6] exclude every rival rising/falling-shoulder fit.
example (A l r B : ℝ) (a : 0 < A) (hl : 1 ≤ l) (hr : 1 ≤ r) (bal : |l-r| ≤ 2)
    (read : (![B+A*(l-1)^2,B+A*(l+1)^2,B+A*(l+r+4)^2/2-A*(r+1)^2,
      B+A*(l+r+4)^2/2-A*(r-1)^2] : Fin 4 → ℝ) = ![1,9,23,31]) : A=1 ∧ l=2 ∧ r=2 ∧ B=0 := by
  have h := (four_fence_triangular_calibration 4 (by norm_num)).1 A l r B 1 2 2 0
    ⟨a,hl,hr,by norm_num; exact bal⟩ (by norm_num)
  apply h.mp; convert read using 1; funext i; fin_cases i <;> norm_num
