/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.GouyChapmanRescaling
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Debye rescaling

With `e = ε = T = 1`, `k_B = 2` and `C₀ = 1/4`, the Debye length is `2`. At the endpoint,
a quadratic potential with `ψ(0) = 2`, `ψ'(0) = 3` and `ψ''(0) = sinh(1)/2` obeys the
unreduced equation there. Independently differentiating its rescalings checks the first
and second derivatives at scale `2` and rules out scale `1` at the endpoint alone.
-/

open Set
open Domains.Biology.Biophysics.GouyChapmanRescaling (reduced_equation_iff_debye)
open WantedExt.Biology.Biophysics.GouyChapmanWanted (debye)

namespace DomainsTest.Biology.Biophysics.GouyChapmanRescaling

private noncomputable def potential (x : ℝ) : ℝ := 2 + 3 * x + Real.sinh 1 / 4 * x ^ 2

private noncomputable def slope (x : ℝ) : ℝ := 3 + Real.sinh 1 / 2 * x

example : HasDerivWithinAt (fun X => potential (2 * X) / 2) 3 (Ici 0) 0 ∧
    HasDerivWithinAt (fun X => 2 * slope (2 * X) / 2)
      (Real.sinh (potential 0 / 2)) (Ici 0) 0 := by
  have hquad : (fun X => potential (2 * X) / 2) =
      (fun X => 1 + 3 * X + Real.sinh 1 / 2 * X ^ 2) := by
    funext X
    unfold potential
    ring
  have hlin : (fun X => 2 * slope (2 * X) / 2) = (fun X => 3 + Real.sinh 1 * X) := by
    funext X
    unfold slope
    ring
  rw [hquad, hlin]
  constructor
  · have hid := hasDerivAt_id (0 : ℝ)
    simpa [id, Pi.add_def] using (((hid.const_mul 3).const_add 1).add
      ((hid.pow 2).const_mul (Real.sinh 1 / 2))).hasDerivWithinAt (s := Ici 0)
  · simpa [potential, id] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (Real.sinh 1)).const_add 3).hasDerivWithinAt (s := Ici 0)

example : ¬ HasDerivWithinAt (fun X => slope X / 2)
    (Real.sinh (potential 0 / 2)) (Ici 0) 0 := by
  have hlin : (fun X => slope X / 2) = (fun X => 3 / 2 + (Real.sinh 1 / 4) * X) := by
    funext X
    unfold slope
    ring
  rw [hlin]
  have hslope : HasDerivWithinAt (fun X => 3 / 2 + (Real.sinh 1 / 4) * X)
      (Real.sinh 1 / 4) (Ici 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sinh 1 / 4)).const_add (3 / 2)
    simpa [id] using h.hasDerivWithinAt (s := Ici 0)
  intro h
  have huniq : UniqueDiffWithinAt ℝ (Ici 0) (0 : ℝ) := uniqueDiffOn_Ici 0 0 le_rfl
  have heq : Real.sinh 1 / 4 = Real.sinh 1 := by
    simpa [potential] using (hslope.derivWithin huniq).symm.trans (h.derivWithin huniq)
  have hne : Real.sinh (1 : ℝ) ≠ 0 := Real.sinh_ne_zero.mpr one_ne_zero
  exact hne (by linarith)

-- A client obtains the normalized equation at the boundary without unfolding the Debye length.
example (ψ ψ' : ℝ → ℝ)
    (hψ : ∀ x, 0 ≤ x → HasDerivWithinAt ψ (ψ' x) (Ici 0) x ∧
      HasDerivWithinAt ψ' (2 * 1 * (1 / 4) / 1 * Real.sinh (1 * ψ x / (2 * 1))) (Ici 0) x) :
    HasDerivWithinAt (fun X => debye 1 1 2 1 (1 / 4) * ψ' (debye 1 1 2 1 (1 / 4) * X) / 2)
      (Real.sinh (ψ 0 / 2)) (Ici 0) 0 := by
  simpa only [one_mul, mul_one, mul_zero] using
    ((reduced_equation_iff_debye 1 1 2 1 (1 / 4) one_pos one_pos two_pos one_pos (by norm_num)
      ψ ψ' hψ).1 0 le_rfl).2

end DomainsTest.Biology.Biophysics.GouyChapmanRescaling
