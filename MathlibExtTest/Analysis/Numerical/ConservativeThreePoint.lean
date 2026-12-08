/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ConservativeThreePoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt.Analysis.FiniteVolume

-- The periodic branch needs no summability assumption on the initial state.
example (u : ZMod 3 → ℝ) :
    (∑ j : ZMod 3, threePointUpdate Prod.fst 1 u j) = ∑ j : ZMod 3, u j := by
  let U : ℕ → ZMod 3 → ℝ := fun n => if n = 0 then u else threePointUpdate Prod.fst 1 u
  have hu (j : ZMod 3) : U (0 + 1) j = threePointUpdate Prod.fst (1 / 1) (U 0) j := by
    norm_num [U]
  have h := (threePoint_mass_eq id continuous_id Prod.fst continuous_fst
    (fun _ => rfl) 1 1 (by norm_num) (by norm_num)).2 3 U 0 hu
  simpa [U] using h.2

-- A non-unit mesh width keeps the weight in the infinite-grid mass computation.
example (u : ℤ → ℝ) (hu : Summable u) :
    Summable (threePointUpdate Prod.fst (1 / 2) u) ∧
      (∑' j : ℤ, threePointUpdate Prod.fst (1 / 2) u j * 2) = ∑' j : ℤ, u j * 2 := by
  let U : ℕ → ℤ → ℝ := fun n => if n = 0 then u else threePointUpdate Prod.fst (1 / 2) u
  have hh (j : ℤ) : U (0 + 1) j = threePointUpdate Prod.fst (1 / 2) (U 0) j := by
    norm_num [U]
  have h := (threePoint_mass_eq id continuous_id Prod.fst continuous_fst
    (fun _ => rfl) 2 1 (by norm_num) (by norm_num)).1
      (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).locallyLipschitz rfl U 0
      (by simpa [U] using hu) hh
  simpa [U] using h.2.2

-- A quadratic flux is locally Lipschitz, but not globally Lipschitz. Check the
-- infinite-grid flux series as well as the updated state and its weighted mass.
private noncomputable def quadraticFlux (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + p.2 ^ 2) / 4

example (u : ℤ → ℝ) (hu : Summable u) :
    Summable (fun j : ℤ => quadraticFlux (u j, u (j + 1))) ∧
      (∑' j : ℤ, (quadraticFlux (u j, u (j + 1)) - quadraticFlux (u (j - 1), u j))) = 0 ∧
      Summable (threePointUpdate quadraticFlux (1 / 2) u) ∧
      (∑' j : ℤ, threePointUpdate quadraticFlux (1 / 2) u j * 2) = ∑' j : ℤ, u j * 2 := by
  let U : ℕ → ℤ → ℝ := fun n => if n = 0 then u else threePointUpdate quadraticFlux (1 / 2) u
  have hF : ContDiff ℝ 1 quadraticFlux :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const 4
  have hconsistent (a : ℝ) : quadraticFlux (a, a) = a ^ 2 / 2 := by
    unfold quadraticFlux
    ring
  have hstep (j : ℤ) : U (0 + 1) j = threePointUpdate quadraticFlux (1 / 2) (U 0) j := by
    norm_num [U]
  have h := (threePoint_mass_eq (fun a : ℝ => a ^ 2 / 2)
    ((continuous_id.pow 2).div_const 2) quadraticFlux hF.continuous hconsistent
    2 1 (by norm_num) (by norm_num)).1
      hF.locallyLipschitz (by norm_num) U 0 (by simpa [U] using hu) hstep
  simpa [U] using h
