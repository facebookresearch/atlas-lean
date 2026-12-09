/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.Mechanics.TwoInertiaFlexibleShaft
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the two-inertia flexible-shaft state-space equation

`DomainsTest.Physics.Mechanics.TwoInertiaFlexibleShaft.polynomial_state_space` applies the theorem
with inertias 2 and 3, stiffness 5, polynomial angles, and a nonempty breakpoint set.
Examples specialize to damping 7 and 0 at zero and at time 3. The twist, speed difference,
input torques, and accelerations are nonzero at both times. The polynomial inputs have
finite left and right limits at the designated breakpoint.

## Reference

G. Shahgholian, "Modeling and Simulation of a Two-Mass Resonant System with Speed Controller",
International Journal of Information and Electronics Engineering 3 (2013), §II
(https://ijiee.org/index.php/ijiee/article/download/723/705/1427), for the motor, load and shaft
dynamics. Here both frame-referenced viscous losses are set to zero and the internal shaft damper is
retained. The source does not prove the four-coordinate state-space implication under the half-line
regularity and breakpoint assumptions used here.
-/

open Set Matrix

namespace DomainsTest.Physics.Mechanics.TwoInertiaFlexibleShaft

private theorem polynomial_state_space (c : ℝ) (hc : 0 ≤ c) (t : ℝ) (ht : 0 ≤ t)
    (ht1 : t ≠ 1) :
    derivWithin (fun r : ℝ => ![r * r + 2 * r + 1, 2 * r + 2,
      2 * (r * r) - r + 3, 4 * r - 1]) (Ici 0) t =
      !![0, 1, 0, 0; -5 / 2, -c / 2, 5 / 2, c / 2;
        0, 0, 0, 1; 5 / 3, c / 3, -5 / 3, -c / 3] *ᵥ
        ![t * t + 2 * t + 1, 2 * t + 2, 2 * (t * t) - t + 3, 4 * t - 1] +
      !![0, 0; 1 / 2, 0; 0, 0; 0, -1 / 3] *ᵥ
        ![4 + 5 * ((t * t + 2 * t + 1) - (2 * (t * t) - t + 3)) +
          c * ((2 * t + 2) - (4 * t - 1)),
          5 * ((t * t + 2 * t + 1) - (2 * (t * t) - t + 3)) +
          c * ((2 * t + 2) - (4 * t - 1)) - 12] := by
  let θm : ℝ → ℝ := fun r => r * r + 2 * r + 1
  let θl : ℝ → ℝ := fun r => 2 * (r * r) - r + 3
  let ωm : ℝ → ℝ := fun r => 2 * r + 2
  let ωl : ℝ → ℝ := fun r => 4 * r - 1
  let Ts : ℝ → ℝ := fun r => 5 * (θm r - θl r) + c * (ωm r - ωl r)
  let Tm : ℝ → ℝ := fun r => 4 + Ts r
  let TL : ℝ → ℝ := fun r => Ts r - 12
  have hTm : Continuous Tm := by dsimp [Tm, Ts, θm, θl, ωm, ωl]; fun_prop
  have hTL : Continuous TL := by dsimp [TL, Ts, θm, θl, ωm, ωl]; fun_prop
  have hθm (r : ℝ) : HasDerivAt θm (ωm r) r := by
    dsimp [θm, ωm]
    simpa [two_mul] using (((hasDerivAt_id r).mul (hasDerivAt_id r)).add
      ((hasDerivAt_id r).const_mul 2)).add_const 1
  have hθl (r : ℝ) : HasDerivAt θl (ωl r) r := by
    dsimp [θl, ωl]
    have hd : HasDerivAt (fun z : ℝ => 2 * (z * z) - z + 3) (2 * (r + r) - 1) r := by
      simpa using ((((hasDerivAt_id r).mul (hasDerivAt_id r)).const_mul 2).sub
        (hasDerivAt_id r)).add_const 3
    convert hd using 1
    ring
  have hωm (r : ℝ) : HasDerivAt ωm 2 r := by
    simpa [ωm] using ((hasDerivAt_id r).const_mul 2).add_const 2
  have hωl (r : ℝ) : HasDerivAt ωl 4 r := by
    simpa [ωl] using ((hasDerivAt_id r).const_mul 4).sub_const 1
  have h := WantedExt.Physics.two_inertia_flexible_shaft_state_space
    (Jm := 2) (Jl := 3) (k := 5) (c := c) (by norm_num) (by norm_num) (by norm_num) hc
    Tm TL {1} (fun _ _ => (finite_singleton 1).inter_of_left _) hTm.continuousOn
    hTL.continuousOn (fun r _ => ⟨Tm r, hTm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩)
    (fun r _ => ⟨TL r, hTL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩)
    (fun r _ => ⟨Tm r, hTm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩)
    (fun r _ => ⟨TL r, hTL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩)
    θm ωm θl ωl Ts (by dsimp [θm]; fun_prop) (by dsimp [θl]; fun_prop)
    (by dsimp [ωm]; fun_prop) (by dsimp [ωl]; fun_prop)
    (fun r _ => (hωm r).differentiableAt.differentiableWithinAt)
    (fun r _ => (hωl r).differentiableAt.differentiableWithinAt)
    (fun r hr => ((hθm r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)).symm)
    (fun r hr => ((hθl r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)).symm)
    (fun _ _ => rfl)
    (fun r hr => by
      rw [(hωm r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr.1)]
      dsimp [Tm]
      ring)
    (fun r hr => by
      rw [(hωl r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr.1)]
      dsimp [TL]
      ring)
    t ⟨ht, by simpa using ht1⟩
  simpa [θm, θl, ωm, ωl, Tm, TL, Ts, add_assoc] using h

example :
    derivWithin (fun r : ℝ => ![r * r + 2 * r + 1, 2 * r + 2,
      2 * (r * r) - r + 3, 4 * r - 1]) (Ici 0) 0 = ![2, 2, -1, 4] := by
  refine (polynomial_state_space 7 (by norm_num) 0 (by norm_num) (by norm_num)).trans ?_
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

example :
    derivWithin (fun r : ℝ => ![r * r + 2 * r + 1, 2 * r + 2,
      2 * (r * r) - r + 3, 4 * r - 1]) (Ici 0) 3 = ![8, 2, 11, 4] := by
  refine (polynomial_state_space 7 (by norm_num) 3 (by norm_num) (by norm_num)).trans ?_
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

example :
    derivWithin (fun r : ℝ => ![r * r + 2 * r + 1, 2 * r + 2,
      2 * (r * r) - r + 3, 4 * r - 1]) (Ici 0) 0 = ![2, 2, -1, 4] := by
  refine (polynomial_state_space 0 (by norm_num) 0 (by norm_num) (by norm_num)).trans ?_
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

example :
    derivWithin (fun r : ℝ => ![r * r + 2 * r + 1, 2 * r + 2,
      2 * (r * r) - r + 3, 4 * r - 1]) (Ici 0) 3 = ![8, 2, 11, 4] := by
  refine (polynomial_state_space 0 (by norm_num) 3 (by norm_num) (by norm_num)).trans ?_
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end DomainsTest.Physics.Mechanics.TwoInertiaFlexibleShaft
