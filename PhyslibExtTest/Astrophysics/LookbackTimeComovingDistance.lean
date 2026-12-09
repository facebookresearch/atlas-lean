/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Astrophysics.LookbackTimeComovingDistance
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Tests for lookback time and radial comoving distance

Tests the linear scale factor on the positive time interval, with emission at `1 / 2`,
reception at `1`, redshift expansion rate `H u = 1 + u`, and speed of light `2`.
Checks both endpoints, an interior time, zero redshift, and strict comparison.

Sources: D. W. Hogg, *Distance measures in cosmology*, §4, Eq. (14), and §10, Eq. (29), with
`H(u) = H₀ E(u)`; D. Tong, *Cosmology*, §1.1.2 (the FRW metric) and §1.1.3 (redshift).
https://ned.ipac.caltech.edu/level5/Hogg/Hogg4.html
https://ned.ipac.caltech.edu/level5/Hogg/Hogg10.html
https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS2
https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS3
-/

namespace MathlibExtTest.Physics.LookbackTimeComovingDistance

open Set

private theorem linear_model :
    let z : ℝ → ℝ := fun t => 1 / t - 1
    let tL : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, 1 / ((1 + v) * (1 + v))
    let DC : ℝ → ℝ := fun u => 2 * ∫ v in (0 : ℝ)..u, 1 / (1 + v)
    z 1 = 0 ∧
    (∀ t ∈ Icc (1 / 2 : ℝ) 1, z t ∈ Icc 0 (z (1 / 2)) ∧
      1 - t = tL (z t) ∧ (2 * ∫ τ in t..1, 1 / τ) = DC (z t)) ∧
    tL 0 = 0 ∧ DC 0 = 0 ∧
    ∀ u ∈ Icc 0 (z (1 / 2)), 0 < u → 2 * tL u < DC u :=
  MathlibExt.Physics.lookback_time_comoving_distance (fun t : ℝ => t) (fun u => 1 + u)
    (Ioi 0) (tₑ := 1 / 2) (t₀ := 1) (c := 2) isOpen_Ioi (ordConnected_Ioi)
    contDiff_id.contDiffOn (fun t ht => ht) (by norm_num) (by norm_num)
    (by norm_num) rfl
    (by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      simpa using one_div_pos.mpr htpos)
    (by intro t _; simp)
    (by norm_num)

example : 1 / (1 : ℝ) - 1 = 0 := linear_model.1

example : (∫ v in (0 : ℝ)..0, 1 / ((1 + v) * (1 + v))) = 0 ∧
    (2 : ℝ) * (∫ v in (0 : ℝ)..0, 1 / (1 + v)) = 0 :=
  ⟨linear_model.2.2.1, linear_model.2.2.2.1⟩

example : (1 : ℝ) ∈ Icc 0 1 ∧
    (1 / 2 : ℝ) = (∫ v in (0 : ℝ)..1, 1 / ((1 + v) * (1 + v))) ∧
    (2 : ℝ) * (∫ t in (1 / 2 : ℝ)..1, 1 / t) =
      2 * (∫ v in (0 : ℝ)..1, 1 / (1 + v)) := by
  convert linear_model.2.1 (1 / 2) (by norm_num) using 1 <;> norm_num

example : (1 / 3 : ℝ) ∈ Icc 0 1 ∧
    (1 / 4 : ℝ) = (∫ v in (0 : ℝ)..(1 / 3), 1 / ((1 + v) * (1 + v))) ∧
    (2 : ℝ) * (∫ t in (3 / 4 : ℝ)..1, 1 / t) =
      2 * (∫ v in (0 : ℝ)..(1 / 3), 1 / (1 + v)) := by
  convert linear_model.2.1 (3 / 4) (by norm_num) using 1 <;> norm_num

example : (1 : ℝ) < 2 * (∫ v in (0 : ℝ)..1, 1 / (1 + v)) := by
  have htime := (linear_model.2.1 (1 / 2) (by norm_num)).2.1
  have hlt := linear_model.2.2.2.2 1 (by norm_num) (by norm_num)
  norm_num only at htime hlt
  rw [← htime] at hlt
  convert hlt using 1
  norm_num

example : (1 / 2 : ℝ) < 2 * (∫ v in (0 : ℝ)..(1 / 3), 1 / (1 + v)) := by
  have htime := (linear_model.2.1 (3 / 4) (by norm_num)).2.1
  have hlt := linear_model.2.2.2.2 (1 / 3) (by norm_num) (by norm_num)
  norm_num only at htime hlt
  rw [← htime] at hlt
  convert hlt using 1
  norm_num

end MathlibExtTest.Physics.LookbackTimeComovingDistance
