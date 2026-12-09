/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.EquilibriumNoRatchet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# Tests for zero steady current at thermal equilibrium

The examples specialize
`WantedExt.Biology.EquilibriumNoRatchetWanted.equilibrium_no_ratchet` to a flat potential
with period two and to the nonconstant sine potential with period `2 * Real.pi`.
The flat case identifies every normalized stationary density as one half; the sine case
checks zero current, a positive partition function and strict positivity of the density.
A final example derives uniqueness for two stationary densities in the same sine potential.
-/

namespace DomainsTest.Biology.Biophysics.EquilibriumNoRatchet

open WantedExt.Biology.EquilibriumNoRatchetWanted
open WantedExt.Biology.OverdampedSmoluchowskiWanted

example (P : ℝ → ℝ) (hP : ContDiff ℝ 1 P) (hperiod : Function.Periodic P 2)
    (hnorm : (∫ x in (0 : ℝ)..2, P x) = 1) (j : ℝ)
    (hstat : ∀ x, probabilityCurrent 3 2 0 (fun _ => 0) (fun x _ => P x) x 1 = j) :
    j = 0 ∧ ∀ x, P x = 1 / 2 := by
  obtain ⟨hj, -, hp⟩ := equilibrium_no_ratchet 2 3 2 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 0) contDiff_const (fun _ => rfl) P hP hperiod hnorm j hstat
  refine ⟨hj, fun x => ?_⟩
  simpa [boltzmannDensity, partitionFunction] using hp x

example (P : ℝ → ℝ) (hP : ContDiff ℝ 1 P)
    (hperiod : Function.Periodic P (2 * Real.pi))
    (hnorm : (∫ x in 0..2 * Real.pi, P x) = 1) (j : ℝ)
    (hstat : ∀ x, probabilityCurrent 3 2 0 Real.sin (fun x _ => P x) x 1 = j) :
    j = 0 ∧ 0 < partitionFunction (2 * Real.pi) 2 3 Real.sin ∧ ∀ x, 0 < P x := by
  obtain ⟨hj, hZ, hp⟩ := equilibrium_no_ratchet (2 * Real.pi) 3 2 3 2
    (mul_pos (by norm_num) Real.pi_pos) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Real.sin Real.contDiff_sin Real.sin_periodic P hP hperiod hnorm j hstat
  refine ⟨hj, hZ, fun x => ?_⟩
  rw [hp x, boltzmannDensity]
  exact div_pos (Real.exp_pos _) hZ

example (P Q : ℝ → ℝ) (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (hPperiod : Function.Periodic P (2 * Real.pi))
    (hQperiod : Function.Periodic Q (2 * Real.pi))
    (hPnorm : (∫ x in 0..2 * Real.pi, P x) = 1)
    (hQnorm : (∫ x in 0..2 * Real.pi, Q x) = 1) (j k : ℝ)
    (hPstat : ∀ x, probabilityCurrent 3 2 0 Real.sin (fun x _ => P x) x 1 = j)
    (hQstat : ∀ x, probabilityCurrent 3 2 0 Real.sin (fun x _ => Q x) x 1 = k) :
    P = Q := by
  have hp := (equilibrium_no_ratchet (2 * Real.pi) 3 2 3 2
    (mul_pos (by norm_num) Real.pi_pos) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Real.sin Real.contDiff_sin Real.sin_periodic P hP hPperiod hPnorm j hPstat).2.2
  have hq := (equilibrium_no_ratchet (2 * Real.pi) 3 2 3 2
    (mul_pos (by norm_num) Real.pi_pos) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Real.sin Real.contDiff_sin Real.sin_periodic Q hQ hQperiod hQnorm k hQstat).2.2
  exact funext fun x => (hp x).trans (hq x).symm

end DomainsTest.Biology.Biophysics.EquilibriumNoRatchet
