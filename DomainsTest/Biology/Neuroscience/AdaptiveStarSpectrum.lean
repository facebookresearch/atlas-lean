/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.AdaptiveStarSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-! # Tests of the adaptive star spectrum on a smooth periodic response -/

namespace DomainsTest.Biology.Neuroscience.AdaptiveStarSpectrum

open Domains.Biology.Neuroscience.AdaptiveStarSpectrum Real Matrix Polynomial

private noncomputable def cue (t : ℝ) := sin t * (1 + cos t)
private noncomputable def response (t : ℝ) := (1 + cos t) / 2

private theorem modelJets : EndpointSlopes cue sin response 2 1 (-1) := by
  have df (t : ℝ) : HasDerivAt cue (cos t * (1 + cos t) + sin t * (-sin t)) t := by
    convert (hasDerivAt_sin t).fun_mul ((hasDerivAt_cos t).const_add 1) using 1
    rfl
  have dh (t : ℝ) : HasDerivAt response (-sin t / 2) t :=
    ((hasDerivAt_cos t).const_add 1).div_const 2
  exact ⟨by simp [cue], by simp [cue], by convert df 0 using 1; norm_num, by simpa using df π,
    by simpa using hasDerivAt_sin 0, by simpa using hasDerivAt_sin π,
    by simpa using dh 0, by simpa using dh π⟩

private abbrev winner : Finset (Fin 2) := {1}

example : field 3 (-1) 1 1 1 1 cue sin response (point winner 3 1 1) = 0 :=
  field_point winner 3 (-1) 1 1 1 1 cue sin response modelJets.f_zero modelJets.f_pi sin_zero sin_pi
    (by norm_num [response]) (by norm_num [response])

example : HasFDerivAt (field 3 (-1) 1 1 1 1 cue sin response)
    (jacobian winner (-1) 1 1 4 1 (-1)).toLin'.toContinuousLinearMap (point winner 3 1 1) := by
  convert hasFDerivAt_point winner 3 (-1) 1 1 1 1 modelJets using 1
  norm_num

example : (jacobian winner (-1) 1 1 4 1 (-1)).IsHurwitz := by
  apply (singleton_isHurwitz_iff (by decide) (1 : Fin 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mpr
  norm_num

example : ¬ (jacobian winner (-2) 1 1 4 1 (-1)).IsHurwitz := by
  rw [singleton_isHurwitz_iff (by decide) _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

example : ¬ (jacobian winner 0 1 1 4 1 (-1)).IsHurwitz := by
  rw [singleton_isHurwitz_iff (by decide) _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

example : (jacobian (∅ : Finset (Fin 2)) (-1) 1 1 4 1 (-1)).charpoly = (X + 1)^4 * X := by
  rw [charpoly_noWinners]
  norm_num
  ring

example : (jacobian (Finset.univ : Finset (Fin 2)) 1 1 1 4 1 (-1)).IsHurwitz := by
  exact (full_isHurwitz_iff (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)

example : ∃ r : ℝ, 0 < r ∧ r^2 = 2 ∧
    (r : ℂ)*Complex.I ∈ spectrum ℂ ((jacobian winner (-2) 1 1 4 1 (-1)).map (algebraMap ℝ ℂ)) ∧
    -((r : ℂ) * Complex.I) ∈ spectrum ℂ
      ((jacobian winner (-2) 1 1 4 1 (-1)).map (algebraMap ℝ ℂ)) := by
  simpa [winner, show (4 / 2 : ℝ) = 2 by norm_num] using
    imaginary_pair winner (by decide) (b := -2) (β := 1) (q₀ := 1)
    (qπ := -1) (α := 1) (A := 4) (by norm_num) (by norm_num) (by norm_num [winner])

private abbrev mixed : Finset (Fin 3) := {0, 2}

example : HasFDerivAt (field 3 0 1 1 1 1 cue sin response)
    (jacobian mixed 0 1 1 4 1 (-1)).toLin'.toContinuousLinearMap (point mixed 3 1 1) := by
  convert hasFDerivAt_point mixed 3 0 1 1 1 1 modelJets using 1
  norm_num

-- At zero coupling this mixed equilibrium has a zero eigenvalue but no positive-real-part one.
example : field 3 0 1 1 1 1 cue sin response (point mixed 3 1 1) = 0 :=
  field_point mixed 3 0 1 1 1 1 cue sin response modelJets.f_zero modelJets.f_pi sin_zero sin_pi
    (by norm_num [response]) (by norm_num [response])

example : (0 : ℂ) ∈ spectrum ℂ ((jacobian mixed 0 1 1 4 1 (-1)).map (algebraMap ℝ ℂ)) := by
  apply (mem_spectrum_winners mixed (by decide) ..).mpr
  exact Or.inr (Or.inl ⟨by decide, by norm_num⟩)

example (z : ℂ) (hz : z ∈ spectrum ℂ ((jacobian mixed 0 1 1 4 1 (-1)).map (algebraMap ℝ ℂ))) :
    ¬ 0 < z.re := by
  rcases zeroCoupling_spectrum mixed (by decide) (by norm_num) (by norm_num) (by norm_num) hz with
    rfl | hn
  · simp
  · exact hn.le.not_gt

-- With zero phases, frequency 2 and all amplitudes 3, the phase row is the difference
-- of the intrinsic frequencies and the amplitude relaxes toward c+γ=2.
example : field 5 (-1) 1 1 1 1 cue sin response
    (Sum.elim (Sum.elim (fun _ : Fin 2 => 0) (fun _ => 2)) (fun _ => 3)) (.inl (.inl 1)) = 3 := by
  norm_num [field, drive, cue]

example : field 5 (-1) 1 1 1 1 cue sin response
    (Sum.elim (Sum.elim (fun _ : Fin 2 => 0) (fun _ => 2)) (fun _ => 3)) (.inr 1) = -1 := by
  norm_num [field, response]

example : ∃ x y : ℝ, x < 0 ∧ 0 < y ∧
    (x : ℂ) ∈ spectrum ℂ ((jacobian mixed (-1) 1 1 4 1 (-1)).map (algebraMap ℝ ℂ)) ∧
    (y : ℂ) ∈ spectrum ℂ ((jacobian mixed (-1) 1 1 4 1 (-1)).map (algebraMap ℝ ℂ)) :=
  mixed_spectral_signs mixed (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

end DomainsTest.Biology.Neuroscience.AdaptiveStarSpectrum
