/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.TwoSlitFraunhofer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Fraunhofer diffraction by two finite-width slits

Concrete tests of `PhyslibExt.Physics.twoSlit_fraunhofer_pattern` with wavelength
one, slit width two and centre separation six, including accessible, inaccessible,
missing and central orders, zeros, displaced maxima and screen coordinates.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace PhyslibExtTest.ClassicalMechanics.TwoSlitFraunhofer

private noncomputable def amplitude (θ : ℝ) : ℂ :=
  ∫ y in Set.Icc (-4 : ℝ) (-2) ∪ Set.Icc 2 4,
    Complex.exp (-Complex.I * ((2 * Real.pi * y * Real.sin θ : ℝ) : ℂ))

private noncomputable def intensity (θ : ℝ) : ℝ := ‖amplitude θ‖ ^ 2 / 16

private noncomputable def angles : Set ℝ := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

private noncomputable def interior : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)

private noncomputable def centralOrders : Set ℤ := {m | ∃ θ ∈ angles,
  6 * Real.sin θ = (m : ℝ) ∧ |2 * Real.sin θ| < 1}

example :
    (∀ θ : ℝ, IntegrableOn
      (fun y : ℝ => Complex.exp (-Complex.I * ((2 * Real.pi * y * Real.sin θ : ℝ) : ℂ)))
      (Set.Icc (-4) (-2) ∪ Set.Icc 2 4)) ∧
    amplitude (Real.arcsin (1 / 6)) = ((-4 * Real.sinc (Real.pi / 3) : ℝ) : ℂ) ∧
    intensity (Real.arcsin (1 / 6)) = Real.sinc (Real.pi / 3) ^ 2 ∧
    (0 ≤ intensity (Real.arcsin (1 / 6)) ∧ intensity (Real.arcsin (1 / 6)) ≤ 1) ∧
    intensity (Real.arcsin (1 / 6)) ≠ 0 ∧
    intensity (Real.arcsin (1 / 2)) = 0 ∧
    intensity (Real.arcsin (1 / 12)) = 0 ∧
    (∃ θ ∈ angles, 6 * Real.sin θ = 6) ∧
    ¬(∃ θ ∈ angles, 6 * Real.sin θ = 7) ∧
    (2 : ℤ) ∈ centralOrders ∧ (3 : ℤ) ∉ centralOrders ∧
    centralOrders.Finite ∧ centralOrders.ncard = 5 ∧
    IsLocalMax intensity 0 ∧
    ¬IsLocalMax intensity (Real.arcsin (1 / 6)) ∧
    (deriv intensity (Real.arcsin (1 / 6)) =
      deriv (fun θ : ℝ => Real.sinc (Real.pi * 2 * Real.sin θ) ^ 2) (Real.arcsin (1 / 6)) ∧
      Real.arcsin (1 / 6) *
        deriv (fun θ : ℝ => Real.sinc (Real.pi * 2 * Real.sin θ) ^ 2) (Real.arcsin (1 / 6)) < 0) ∧
    (∃ φ ∈ interior, Real.arcsin (1 / 6) * φ > 0 ∧
      |φ| < |Real.arcsin (1 / 6)| ∧
      |Real.sin φ - Real.sin (Real.arcsin (1 / 6))| < 1 / 12 ∧
      IsLocalMax intensity φ ∧ intensity (Real.arcsin (1 / 6)) < intensity φ) ∧
    (deriv (fun θ : ℝ => Real.sinc (Real.pi * 2 * Real.sin θ) ^ 2)
      (Real.arcsin (1 / 2)) = 0 → deriv intensity (Real.arcsin (1 / 2)) = 0) ∧
    Tendsto (fun y : ℝ => Real.sin (Real.arctan (y / 10)) / (y / 10))
      (𝓝[≠] 0) (𝓝 1) ∧
    (Real.cos (Real.pi * 6 * ((10 / 3) / 10)) ^ 2 = 1) := by
  have h := PhyslibExt.Physics.twoSlit_fraunhofer_pattern
    (lam := 1) (a := 2) (d := 6) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  rcases h with ⟨hi, ha, hf, h0, hb, hz, hg, ho, hac, hm, hc, hfin, hcount,
    hlocal, hmax, hshift, houter, hscreen⟩
  have hA : ∀ θ, amplitude θ =
      ((4 * Real.sinc (Real.pi * 2 * Real.sin θ) *
        Real.cos (Real.pi * 6 * Real.sin θ) : ℝ) : ℂ) := by
    intro θ
    convert ha θ using 1 <;> norm_num [amplitude,
      PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber]; ring_nf; simp
  have hF : ∀ θ, intensity θ =
      Real.sinc (Real.pi * 2 * Real.sin θ) ^ 2 *
        Real.cos (Real.pi * 6 * Real.sin θ) ^ 2 := by
    intro θ
    rw [intensity, hA θ]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hs1 : Real.sin (Real.arcsin (1 / 6)) = 1 / 6 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hs3 : Real.sin (Real.arcsin (1 / 2)) = 1 / 2 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hsh : Real.sin (Real.arcsin (1 / 12)) = 1 / 12 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hi1 : Real.arcsin (1 / 6) ∈ interior :=
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr (by norm_num),
      Real.arcsin_lt_pi_div_two.mpr (by norm_num)⟩
  have hIntensity : intensity = fun θ =>
      ‖∫ y in Set.Icc (-6 / 2 - 2 / 2) (-6 / 2 + 2 / 2) ∪
        Set.Icc (6 / 2 - 2 / 2) (6 / 2 + 2 / 2),
        Complex.exp (-Complex.I *
          ((PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber 1 *
            y * Real.sin θ : ℝ) : ℂ))‖ ^ 2 / (2 * 2) ^ 2 := by
    ext θ
    norm_num [intensity, amplitude,
      PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber]
  have hCentral : ∀ m : ℤ, m ∈ centralOrders ↔ |(m : ℝ)| < 3 ∧ |(m : ℝ)| ≤ 6 := by
    intro m
    simpa [centralOrders, angles, show (6 : ℝ) / 2 = 3 by norm_num] using hc m
  have hcnt : centralOrders.ncard = 5 := by
    have h := (hcount (by norm_num)).2
    norm_num at h
    have heq : {m : ℤ | ∃ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        6 * Real.sin θ = (m : ℝ) ∧ 2 * |Real.sin θ| < 1} = centralOrders := by
      ext m
      simp [centralOrders, angles, abs_mul]
    have heq' : {m : ℤ | ∃ θ, (-(Real.pi / 2) ≤ θ ∧ θ ≤ Real.pi / 2) ∧
        6 * Real.sin θ = (m : ℝ) ∧ 2 * |Real.sin θ| < 1} = centralOrders := by
      simpa only [Set.mem_Icc] using heq
    rw [heq'] at h
    exact_mod_cast h
  have hs := hshift (Real.arcsin (1 / 6)) 1 hi1 (by norm_num)
    (by norm_num [hs1]) (by norm_num [hs1])
  have hscreen10 := hscreen 10 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcnt, ?_, ?_, ?_, ?_, ?_,
    hscreen10.1, ?_⟩
  · intro θ
    convert hi θ using 1 <;> norm_num [
      PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber]
  · rw [hA, hs1]
    have h1 : Real.pi * 2 * (1 / 6) = Real.pi / 3 := by ring
    have h2 : Real.pi * 6 * (1 / 6) = Real.pi := by ring
    rw [h1, h2, Real.cos_pi]
    push_cast
    ring
  · rw [hF, hs1]
    have h1 : Real.pi * 2 * (1 / 6) = Real.pi / 3 := by ring
    have h2 : Real.pi * 6 * (1 / 6) = Real.pi := by ring
    rw [h1, h2, Real.cos_pi]
    ring
  · have h := hb (Real.arcsin (1 / 6))
    rw [h0] at h
    simpa only [← congrFun hIntensity (Real.arcsin (1 / 6))] using h
  · intro hzI
    have h := hm (Real.arcsin (1 / 6)) 1 (by norm_num) (by norm_num [hs1])
    have hzraw := (congrFun hIntensity (Real.arcsin (1 / 6))).symm.trans hzI
    obtain ⟨n, _, hn⟩ := h.mp hzraw
    norm_num at hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith only [hn]
    have hnlt : (n : ℝ) < 1 := by linarith only [hn]
    have hnpos' : (0 : ℤ) < n := by exact_mod_cast hnpos
    have hnlt' : n < (1 : ℤ) := by exact_mod_cast hnlt
    omega
  · have h := (hz (Real.arcsin (1 / 2))).mpr
      (Or.inl ⟨1, by norm_num, by norm_num [hs3]⟩)
    simpa only [← congrFun hIntensity (Real.arcsin (1 / 2))] using h
  · have h := (hz (Real.arcsin (1 / 12))).mpr
      (Or.inr ⟨0, by norm_num [hsh]⟩)
    simpa only [← congrFun hIntensity (Real.arcsin (1 / 12))] using h
  · simpa [angles] using (hac 6).mpr (by norm_num)
  · simpa [angles] using (hac 7).not.mpr (by norm_num)
  · exact (hCentral 2).mpr (by norm_num)
  · rw [hCentral]
    norm_num
  · simpa [centralOrders, angles] using hfin
  · simpa only [← hIntensity] using hlocal
  · have h := hmax (Real.arcsin (1 / 6)) 1 hi1
      (by norm_num [hs1]) (by norm_num [hs1])
    simpa only [← hIntensity, iff_false, Int.one_ne_zero] using h
  · simpa only [← hIntensity, div_one] using And.intro hs.1 hs.2.1
  · obtain ⟨φ, hφ, hsign, habs, hdist, hmax, hlt⟩ := hs.2.2
    refine ⟨φ, hφ, hsign, habs, ?_, ?_, ?_⟩
    · norm_num at hdist ⊢
      exact hdist
    · simpa only [← hIntensity] using hmax
    · simpa only [← congrFun hIntensity (Real.arcsin (1 / 6)),
        ← congrFun hIntensity φ] using hlt
  · intro he
    have hi3 : Real.arcsin (1 / 2) ∈ interior :=
      ⟨Real.neg_pi_div_two_lt_arcsin.mpr (by norm_num),
        Real.arcsin_lt_pi_div_two.mpr (by norm_num)⟩
    have h := houter (Real.arcsin (1 / 2)) 3 hi3
      (by norm_num [hs3]) (by norm_num [hs3]) (by simpa only [div_one] using he)
    simpa only [← hIntensity] using h
  · simpa using (hscreen10.2.2 (10 / 3)).mpr ⟨2, by norm_num⟩

example :
    (6 * ((((2 : ℤ) : ℝ) * 1 * 10 / 6) / 10) = 2) ∧
    (((3 : ℤ) : ℝ) * 1 * 10 / 6 - ((2 : ℤ) : ℝ) * 1 * 10 / 6 = 5 / 3) := by
  have h := PhyslibExt.Physics.twoSlit_fraunhofer_pattern
    (lam := 1) (a := 2) (d := 6) (by norm_num) (by norm_num) (by norm_num)
  have hs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 10 (by norm_num)
  convert hs.2.1 2 using 1 <;> norm_num

example :
    (∫ y in Set.Icc (-2 : ℝ) 0 ∪ Set.Icc 0 2,
      Complex.exp (-Complex.I * ((2 * Real.pi * y * Real.sin 0 : ℝ) : ℂ))) = (4 : ℂ) := by
  have h := PhyslibExt.Physics.twoSlit_fraunhofer_pattern
    (lam := 1) (a := 2) (d := 2) (by norm_num) (by norm_num) (by norm_num)
  convert h.2.1 0 using 1 <;> norm_num [
    PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber]

end PhyslibExtTest.ClassicalMechanics.TwoSlitFraunhofer
