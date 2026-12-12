/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.NuclearScience
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.NormNum

/-!
# Tests for nuclear composition, binding energy and volume activity concentration

Nucleon bookkeeping and the isotope criterion (carbon-12 and carbon-13, deuterium and
tritium), the mass defect, binding energy and binding energy per nucleon (helium-4 and
deuterium), and the activity of a subregion under a uniform volume density.
-/

open MeasureTheory Set PhyslibExt.NuclearScience
public section

namespace PhyslibExtTest.QuantumMechanics.NuclearScience

/-- Deuterium: one proton and one neutron. -/
def deuterium : Nuclide := ⟨1, 1, by norm_num⟩

/-- Tritium: one proton and two neutrons. -/
def tritium : Nuclide := ⟨1, 2, by norm_num⟩

-- Every nuclide has positive atomic number and positive mass number `A = Z + N`.
example (X : Nuclide) :
    0 < X.atomicNumber ∧ X.massNumber = X.atomicNumber + X.neutronNumber ∧ 0 < X.massNumber :=
  ⟨X.atomicNumber_pos, rfl, Nat.add_pos_left X.atomicNumber_pos _⟩

-- Carbon-12 and carbon-13 are distinct isotopes of carbon with mass numbers `12` and `13`.
example :
    (⟨6, 6, by norm_num⟩ : Nuclide).AreIsotopes ⟨6, 7, by norm_num⟩ ∧
      (⟨6, 6, by norm_num⟩ : Nuclide).massNumber = 12 ∧
      (⟨6, 7, by norm_num⟩ : Nuclide).massNumber = 13 :=
  ⟨⟨rfl, by decide⟩, rfl, rfl⟩

-- Deuterium and tritium are distinct isotopes of hydrogen, with mass numbers `2` and `3`.
example : deuterium.AreIsotopes tritium ∧ deuterium.massNumber = 2 ∧ tritium.massNumber = 3 :=
  ⟨⟨rfl, by decide⟩, rfl, rfl⟩

-- No nuclide is a distinct isotope of itself.
example (X : Nuclide) : ¬ X.AreIsotopes X :=
  fun h => h.2 rfl

-- For helium-4 the free-nucleon mass in the mass defect is `2 mp + 2 mn`.
example (mp mn M : ℝ) :
    (⟨2, 2, by norm_num⟩ : Nuclide).massDefect mp mn M = 2 * mp + 2 * mn - M := by
  norm_num [Nuclide.massDefect]

-- With unit free nucleon masses, nuclear mass `3 / 2` and light speed `2`, deuterium has mass
-- defect `1 / 2`, binding energy `2` and binding energy per nucleon `1`.
example :
    deuterium.massDefect 1 1 (3 / 2) = 1 / 2 ∧
      deuterium.bindingEnergy 1 1 (3 / 2) 2 = 2 ∧
      deuterium.bindingEnergyPerNucleon 1 1 (3 / 2) 2 = 1 := by
  norm_num [Nuclide.massDefect, Nuclide.bindingEnergy, Nuclide.bindingEnergyPerNucleon,
    Nuclide.massNumber, deuterium]

-- For a uniform density `k` on a region `R` of positive finite volume, the total activity is
-- the integral, and a measurable subregion `S ⊆ R` of volume `v` holds activity `v c̄`.
example (R S : Set (EuclideanSpace ℝ (Fin 3))) (hR : MeasurableSet R) (hS : MeasurableSet S)
    (hSR : S ⊆ R) (hR0 : volume R ≠ 0) (hRtop : volume R ≠ ⊤)
    (c : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℝ) (hc : ∀ x ∈ R, c x = k) :
    ∫ x in S, c x =
      volume.real S * meanVolumeActivityConcentration (∫ x in R, c x) (volume.real R) := by
  have hRint : ∫ x in R, c x = volume.real R * k := by
    rw [setIntegral_congr_fun hR (fun x hx => hc x hx), setIntegral_const, smul_eq_mul]
  have hSint : ∫ x in S, c x = volume.real S * k := by
    rw [setIntegral_congr_fun hS (fun x hx => hc x (hSR hx)), setIntegral_const, smul_eq_mul]
  have hV : volume.real R ≠ 0 := by
    simp [Measure.real, ENNReal.toReal_eq_zero_iff, hR0, hRtop]
  rw [hSint, meanVolumeActivityConcentration, hRint, mul_div_cancel_left₀ k hV]

end PhyslibExtTest.QuantumMechanics.NuclearScience
