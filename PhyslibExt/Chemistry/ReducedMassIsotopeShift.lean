/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!
# Reduced-mass isotope shift of hydrogenic lines

In a Coulomb-model hydrogenic atom every line's frequency is proportional to the reduced
mass, so a deuterium line is blue-shifted from the hydrogen line by the ratio of reduced
masses, and the measured shift determines the deuteron-to-proton mass ratio.

## i. Overview

Let `m_e > 0` be the electron mass and `M_H, M_D > 0` the masses of two nuclei of equal
charge, with reduced masses `μ_X = m_e * M_X / (m_e + M_X)`. Each atom is modeled by the
Rydberg formula for inverse transition wavelengths with the particle mass replaced by
`μ_X` and the same nonzero Coulomb coupling. For the same emission transition, the
wavelength ratio is the inverse ratio of reduced masses, the heavier isotope's line is
blue-shifted with a bounded fractional shift, and every shift in range determines a
unique heavier nuclear mass. Only the reduced-mass effect is modeled.

## ii. Key results

- `PhyslibExt.Physics.reduced_mass_isotope_shift`: the wavelength ratio law, the
  blue-shift bound, and the converse mass determination.

## iii. References

- MIT Department of Physics, *Optical Spectroscopy of Hydrogenic Atoms*, Junior Lab,
  MIT OpenCourseWare 8.13–8.14 (2016–2017),
  https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp17/;
- University of Oxford, Physics Practical Course, script OP32,
  https://www-teaching.physics.ox.ac.uk/practical_course/scripts/;
- H. C. Urey, F. G. Brickwedde and G. M. Murphy, *A hydrogen isotope of mass 2 and its
  concentration*, Physical Review 40(1), 1–15 (1932), https://doi.org/10.1103/PhysRev.40.1.
-/

namespace PhyslibExt.Physics

open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

/-- Reduced-mass isotope shift for equal-charge Coulomb-model hydrogenic atoms. The electron
and nuclear masses are positive, the atom masses are `μ_X = m_e * M_X / (m_e + M_X)`, and the
Coulomb couplings agree and are nonzero. For any common emission transition, the wavelength
ratio is `λ_D / λ_H = μ_H / μ_D = (1 + m_e / M_D) / (1 + m_e / M_H)`.

If `M_H < M_D`, the deuterium wavelength is shorter and the fractional shift
`δ = (λ_H - λ_D) / λ_H` lies strictly between zero and `ε / (1 + ε)`, where `ε = m_e / M_H`.
Conversely, every shift in that interval determines a unique positive nuclear mass consistent
with the ratio law, with `M_D / M_H = ε / (ε - δ * (1 + ε)) > 1`.

The wavelength hypotheses use `wavelength_inv_eq_rydbergWavenumber`: they hold for the
Physlib wavelengths of the two three-dimensional atoms. Physlib indexes levels from zero,
so their principal quantum numbers are `n₁ + 1` and `n₂ + 1`. The shared `SpeedOfLight`
contains its positivity condition. Only the reduced-mass effect is modeled.

Sources: MIT Department of Physics, *Optical Spectroscopy of Hydrogenic Atoms*, Junior Lab,
MIT OpenCourseWare 8.13–8.14 (2016–2017),
https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp17/;
University of Oxford, Physics Practical Course, script OP32,
https://www-teaching.physics.ox.ac.uk/practical_course/scripts/;
H. C. Urey, F. G. Brickwedde and G. M. Murphy, *A hydrogen isotope of mass 2 and its
concentration*, Physical Review 40(1), 1–15 (1932), https://doi.org/10.1103/PhysRev.40.1. -/
public theorem reduced_mass_isotope_shift
    (m_e M_H M_D : ℝ) (hm_e : 0 < m_e) (hM_H : 0 < M_H) (hM_D : 0 < M_D)
    (H D : QuantumMechanics.HydrogenAtom 3)
    (hH_mass : H.m = m_e * M_H / (m_e + M_H))
    (hD_mass : D.m = m_e * M_D / (m_e + M_D))
    (hk : H.k ≠ 0) (hcoupling : D.k = H.k)
    (c : SpeedOfLight) (n₁ n₂ : ℕ) (htransition : n₁ < n₂) (lam_H lam_D : ℝ)
    (hH_wavelength : lam_H⁻¹ =
      rydbergWavenumber (H.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat)
    (hD_wavelength : lam_D⁻¹ =
      rydbergWavenumber (D.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat) :
    let μ_H := m_e * M_H / (m_e + M_H)
    let μ_D := m_e * M_D / (m_e + M_D)
    let ε := m_e / M_H
    let δ := (lam_H - lam_D) / lam_H
    (lam_D / lam_H = μ_H / μ_D ∧ μ_H / μ_D = (1 + m_e / M_D) / (1 + ε)) ∧
      (M_H < M_D → lam_D < lam_H ∧ 0 < δ ∧ δ < ε / (1 + ε)) ∧
      (∀ δ' : ℝ, 0 < δ' → δ' < ε / (1 + ε) →
        ∃ M : ℝ, 0 < M ∧ (1 + m_e / M) / (1 + ε) = 1 - δ' ∧
          (∀ M' : ℝ, 0 < M' → (1 + m_e / M') / (1 + ε) = 1 - δ' → M' = M) ∧
          M / M_H = ε / (ε - δ' * (1 + ε)) ∧ 1 < M / M_H) := by
  intro μ_H μ_D ε δ
  have hme0 : m_e ≠ 0 := ne_of_gt hm_e
  have hMH0 : M_H ≠ 0 := ne_of_gt hM_H
  have hMD0 : M_D ≠ 0 := ne_of_gt hM_D
  have hsumH : 0 < m_e + M_H := add_pos hm_e hM_H
  have hsumD : 0 < m_e + M_D := add_pos hm_e hM_D
  have hsumH0 : m_e + M_H ≠ 0 := ne_of_gt hsumH
  have hsumD0 : m_e + M_D ≠ 0 := ne_of_gt hsumD
  have hμD : 0 < m_e * M_D / (m_e + M_D) := div_pos (mul_pos hm_e hM_D) hsumD
  have hDm : 0 < D.m := by
    rw [hD_mass]
    exact hμD
  have hDm0 : D.m ≠ 0 := ne_of_gt hDm
  have hcp : 0 < (c : ℝ) := SpeedOfLight.val_pos c
  have hkD : D.k ≠ 0 := by
    rw [hcoupling]
    exact hk
  have hHfreq : 0 < H.rydbergFrequency := H.rydbergFrequency_pos hk
  have hDfreq : 0 < D.rydbergFrequency := D.rydbergFrequency_pos hkD
  have hDfreq0 : D.rydbergFrequency ≠ 0 := ne_of_gt hDfreq
  have h12 : n₁.succPNat < n₂.succPNat := Nat.succPNat_lt_succPNat.mpr htransition
  have hposH : 0 < lam_H⁻¹ := by
    rw [hH_wavelength]
    exact rydbergWavenumber_pos (div_pos hHfreq hcp) one_ne_zero h12
  have hposD : 0 < lam_D⁻¹ := by
    rw [hD_wavelength]
    exact rydbergWavenumber_pos (div_pos hDfreq hcp) one_ne_zero h12
  have hlamH0 : lam_H ≠ 0 := by
    rintro rfl
    simp at hposH
  have hdenD0 :
      rydbergWavenumber (D.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat ≠ 0 := by
    rw [← hD_wavelength]
    exact ne_of_gt hposD
  have hratio : lam_D / lam_H = H.rydbergFrequency / D.rydbergFrequency := by
    have e : lam_D / lam_H = lam_H⁻¹ / lam_D⁻¹ := by rw [inv_div_inv]
    rw [e, hH_wavelength, hD_wavelength, div_eq_div_iff hdenD0 hDfreq0]
    simp only [rydbergWavenumber]
    ring
  have hfreq : H.rydbergFrequency / D.rydbergFrequency = H.m / D.m := by
    rw [div_eq_div_iff hDfreq0 hDm0, H.rydbergFrequency_eq, D.rydbergFrequency_eq,
      hcoupling]
    ring
  have hmass : H.m / D.m = μ_H / μ_D := by
    have h : H.m / D.m =
        (m_e * M_H / (m_e + M_H)) / (m_e * M_D / (m_e + M_D)) := by
      rw [hH_mass, hD_mass]
    exact h
  have hR1 : lam_D / lam_H = μ_H / μ_D :=
    calc lam_D / lam_H = H.rydbergFrequency / D.rydbergFrequency := hratio
      _ = H.m / D.m := hfreq
      _ = μ_H / μ_D := hmass
  have halg : μ_H / μ_D = (1 + m_e / M_D) / (1 + ε) := by
    have h1e0 : (1 : ℝ) + m_e / M_H ≠ 0 :=
      ne_of_gt (add_pos one_pos (div_pos hm_e hM_H))
    have hden : m_e * M_D / (m_e + M_D) ≠ 0 := ne_of_gt hμD
    change (m_e * M_H / (m_e + M_H)) / (m_e * M_D / (m_e + M_D)) =
      (1 + m_e / M_D) / (1 + m_e / M_H)
    rw [div_eq_div_iff hden h1e0]
    field_simp
    ring
  have hratio2 : lam_D / lam_H = (1 + m_e / M_D) / (1 + m_e / M_H) := by
    rw [hR1]
    exact halg
  refine ⟨⟨hR1, halg⟩, ?_, ?_⟩
  · intro hMD
    have h1e' : 0 < (1 : ℝ) + m_e / M_H := add_pos one_pos (div_pos hm_e hM_H)
    have hmem : (1 : ℝ) + m_e / M_D < 1 + m_e / M_H := by
      have h := (div_lt_div_iff_of_pos_left hm_e hM_D hM_H).mpr hMD
      linarith
    have hr1 : lam_D / lam_H < 1 := by
      rw [hratio2, div_lt_one h1e']
      exact hmem
    have hlamHpos : 0 < lam_H := inv_pos.mp hposH
    have hlt : lam_D < lam_H := (div_lt_one hlamHpos).mp hr1
    have hδ : δ = 1 - lam_D / lam_H := by
      change (lam_H - lam_D) / lam_H = 1 - lam_D / lam_H
      rw [sub_div, div_self hlamH0]
    have hδpos : 0 < δ := by
      rw [hδ]
      linarith
    have hδbd : δ < ε / (1 + ε) := by
      have h1e0' : (1 : ℝ) + m_e / M_H ≠ 0 := ne_of_gt h1e'
      have hid : (1 : ℝ) - (1 + m_e / M_D) / (1 + m_e / M_H) =
          (m_e / M_H - m_e / M_D) / (1 + m_e / M_H) := by
        field_simp
        ring
      have hmain : (1 : ℝ) - (1 + m_e / M_D) / (1 + m_e / M_H) <
          (m_e / M_H) / (1 + m_e / M_H) := by
        rw [hid, div_lt_div_iff_of_pos_right h1e']
        have hpos : 0 < m_e / M_D := div_pos hm_e hM_D
        linarith
      rw [hδ, hratio2]
      exact hmain
    exact ⟨hlt, hδpos, hδbd⟩
  · intro δ' hδ0 hδbd
    have h1e : 0 < (1 : ℝ) + ε := add_pos one_pos (div_pos hm_e hM_H)
    have h1e0 : (1 : ℝ) + ε ≠ 0 := ne_of_gt h1e
    have hs : 0 < ε - δ' * (1 + ε) := by
      have hmul : δ' * (1 + ε) < ε := (lt_div_iff₀ h1e).mp hδbd
      linarith
    have hs0 : ε - δ' * (1 + ε) ≠ 0 := ne_of_gt hs
    have hmeM : m_e / (m_e / (ε - δ' * (1 + ε))) = ε - δ' * (1 + ε) := by
      field_simp
    have hratioM : m_e / (ε - δ' * (1 + ε)) / M_H = ε / (ε - δ' * (1 + ε)) := by
      rw [div_eq_div_iff hMH0 hs0, div_mul_cancel₀ _ hs0]
      change m_e = (m_e / M_H) * M_H
      exact (div_mul_cancel₀ _ hMH0).symm
    refine ⟨m_e / (ε - δ' * (1 + ε)), div_pos hm_e hs, ?_, ?_, ?_, ?_⟩
    · rw [hmeM, div_eq_iff h1e0]
      ring
    · intro M' hM'0 hM'eq
      have hM'0' : M' ≠ 0 := ne_of_gt hM'0
      have hM0 : m_e / (ε - δ' * (1 + ε)) ≠ 0 := div_ne_zero hme0 hs0
      have e1 : m_e / M' = ε - δ' * (1 + ε) := by
        have h := (div_eq_iff h1e0).mp hM'eq
        linarith
      have e2 : m_e / M' = m_e / (m_e / (ε - δ' * (1 + ε))) := e1.trans hmeM.symm
      rw [div_eq_div_iff hM'0' hM0] at e2
      exact (mul_left_cancel₀ hme0 e2).symm
    · exact hratioM
    · rw [hratioM, one_lt_div hs]
      have hpos : 0 < δ' * (1 + ε) := mul_pos hδ0 h1e
      linarith

end PhyslibExt.Physics
