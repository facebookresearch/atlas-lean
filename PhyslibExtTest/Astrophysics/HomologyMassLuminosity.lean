/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Astrophysics.HomologyMassLuminosity

/-!
# Tests for stellar homology mass–luminosity scaling

The density, pressure, and temperature ratios are checked at `x = 1 / 2` with
`M₁ = 2 * M₀`, `R₁ = 3 * R₀`, and `μ₁ = 5 * μ₀`. The interior luminosity ratio at
`x = 1 / 2` is checked to equal the surface ratio, without fixing any parameter ratios.
The surface mass–luminosity ratio and the main-sequence lifetime ratio use the surface
luminosities at `x = 1`, with `M₁ = 2 * M₀`, `μ₁ = 5 * μ₀`, and `κ₁ = 7 * κ₀`,
without fixing the radius ratio. The lifetime test also assumes `f > 0` and `q > 0`.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], Utrecht University lecture
notes (September 2011), Section 7.4, Eq. (7.20), Eqs. (7.23)–(7.24), and Eqs. (7.28)–(7.33);
MIT OpenCourseWare, [8.284 *Modern Astrophysics*][mit], Spring 2006, readings for sessions
14 (scaling laws) and 17 (stellar evolution).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter7-8.pdf
[mit]: https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/
-/

open Set Real

namespace MathlibExtTest.Physics.HomologyMassLuminosity

example (M R μ κ : Fin 2 → ℝ) (G ℛ a c : ℝ)
    (hM : ∀ i, 0 < M i) (hR : ∀ i, 0 < R i)
    (hμ : ∀ i, 0 < μ i) (hκ : ∀ i, 0 < κ i)
    (hG : 0 < G) (hℛ : 0 < ℛ) (ha : 0 < a) (hc : 0 < c)
    (r P ρ T l : Fin 2 → ℝ → ℝ)
    (hr_cont : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (hr_mono : ∀ i, StrictMonoOn (r i) (Icc 0 1))
    (hr_zero : ∀ i, r i 0 = 0) (hr_surface : ∀ i, r i 1 = R i)
    (hρ_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < ρ i x)
    (hT_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < T i x)
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 1))
    (hP_diff : ∀ i, ContDiffOn ℝ 1 (P i) (Ioo 0 1))
    (hP_surface : ∀ i, P i 1 = 0)
    (hMass : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (r i) (M i / (4 * π * r i x ^ 2 * ρ i x)) x)
    (hHydro : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (P i) (-G * M i ^ 2 * x / (4 * π * r i x ^ 4)) x)
    (hGas : ∀ i, ∀ x ∈ Ioo 0 1, P i x = ℛ * ρ i x * T i x / μ i)
    (hRadiative : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (fun y => T i y ^ 4)
        (-(3 * M i * κ i * l i x) / (16 * π ^ 2 * a * c * r i x ^ 4)) x)
    (hl_cont : ∀ i, ContinuousOn (l i) (Ioc 0 1))
    (hl_pos : ∀ i, ∀ x ∈ Ioc 0 1, 0 < l i x)
    (hHomology : ∀ x ∈ Ioc 0 1, r 1 x / r 0 x = R 1 / R 0)
    (hM2 : M 1 = 2 * M 0) (hR3 : R 1 = 3 * R 0) (hμ5 : μ 1 = 5 * μ 0) :
    ρ 1 (1 / 2) / ρ 0 (1 / 2) = 2 / 27 ∧
    P 1 (1 / 2) / P 0 (1 / 2) = 4 / 81 ∧
    T 1 (1 / 2) / T 0 (1 / 2) = 10 / 3 := by
  have hM0n : M 0 ≠ 0 := ne_of_gt (hM 0)
  have hR0n : R 0 ≠ 0 := ne_of_gt (hR 0)
  have hμ0n : μ 0 ≠ 0 := ne_of_gt (hμ 0)
  have eM : M 1 / M 0 = 2 := (div_eq_iff hM0n).mpr hM2
  have eR : R 1 / R 0 = 3 := (div_eq_iff hR0n).mpr hR3
  have eμ : μ 1 / μ 0 = 5 := (div_eq_iff hμ0n).mpr hμ5
  have hmain : (∀ x ∈ Ioo (0:ℝ) 1,
      ρ 1 x / ρ 0 x = (M 1 / M 0) * ((R 1 / R 0) ^ 3)⁻¹ ∧
      P 1 x / P 0 x = (M 1 / M 0) ^ 2 * ((R 1 / R 0) ^ 4)⁻¹ ∧
      T 1 x / T 0 x = (μ 1 / μ 0) * (M 1 / M 0) * (R 1 / R 0)⁻¹ ∧
      l 1 x / l 0 x = l 1 1 / l 0 1) ∧
      l 1 1 / l 0 1 = (μ 1 / μ 0) ^ 4 * (M 1 / M 0) ^ 3 * (κ 1 / κ 0)⁻¹ ∧
      (∀ f q : ℝ, 0 < f → 0 < q →
        (f * q * M 1 / l 1 1) / (f * q * M 0 / l 0 1)
          = (μ 0 / μ 1) ^ 4 * ((M 1 / M 0) ^ 2)⁻¹ * (κ 1 / κ 0)) :=
    MathlibExt.Physics.homology_mass_luminosity M R μ κ G ℛ a c hM hR hμ hκ
      hG hℛ ha hc r P ρ T l hr_cont hr_mono hr_zero hr_surface hρ_pos hT_pos
      hP_cont hP_diff hP_surface hMass hHydro hGas hRadiative hl_cont hl_pos
      hHomology
  obtain ⟨h_interior, -, -⟩ := hmain
  have hmem : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hρ, hP, hT, -⟩ := h_interior (1 / 2) hmem
  rw [eM, eR] at hρ
  rw [eM, eR] at hP
  rw [eμ, eM, eR] at hT
  have vρ : (2:ℝ) * ((3:ℝ) ^ 3)⁻¹ = 2 / 27 := by norm_num
  have vP : (2:ℝ) ^ 2 * ((3:ℝ) ^ 4)⁻¹ = 4 / 81 := by norm_num
  have vT : (5:ℝ) * 2 * (3:ℝ)⁻¹ = 10 / 3 := by norm_num
  rw [vρ] at hρ
  rw [vP] at hP
  rw [vT] at hT
  exact ⟨hρ, hP, hT⟩

example (M R μ κ : Fin 2 → ℝ) (G ℛ a c : ℝ)
    (hM : ∀ i, 0 < M i) (hR : ∀ i, 0 < R i)
    (hμ : ∀ i, 0 < μ i) (hκ : ∀ i, 0 < κ i)
    (hG : 0 < G) (hℛ : 0 < ℛ) (ha : 0 < a) (hc : 0 < c)
    (r P ρ T l : Fin 2 → ℝ → ℝ)
    (hr_cont : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (hr_mono : ∀ i, StrictMonoOn (r i) (Icc 0 1))
    (hr_zero : ∀ i, r i 0 = 0) (hr_surface : ∀ i, r i 1 = R i)
    (hρ_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < ρ i x)
    (hT_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < T i x)
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 1))
    (hP_diff : ∀ i, ContDiffOn ℝ 1 (P i) (Ioo 0 1))
    (hP_surface : ∀ i, P i 1 = 0)
    (hMass : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (r i) (M i / (4 * π * r i x ^ 2 * ρ i x)) x)
    (hHydro : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (P i) (-G * M i ^ 2 * x / (4 * π * r i x ^ 4)) x)
    (hGas : ∀ i, ∀ x ∈ Ioo 0 1, P i x = ℛ * ρ i x * T i x / μ i)
    (hRadiative : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (fun y => T i y ^ 4)
        (-(3 * M i * κ i * l i x) / (16 * π ^ 2 * a * c * r i x ^ 4)) x)
    (hl_cont : ∀ i, ContinuousOn (l i) (Ioc 0 1))
    (hl_pos : ∀ i, ∀ x ∈ Ioc 0 1, 0 < l i x)
    (hHomology : ∀ x ∈ Ioc 0 1, r 1 x / r 0 x = R 1 / R 0) :
    l 1 (1 / 2) / l 0 (1 / 2) = l 1 1 / l 0 1 := by
  have hmain : (∀ x ∈ Ioo (0:ℝ) 1,
      ρ 1 x / ρ 0 x = (M 1 / M 0) * ((R 1 / R 0) ^ 3)⁻¹ ∧
      P 1 x / P 0 x = (M 1 / M 0) ^ 2 * ((R 1 / R 0) ^ 4)⁻¹ ∧
      T 1 x / T 0 x = (μ 1 / μ 0) * (M 1 / M 0) * (R 1 / R 0)⁻¹ ∧
      l 1 x / l 0 x = l 1 1 / l 0 1) ∧
      l 1 1 / l 0 1 = (μ 1 / μ 0) ^ 4 * (M 1 / M 0) ^ 3 * (κ 1 / κ 0)⁻¹ ∧
      (∀ f q : ℝ, 0 < f → 0 < q →
        (f * q * M 1 / l 1 1) / (f * q * M 0 / l 0 1)
          = (μ 0 / μ 1) ^ 4 * ((M 1 / M 0) ^ 2)⁻¹ * (κ 1 / κ 0)) :=
    MathlibExt.Physics.homology_mass_luminosity M R μ κ G ℛ a c hM hR hμ hκ
      hG hℛ ha hc r P ρ T l hr_cont hr_mono hr_zero hr_surface hρ_pos hT_pos
      hP_cont hP_diff hP_surface hMass hHydro hGas hRadiative hl_cont hl_pos
      hHomology
  obtain ⟨h_interior, -, -⟩ := hmain
  have hmem : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨-, -, -, hl⟩ := h_interior (1 / 2) hmem
  exact hl

example (M R μ κ : Fin 2 → ℝ) (G ℛ a c : ℝ)
    (hM : ∀ i, 0 < M i) (hR : ∀ i, 0 < R i)
    (hμ : ∀ i, 0 < μ i) (hκ : ∀ i, 0 < κ i)
    (hG : 0 < G) (hℛ : 0 < ℛ) (ha : 0 < a) (hc : 0 < c)
    (r P ρ T l : Fin 2 → ℝ → ℝ)
    (hr_cont : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (hr_mono : ∀ i, StrictMonoOn (r i) (Icc 0 1))
    (hr_zero : ∀ i, r i 0 = 0) (hr_surface : ∀ i, r i 1 = R i)
    (hρ_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < ρ i x)
    (hT_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < T i x)
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 1))
    (hP_diff : ∀ i, ContDiffOn ℝ 1 (P i) (Ioo 0 1))
    (hP_surface : ∀ i, P i 1 = 0)
    (hMass : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (r i) (M i / (4 * π * r i x ^ 2 * ρ i x)) x)
    (hHydro : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (P i) (-G * M i ^ 2 * x / (4 * π * r i x ^ 4)) x)
    (hGas : ∀ i, ∀ x ∈ Ioo 0 1, P i x = ℛ * ρ i x * T i x / μ i)
    (hRadiative : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (fun y => T i y ^ 4)
        (-(3 * M i * κ i * l i x) / (16 * π ^ 2 * a * c * r i x ^ 4)) x)
    (hl_cont : ∀ i, ContinuousOn (l i) (Ioc 0 1))
    (hl_pos : ∀ i, ∀ x ∈ Ioc 0 1, 0 < l i x)
    (hHomology : ∀ x ∈ Ioc 0 1, r 1 x / r 0 x = R 1 / R 0)
    (hM2 : M 1 = 2 * M 0) (hμ5 : μ 1 = 5 * μ 0) (hκ7 : κ 1 = 7 * κ 0) :
    l 1 1 / l 0 1 = 5000 / 7 := by
  have hM0n : M 0 ≠ 0 := ne_of_gt (hM 0)
  have hμ0n : μ 0 ≠ 0 := ne_of_gt (hμ 0)
  have hκ0n : κ 0 ≠ 0 := ne_of_gt (hκ 0)
  have eM : M 1 / M 0 = 2 := (div_eq_iff hM0n).mpr hM2
  have eμ : μ 1 / μ 0 = 5 := (div_eq_iff hμ0n).mpr hμ5
  have eκ : κ 1 / κ 0 = 7 := (div_eq_iff hκ0n).mpr hκ7
  have hmain : (∀ x ∈ Ioo (0:ℝ) 1,
      ρ 1 x / ρ 0 x = (M 1 / M 0) * ((R 1 / R 0) ^ 3)⁻¹ ∧
      P 1 x / P 0 x = (M 1 / M 0) ^ 2 * ((R 1 / R 0) ^ 4)⁻¹ ∧
      T 1 x / T 0 x = (μ 1 / μ 0) * (M 1 / M 0) * (R 1 / R 0)⁻¹ ∧
      l 1 x / l 0 x = l 1 1 / l 0 1) ∧
      l 1 1 / l 0 1 = (μ 1 / μ 0) ^ 4 * (M 1 / M 0) ^ 3 * (κ 1 / κ 0)⁻¹ ∧
      (∀ f q : ℝ, 0 < f → 0 < q →
        (f * q * M 1 / l 1 1) / (f * q * M 0 / l 0 1)
          = (μ 0 / μ 1) ^ 4 * ((M 1 / M 0) ^ 2)⁻¹ * (κ 1 / κ 0)) :=
    MathlibExt.Physics.homology_mass_luminosity M R μ κ G ℛ a c hM hR hμ hκ
      hG hℛ ha hc r P ρ T l hr_cont hr_mono hr_zero hr_surface hρ_pos hT_pos
      hP_cont hP_diff hP_surface hMass hHydro hGas hRadiative hl_cont hl_pos
      hHomology
  obtain ⟨-, h_surface, -⟩ := hmain
  rw [eμ, eM, eκ] at h_surface
  have vL : (5:ℝ) ^ 4 * (2:ℝ) ^ 3 * (7:ℝ)⁻¹ = 5000 / 7 := by norm_num
  rw [vL] at h_surface
  exact h_surface

example (M R μ κ : Fin 2 → ℝ) (G ℛ a c : ℝ)
    (hM : ∀ i, 0 < M i) (hR : ∀ i, 0 < R i)
    (hμ : ∀ i, 0 < μ i) (hκ : ∀ i, 0 < κ i)
    (hG : 0 < G) (hℛ : 0 < ℛ) (ha : 0 < a) (hc : 0 < c)
    (r P ρ T l : Fin 2 → ℝ → ℝ)
    (hr_cont : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (hr_mono : ∀ i, StrictMonoOn (r i) (Icc 0 1))
    (hr_zero : ∀ i, r i 0 = 0) (hr_surface : ∀ i, r i 1 = R i)
    (hρ_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < ρ i x)
    (hT_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < T i x)
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 1))
    (hP_diff : ∀ i, ContDiffOn ℝ 1 (P i) (Ioo 0 1))
    (hP_surface : ∀ i, P i 1 = 0)
    (hMass : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (r i) (M i / (4 * π * r i x ^ 2 * ρ i x)) x)
    (hHydro : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (P i) (-G * M i ^ 2 * x / (4 * π * r i x ^ 4)) x)
    (hGas : ∀ i, ∀ x ∈ Ioo 0 1, P i x = ℛ * ρ i x * T i x / μ i)
    (hRadiative : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (fun y => T i y ^ 4)
        (-(3 * M i * κ i * l i x) / (16 * π ^ 2 * a * c * r i x ^ 4)) x)
    (hl_cont : ∀ i, ContinuousOn (l i) (Ioc 0 1))
    (hl_pos : ∀ i, ∀ x ∈ Ioc 0 1, 0 < l i x)
    (hHomology : ∀ x ∈ Ioc 0 1, r 1 x / r 0 x = R 1 / R 0)
    (hM2 : M 1 = 2 * M 0) (hμ5 : μ 1 = 5 * μ 0) (hκ7 : κ 1 = 7 * κ 0)
    (f q : ℝ) (hf : 0 < f) (hq : 0 < q) :
    (f * q * M 1 / l 1 1) / (f * q * M 0 / l 0 1) = 7 / 2500 := by
  have hM0n : M 0 ≠ 0 := ne_of_gt (hM 0)
  have hμ0n : μ 0 ≠ 0 := ne_of_gt (hμ 0)
  have hκ0n : κ 0 ≠ 0 := ne_of_gt (hκ 0)
  have eM : M 1 / M 0 = 2 := (div_eq_iff hM0n).mpr hM2
  have eκ : κ 1 / κ 0 = 7 := (div_eq_iff hκ0n).mpr hκ7
  have eμ0 : μ 0 / μ 1 = 1 / 5 := by
    rw [hμ5]
    field_simp
  have eM2 : (M 1 / M 0) ^ 2 = 4 := by
    rw [eM]
    norm_num
  have hmain : (∀ x ∈ Ioo (0:ℝ) 1,
      ρ 1 x / ρ 0 x = (M 1 / M 0) * ((R 1 / R 0) ^ 3)⁻¹ ∧
      P 1 x / P 0 x = (M 1 / M 0) ^ 2 * ((R 1 / R 0) ^ 4)⁻¹ ∧
      T 1 x / T 0 x = (μ 1 / μ 0) * (M 1 / M 0) * (R 1 / R 0)⁻¹ ∧
      l 1 x / l 0 x = l 1 1 / l 0 1) ∧
      l 1 1 / l 0 1 = (μ 1 / μ 0) ^ 4 * (M 1 / M 0) ^ 3 * (κ 1 / κ 0)⁻¹ ∧
      (∀ f q : ℝ, 0 < f → 0 < q →
        (f * q * M 1 / l 1 1) / (f * q * M 0 / l 0 1)
          = (μ 0 / μ 1) ^ 4 * ((M 1 / M 0) ^ 2)⁻¹ * (κ 1 / κ 0)) :=
    MathlibExt.Physics.homology_mass_luminosity M R μ κ G ℛ a c hM hR hμ hκ
      hG hℛ ha hc r P ρ T l hr_cont hr_mono hr_zero hr_surface hρ_pos hT_pos
      hP_cont hP_diff hP_surface hMass hHydro hGas hRadiative hl_cont hl_pos
      hHomology
  obtain ⟨-, -, h_life⟩ := hmain
  have hτ := h_life f q hf hq
  rw [eμ0, eM2, eκ] at hτ
  have vτ : (1 / 5 : ℝ) ^ 4 * (4:ℝ)⁻¹ * 7 = 7 / 2500 := by norm_num
  rw [vτ] at hτ
  exact hτ

end MathlibExtTest.Physics.HomologyMassLuminosity
