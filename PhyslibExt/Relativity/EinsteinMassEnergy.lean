/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Basic
public import Physlib.Relativity.SpeedOfLight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Einstein's radiation argument for mass loss

The two-frame energy argument and its rigorous small-speed mass-loss inference.

## i. Overview

Einstein's September 1905 note considers equal, opposite light pulses emitted by a body
that remains at rest. Their transformed energies sum to `L * LorentzGroup.γ (v / c)`.
Energy conservation in both frames and a common additive energy offset imply the kinetic
energy loss. Rationalization proves its quadratic coefficient at zero speed.

The Newtonian limits `Kᵢ(v) / v² → mᵢ / 2` are explicit physical hypotheses, as are
energy conservation and the identification of frame-energy differences with kinetic energy
up to the same constant. No energy is defined by a mass-energy formula. The plane-wave
transformation is the input recalled from the June 1905 paper. This module does not derive
that input from electrodynamics, or prove the note's extension to nonradiative processes.
It does not cover the modern three-dimensional energy-momentum formulas or higher-order series.

## ii. Key results

* `opposite_pulses_sum`: cancellation of the emission angle
* `kinetic_energy_loss`: subtraction of the two energy balances and common offsets
* `lorentz_quadratic_limit`: the exact punctured, two-sided quadratic coefficient
* `mass_loss_of_conservation`: mass loss from two-frame conservation and Newtonian limits

## iii. Table of contents

* A. Equal opposite pulses and conservation
* B. The quadratic coefficient
* C. Mass loss from Newtonian kinetic-energy limits

## iv. References

* A. Einstein, *Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?*,
  Annalen der Physik 18 (1905), 639–641, DOI: 10.1002/andp.19053231314.
  English translation: [Does the Inertia of a Body Depend upon its Energy-Content?]
  (https://www.fourmilab.ch/etexts/einstein/E_mc2/www/), equations 1–6 and the italic conclusion.
-/

public section

open Filter Topology

namespace EinsteinMassEnergy

/-! ## A. Equal opposite pulses and conservation -/

/-- The opposite cosine terms in two transformed equal pulses cancel (equation 2).
This algebraic identity also holds for the totalized expression outside the physical domain;
its radiation interpretation uses `c > 0` and `|v| < c`. -/
lemma opposite_pulses_sum (L v c φ : ℝ) :
    L / 2 * LorentzGroup.γ (v / c) * (1 - v * Real.cos φ / c) +
      L / 2 * LorentzGroup.γ (v / c) * (1 + v * Real.cos φ / c) =
        L * LorentzGroup.γ (v / c) := by
  ring

/-- Subtracting the rest-frame and moving-frame conservation laws gives equation 3. -/
lemma frame_energy_difference (E₀ E₁ H₀ H₁ L g : ℝ)
    (hE : E₀ = E₁ + L) (hH : H₀ = H₁ + L * g) :
    (H₀ - E₀) - (H₁ - E₁) = L * (g - 1) := by
  rw [hE, hH]
  ring

/-- The common additive offset before and after emission cancels, giving equation 5.
Conservation and the interpretation of `H - E` are physical hypotheses. The real-valued
identity is algebraic; its physical interpretation requires `c > 0` and `|v| < c`. -/
theorem kinetic_energy_loss (E₀ E₁ H₀ H₁ K₀ K₁ C L v c : ℝ)
    (hE : E₀ = E₁ + L) (hH : H₀ = H₁ + L * LorentzGroup.γ (v / c))
    (hK₀ : H₀ - E₀ = K₀ + C) (hK₁ : H₁ - E₁ = K₁ + C) :
    K₀ - K₁ = L * (LorentzGroup.γ (v / c) - 1) := by
  have h := frame_energy_difference E₀ E₁ H₀ H₁ L (LorentzGroup.γ (v / c)) hE hH
  rw [hK₀, hK₁] at h
  linarith

/-- Equation 5 starting from the two individual transformed pulse energies in equation 2.
This real-valued identity is algebraic; its physical interpretation requires
`c > 0` and `|v| < c`. -/
lemma kinetic_energy_loss_of_pulses (E₀ E₁ H₀ H₁ K₀ K₁ C L v c φ : ℝ)
    (hE : E₀ = E₁ + L)
    (hH : H₀ = H₁ + (L / 2 * LorentzGroup.γ (v / c) * (1 - v * Real.cos φ / c) +
      L / 2 * LorentzGroup.γ (v / c) * (1 + v * Real.cos φ / c)))
    (hK₀ : H₀ - E₀ = K₀ + C) (hK₁ : H₁ - E₁ = K₁ + C) :
    K₀ - K₁ = L * (LorentzGroup.γ (v / c) - 1) := by
  rw [opposite_pulses_sum] at hH
  exact kinetic_energy_loss E₀ E₁ H₀ H₁ K₀ K₁ C L v c hE hH hK₀ hK₁

/-! ## B. The quadratic coefficient -/

/-- Rationalizing the quadratic quotient removes its apparent singularity at zero.
Only nonzero subluminal speeds are used in this identity. -/
lemma lorentz_quotient_eq (c v : ℝ) (hc : 0 < c) (hv : v ≠ 0) (hvc : |v| < c) :
    (LorentzGroup.γ (v / c) - 1) / v ^ 2 =
      1 / (c ^ 2 * Real.sqrt (1 - (v / c) ^ 2) *
        (1 + Real.sqrt (1 - (v / c) ^ 2))) := by
  have hb : |v / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]
    exact hvc
  have hr : 0 < 1 - (v / c) ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one (v / c)).mpr hb)
  have hs : 0 < Real.sqrt (1 - (v / c) ^ 2) := Real.sqrt_pos.mpr hr
  have hsq := Real.sq_sqrt (le_of_lt hr)
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hs0 : Real.sqrt (1 - (v / c) ^ 2) ≠ 0 := ne_of_gt hs
  have hs1 : 1 + Real.sqrt (1 - (v / c) ^ 2) ≠ 0 := by positivity
  rw [LorentzGroup.γ]
  generalize hroot : Real.sqrt (1 - (v / c) ^ 2) = s at hs hs0 hs1 hsq ⊢
  field_simp
  field_simp at hsq
  nlinarith

/-- The rigorous quadratic coefficient used in equation 6. The limit is two-sided and
punctured at zero; it agrees with the source's subluminal expression in a neighborhood of zero. -/
lemma lorentz_quadratic_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun v : ℝ => (LorentzGroup.γ (v / c) - 1) / v ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / (2 * c ^ 2))) := by
  have hcont : ContinuousAt (fun v : ℝ =>
      1 / (c ^ 2 * Real.sqrt (1 - (v / c) ^ 2) *
        (1 + Real.sqrt (1 - (v / c) ^ 2)))) 0 := by
    apply ContinuousAt.div continuousAt_const
    · fun_prop
    · simp only [zero_div, zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, mul_one]
      positivity
  have ht : Tendsto (fun v : ℝ => |v|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ v : ℝ in 𝓝[≠] 0, v ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    simpa using hv
  have hlim : Tendsto (fun v : ℝ =>
      1 / (c ^ 2 * Real.sqrt (1 - (v / c) ^ 2) *
        (1 + Real.sqrt (1 - (v / c) ^ 2)))) (𝓝[≠] 0) (𝓝 (1 / (2 * c ^ 2))) := by
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp
    ring
  apply hlim.congr'
  filter_upwards [ht.eventually (eventually_lt_nhds hc), hn] with v hv hn
  exact (lorentz_quotient_eq c v hc hn hv).symm

/-! ## C. Mass loss from Newtonian kinetic-energy limits -/

/-- Einstein's mass-loss inference from equation 5 and the two Newtonian quadratic limits.
The limits identifying each state's inertial mass are physical hypotheses, not definitions.
The kinetic-energy identity need only hold at sufficiently small nonzero speeds. -/
theorem mass_loss (c L m₀ m₁ : ℝ) (K₀ K₁ : ℝ → ℝ) (hc : 0 < c)
    (hK : ∀ᶠ v : ℝ in 𝓝[≠] 0,
      K₀ v - K₁ v = L * (LorentzGroup.γ (v / c) - 1))
    (h₀ : Tendsto (fun v : ℝ => K₀ v / v ^ 2) (𝓝[≠] 0) (𝓝 (m₀ / 2)))
    (h₁ : Tendsto (fun v : ℝ => K₁ v / v ^ 2) (𝓝[≠] 0) (𝓝 (m₁ / 2))) :
    m₀ - m₁ = L / c ^ 2 := by
  have hdiff : Tendsto (fun v : ℝ => (K₀ v - K₁ v) / v ^ 2)
      (𝓝[≠] 0) (𝓝 (m₀ / 2 - m₁ / 2)) := by
    simpa only [sub_div] using h₀.sub h₁
  have hrad : Tendsto (fun v : ℝ => (K₀ v - K₁ v) / v ^ 2)
      (𝓝[≠] 0) (𝓝 (L * (1 / (2 * c ^ 2)))) := by
    apply ((lorentz_quadratic_limit c hc).const_mul L).congr'
    filter_upwards [hK] with v hv
    rw [hv]
    ring
  have h := tendsto_nhds_unique hdiff hrad
  calc
    m₀ - m₁ = 2 * (m₀ / 2 - m₁ / 2) := by ring
    _ = 2 * (L * (1 / (2 * c ^ 2))) := by rw [h]
    _ = L / c ^ 2 := by ring

/-- The central September 1905 argument: equal opposite light pulses, conservation in
both frames, the same offset before/after, and Newtonian kinetic-energy limits imply
`m₀ - m₁ = L / c²`. The plane-wave transformation is supplied by `hH`.
All moving-frame hypotheses are restricted to subluminal speeds, of either sign. -/
theorem mass_loss_of_conservation (c : SpeedOfLight) (L φ E₀ E₁ m₀ m₁ : ℝ)
    (H₀ H₁ K₀ K₁ C : ℝ → ℝ) (hE : E₀ = E₁ + L)
    (hH : ∀ v : ℝ, |v| < c →
      H₀ v = H₁ v + (L / 2 * LorentzGroup.γ (v / (c : ℝ)) * (1 - v * Real.cos φ / (c : ℝ)) +
        L / 2 * LorentzGroup.γ (v / (c : ℝ)) * (1 + v * Real.cos φ / (c : ℝ))))
    (hC₀ : ∀ v : ℝ, |v| < c → H₀ v - E₀ = K₀ v + C v)
    (hC₁ : ∀ v : ℝ, |v| < c → H₁ v - E₁ = K₁ v + C v)
    (h₀ : Tendsto (fun v : ℝ => K₀ v / v ^ 2) (𝓝[≠] 0) (𝓝 (m₀ / 2)))
    (h₁ : Tendsto (fun v : ℝ => K₁ v / v ^ 2) (𝓝[≠] 0) (𝓝 (m₁ / 2))) :
    m₀ - m₁ = L / (c : ℝ) ^ 2 := by
  apply mass_loss c L m₀ m₁ K₀ K₁ c.val_pos ?_ h₀ h₁
  have ht : Tendsto (fun v : ℝ => |v|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (eventually_lt_nhds c.val_pos)] with v hv
  exact kinetic_energy_loss_of_pulses E₀ E₁ (H₀ v) (H₁ v) (K₀ v) (K₁ v) (C v)
    L v c φ hE (hH v hv) (hC₀ v hv) (hC₁ v hv)

end EinsteinMassEnergy
