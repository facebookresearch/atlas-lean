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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-!
# Bohr's circular orbits of a one-electron atom

## i. Overview

Circular Coulomb orbits, angular-momentum quantization, binding energy, SI formulas,
and their identification with three-dimensional hydrogen-like Bohr levels.

## ii. Main results

- `PhyslibExt.Physics.bohr_circular_orbits` gives the circular-orbit energy relations,
  the unique quantized radius and speed, frequency and energy formulas, the binding-energy
  equivalence, SI substitutions, and the hydrogen-level bridge.

## iii. References

N. Bohr, "On the constitution of atoms and molecules", Philosophical Magazine,
Series 6, 26 (1913), 1–25, Part I, Section 1, pp. 3 and 5, Eqs. (2)–(3), and Section 3,
p. 15. https://doi.org/10.1080/14786441308634955
-/

namespace PhyslibExt.Physics

open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

/-- Bohr's circular Coulomb orbits about a fixed, infinitely heavy nucleus, with positive
electron mass `m`, reduced Planck constant `hbar`, coupling `k`, radius `r` and speed `v`.
The nonrelativistic circular-orbit condition is `m * v ^ 2 / r = k / r ^ 2`.
With `h = 2 * π * hbar`, orbital frequency `f = v / (2 * π * r)`, angular momentum
`L = m * v * r`, kinetic energy `T = m * v ^ 2 / 2`, potential energy `V = -k / r`, and
binding energy `W = -(T + V)`:

1. Every circular orbit satisfies `V = -2 * T` and `W = T > 0`.
2. For each positive principal quantum number `n`, `L = n * hbar` selects exactly one
   radius-speed pair, `rₙ = n ^ 2 * hbar ^ 2 / (m * k)` and `vₙ = k / (n * hbar)`.
   Its orbital frequency is `m * k ^ 2 / (2 * π * hbar ^ 3 * n ^ 3)` and its energy is
   `-R / n ^ 2`, where `R = m * k ^ 2 / (2 * hbar ^ 2)`.
3. On any circular orbit, `L = n * hbar` is equivalent to `W = n * h * f / 2`.
4. In SI units, substituting `k = Z * e ^ 2 / (4 * π * ε₀)` yields
   `rₙ = n ^ 2 * a₀ / Z` and `vₙ = Z * α * c / n`, with
   `a₀ = 4 * π * ε₀ * hbar ^ 2 / (m * e ^ 2)` and
   `α = e ^ 2 / (4 * π * ε₀ * hbar * c)`.
   Here `Z`, `ε₀` and `c` are positive and `e ≠ 0`, ensuring meaningful SI denominators.
   For a three-dimensional hydrogen-like atom with the same mass and coupling and
   `hbar = Constants.ℏ`, these energies are its Bohr levels. Physlib's zero-based index `j`
   corresponds to principal number `j.succPNat`; nuclear charge is already in `k`, as in
   `energyLevel_eq_hydrogenEnergy`.

Uniqueness concerns radius and speed, independently of orientation and phase. This is the
classical stationary-orbit model, with no radiation on a stationary orbit.

Source: N. Bohr, "On the constitution of atoms and molecules", Philosophical Magazine,
Series 6, 26 (1913), 1–25, Part I, Section 1, pp. 3 and 5, Eqs. (2)–(3), and Section 3,
p. 15. https://doi.org/10.1080/14786441308634955 -/
public theorem bohr_circular_orbits {m hbar k : ℝ}
    (hm : 0 < m) (hhbar : 0 < hbar) (hk : 0 < k) :
    let N : ℕ+ → ℝ := fun n => ((n : ℕ) : ℝ)
    let h : ℝ := 2 * Real.pi * hbar
    let circular : ℝ → ℝ → Prop := fun r v =>
      0 < r ∧ 0 < v ∧ m * v ^ 2 / r = k / r ^ 2
    let f : ℝ → ℝ → ℝ := fun r v => v / (2 * Real.pi * r)
    let L : ℝ → ℝ → ℝ := fun r v => m * v * r
    let T : ℝ → ℝ := fun v => m * v ^ 2 / 2
    let V : ℝ → ℝ := fun r => -k / r
    let W : ℝ → ℝ → ℝ := fun r v => -(T v + V r)
    let R : ℝ := m * k ^ 2 / (2 * hbar ^ 2)
    let rₙ : ℕ+ → ℝ := fun n => N n ^ 2 * hbar ^ 2 / (m * k)
    let vₙ : ℕ+ → ℝ := fun n => k / (N n * hbar)
    (∀ r v : ℝ, circular r v →
      V r = -2 * T v ∧ W r v = T v ∧ 0 < T v) ∧
    (∀ n : ℕ+,
      (∀ r v : ℝ, (circular r v ∧ L r v = N n * hbar) ↔
        (r = rₙ n ∧ v = vₙ n)) ∧
      f (rₙ n) (vₙ n) = m * k ^ 2 / (2 * Real.pi * hbar ^ 3 * N n ^ 3) ∧
      T (vₙ n) + V (rₙ n) = -R / N n ^ 2) ∧
    (∀ (n : ℕ+) (r v : ℝ), circular r v →
      (L r v = N n * hbar ↔ W r v = N n * h * f r v / 2)) ∧
    (∀ Z e ε₀ c : ℝ, 0 < Z → e ≠ 0 → 0 < ε₀ → 0 < c →
      k = Z * e ^ 2 / (4 * Real.pi * ε₀) →
      let a₀ : ℝ := 4 * Real.pi * ε₀ * hbar ^ 2 / (m * e ^ 2)
      let α : ℝ := e ^ 2 / (4 * Real.pi * ε₀ * hbar * c)
      ∀ n : ℕ+, rₙ n = N n ^ 2 * a₀ / Z ∧ vₙ n = Z * α * c / N n) ∧
    (∀ H : QuantumMechanics.HydrogenAtom 3, H.m = m → H.k = k →
      hbar = (Constants.ℏ : ℝ) → ∀ j : ℕ,
      T (vₙ j.succPNat) + V (rₙ j.succPNat) = H.energyLevel j ∧
      H.energyLevel j = hydrogenEnergy 1 R j.succPNat)
    := by
  dsimp only
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hhbar0 : hbar ≠ 0 := ne_of_gt hhbar
  have hk0 : k ≠ 0 := ne_of_gt hk
  have balance (r v : ℝ) (hr : 0 < r)
      (hc : m * v ^ 2 / r = k / r ^ 2) : m * v ^ 2 * r = k := by
    have hc' := (div_eq_div_iff (ne_of_gt hr) (pow_ne_zero 2 (ne_of_gt hr))).mp hc
    apply mul_right_cancel₀ (ne_of_gt hr)
    nlinarith only [hc']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r v ⟨hr, hv, hc⟩
    have hb := balance r v hr hc
    have hp : -k / r = -(m * v ^ 2) := by
      apply (div_eq_iff (ne_of_gt hr)).2
      nlinarith only [hb]
    rw [hp]
    refine ⟨by ring, by ring, ?_⟩
    exact div_pos (mul_pos hm (sq_pos_of_pos hv)) two_pos
  · intro n
    have hn : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have hn0 := ne_of_gt hn
    have hrn : 0 < ((n : ℕ) : ℝ) ^ 2 * hbar ^ 2 / (m * k) :=
      div_pos (mul_pos (sq_pos_of_pos hn) (sq_pos_of_pos hhbar)) (mul_pos hm hk)
    have hvn : 0 < k / (((n : ℕ) : ℝ) * hbar) := div_pos hk (mul_pos hn hhbar)
    refine ⟨?_, ?_, ?_⟩
    · intro r v
      constructor
      · rintro ⟨⟨hr, hv, hc⟩, hL⟩
        have hb := balance r v hr hc
        have hv' : v = k / (((n : ℕ) : ℝ) * hbar) := by
          apply (eq_div_iff (mul_ne_zero hn0 hhbar0)).2
          rw [← hL]
          nlinarith only [hb]
        have hr' : r = ((n : ℕ) : ℝ) ^ 2 * hbar ^ 2 / (m * k) := by
          apply (eq_div_iff (mul_ne_zero hm0 hk0)).2
          rw [hv'] at hL
          field_simp [hn0, hhbar0] at hL
          nlinarith only [hL]
        exact ⟨hr', hv'⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨hrn, hvn, ?_⟩, ?_⟩ <;>
          field_simp [hm0, hk0, hn0, hhbar0]
    · field_simp [hm0, hk0, hn0, hhbar0, Real.pi_ne_zero]
    · field_simp [hm0, hk0, hn0, hhbar0]
      ring
  · intro n r v ⟨hr, hv, hc⟩
    have hb := balance r v hr hc
    have hp : -k / r = -(m * v ^ 2) := by
      apply (div_eq_iff (ne_of_gt hr)).2
      nlinarith only [hb]
    have hw : -(m * v ^ 2 / 2 + -k / r) = m * v ^ 2 / 2 := by
      rw [hp]
      ring
    have hf : ((n : ℕ) : ℝ) * (2 * Real.pi * hbar) * (v / (2 * Real.pi * r)) / 2 =
        (((n : ℕ) : ℝ) * hbar) * v / (2 * r) := by
      field_simp [Real.pi_ne_zero, ne_of_gt hr]
    rw [hw, hf]
    constructor
    · intro hL
      rw [← hL]
      field_simp [ne_of_gt hr]
    · intro hW
      have hW' := (div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)
        (mul_ne_zero (by norm_num) (ne_of_gt hr))).mp hW
      apply mul_right_cancel₀ (ne_of_gt hv)
      nlinarith only [hW']
  · intro Z e ε₀ c hZ he hε₀ hc hkSI n
    have hn0 : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
    rw [hkSI]
    constructor <;>
      field_simp [hm0, hhbar0, hn0, he, ne_of_gt hZ, ne_of_gt hε₀,
        ne_of_gt hc, Real.pi_ne_zero]
  · intro H hHm hHk hconst j
    have hR : H.rydbergEnergy = m * k ^ 2 / (2 * hbar ^ 2) := by
      rw [H.rydbergEnergy_eq, hHm, hHk, ← hconst]
    have hE := energyLevel_eq_hydrogenEnergy H rfl j
    rw [hR] at hE
    refine ⟨?_, hE⟩
    rw [hE]
    dsimp [hydrogenEnergy]
    have hj0 : ((j.succPNat : ℕ) : ℝ) ≠ 0 := by exact_mod_cast j.succPNat.ne_zero
    field_simp [hm0, hk0, hhbar0, hj0]
    ring

end PhyslibExt.Physics
