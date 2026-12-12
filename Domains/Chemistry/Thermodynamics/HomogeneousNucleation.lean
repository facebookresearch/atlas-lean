/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous nucleation barrier

The spherical capillarity free energy $W(r) = \frac{4}{3}\pi r^3 \Delta G_v + 4\pi r^2 \gamma$ of a
nucleus of radius $r \ge 0$, with $\Delta G_v < 0$ and $\gamma > 0$
(`WantedExt.Chemistry.sphericalCapillarityFreeEnergy`), rises on $[0, r^*]$ and falls on
$[r^*, \infty)$, where $r^* = -2\gamma/\Delta G_v$, and its unique maximum is
$W^* = 16\pi\gamma^3/(3\Delta G_v^2)$
(`Domains.Chemistry.Thermodynamics.HomogeneousNucleation.critical_radius_and_barrier`).

## Main results

* `WantedExt.Chemistry.sphericalCapillarityFreeEnergy`: the function $W$ on $[0, \infty)$, with
  its defining equation and $W(0) = 0$.
* `Domains.Chemistry.Thermodynamics.HomogeneousNucleation.critical_radius_and_barrier`: the
  derivative of $W$ and its sign, the strict monotonicity of $W$ on both sides of $r^*$, the
  unique maximum at $r^*$ and the barrier $W^*$.

## Implementation notes

* `sphericalCapillarityFreeEnergy` keeps the name and the statement of the placeholder it
  realizes, so that its page keeps its link; the new theorem is in this module's own namespace.
  The definition lives here, beside the theorem, because a proved library cannot import
  `WantedExt`.
* The theorem uses only the defining equation of `W`. With $a = -\Delta G_v > 0$ and
  $r^* = 2\gamma/a$, the identity
  $W(r^*) - W(r) = \frac{2\pi a}{3} (r - r^*)^2 (2r + r^*)$ gives the unique maximum.
* The derivative is stated for $r \mapsto W(r)$ extended to real arguments through
  `Real.toNNReal`, within $[0, \infty)$, so that it is one-sided at $r = 0$.

## References

* University of Cambridge DoITPoMS, *Avoidance of Crystallization in Biological Systems*,
  "Nucleation and crystallization", https://www.doitpoms.ac.uk/tlplib/biocrystal/nucleation.php.
-/

@[expose] public section

namespace WantedExt.Chemistry

open scoped NNReal

/-- The spherical capillarity free energy of a nucleus of radius `r ≥ 0` is
`W r = (4 / 3) * π * r ^ 3 * ΔGv + 4 * π * r ^ 2 * γ`, where the constant bulk
free-energy change per unit volume satisfies `ΔGv < 0` and the constant isotropic
interfacial free energy per unit area satisfies `γ > 0`. The radius zero represents
no nucleus, with `W 0 = 0`.

The model assumes a homogeneous host at fixed temperature and pressure, with no
strain-energy or compositional-depletion correction. Homogeneity excludes foreign
surfaces, impurities, and other preferred nucleation sites; isotropy means that `γ`
is independent of interface orientation. All numerical values use consistent units:
`r` is a length, `ΔGv` is energy per volume, `γ` is energy per area, and `W r` is energy.

The hypotheses `ΔGv < 0` and `γ > 0` are the setting of the model; the formula does not use them.

Source: introduced here, for the work of forming a spherical nucleus of University of Cambridge
DoITPoMS, *Avoidance of Crystallization in Biological Systems*, "Nucleation and crystallization",
https://www.doitpoms.ac.uk/tlplib/biocrystal/nucleation.php, which is stated there as a displayed
formula for a spherical ice nucleus of radius `r` in pure water, with `γ` positive and with `ΔGv`
negative below the melting temperature of ice. -/
noncomputable def sphericalCapillarityFreeEnergy (ΔGv γ : ℝ)
    (_hΔGv : ΔGv < 0) (_hγ : 0 < γ) :
    { W : ℝ≥0 → ℝ //
      (∀ r : ℝ≥0, W r = (4 / 3) * Real.pi * (r : ℝ) ^ 3 * ΔGv +
        4 * Real.pi * (r : ℝ) ^ 2 * γ) ∧ W 0 = 0 } :=
  ⟨fun r => (4 / 3) * Real.pi * (r : ℝ) ^ 3 * ΔGv + 4 * Real.pi * (r : ℝ) ^ 2 * γ,
    fun _ => rfl, by simp⟩

end WantedExt.Chemistry

namespace Domains.Chemistry.Thermodynamics.HomogeneousNucleation

open scoped NNReal
open WantedExt.Chemistry

/-- **Critical nucleus radius and homogeneous nucleation barrier.** Let $\Delta G_v < 0$ be a
constant bulk free-energy change per unit volume and $\gamma > 0$ a constant isotropic interfacial
free energy per unit area, and let $W(r) = \frac{4}{3}\pi r^3 \Delta G_v + 4\pi r^2 \gamma$, for
$r \ge 0$, be the spherical capillarity free energy of a nucleus of radius $r$. Let
$r^* = -2\gamma/\Delta G_v$. Then $r^* > 0$. On $[0, \infty)$ the function $W$ has derivative
$W'(r) = 4\pi r (r \Delta G_v + 2\gamma)$ at every $r \ge 0$, one-sided at $r = 0$; this
derivative is positive for $0 < r < r^*$ and negative for $r > r^*$. The function $W$ is strictly
increasing on $[0, r^*]$ and strictly decreasing on $[r^*, \infty)$. It attains its unique maximum
on $[0, \infty)$ at $r^*$: $W(r) < W(r^*)$ for every $r \ge 0$ with $r \ne r^*$. The maximum value
is $W^* = W(r^*) = 16\pi\gamma^3/(3\Delta G_v^2)$, and $W^* > 0$. It is an energy barrier, not a
nucleation rate.

Source: derived here, for the critical radius and the work for nucleation of University of
Cambridge DoITPoMS, *Avoidance of Crystallization in Biological Systems*, "Nucleation and
crystallization", https://www.doitpoms.ac.uk/tlplib/biocrystal/nucleation.php, which are stated
there for a spherical ice nucleus in pure water as the radius where $dW/dr = 0$ and the value of
$W$ there, written with $\sigma$ for $\gamma$: $r^* = -2\sigma/\Delta G_v$ and
$W^* = (16\pi/3)\,\sigma^3/\Delta G_v^2$. The source describes in words that nuclei smaller than
$r^*$ lower their free energy by shrinking and larger ones by growing. The derivative, the strict
monotonicity, the uniqueness of the maximum and the positivity of $W^*$ are derived here. -/
theorem critical_radius_and_barrier (ΔGv γ : ℝ) (hΔGv : ΔGv < 0) (hγ : 0 < γ) :
    let W := (sphericalCapillarityFreeEnergy ΔGv γ hΔGv hγ).1
    let rStar := (-2 * γ / ΔGv).toNNReal
    0 < rStar ∧ (rStar : ℝ) = -2 * γ / ΔGv ∧
      (∀ r : ℝ, 0 ≤ r → HasDerivWithinAt (fun x : ℝ => W x.toNNReal)
        (4 * Real.pi * r * (r * ΔGv + 2 * γ)) (Set.Ici 0) r) ∧
      (∀ r : ℝ, 0 < r → r < rStar → 0 < 4 * Real.pi * r * (r * ΔGv + 2 * γ)) ∧
      (∀ r : ℝ, (rStar : ℝ) < r → 4 * Real.pi * r * (r * ΔGv + 2 * γ) < 0) ∧
      StrictMonoOn W (Set.Iic rStar) ∧ StrictAntiOn W (Set.Ici rStar) ∧
      (∀ r : ℝ≥0, r ≠ rStar → W r < W rStar) ∧
      W rStar = 16 * Real.pi * γ ^ 3 / (3 * ΔGv ^ 2) ∧ 0 < W rStar := by
  intro W rStar
  have hW : ∀ r : ℝ≥0, W r = (4 / 3) * Real.pi * (r : ℝ) ^ 3 * ΔGv +
      4 * Real.pi * (r : ℝ) ^ 2 * γ := (sphericalCapillarityFreeEnergy ΔGv γ hΔGv hγ).2.1
  have hpi := Real.pi_pos
  set a := -ΔGv with ha_def
  have ha : 0 < a := by linarith
  have hpos : 0 < -2 * γ / ΔGv := div_pos_of_neg_of_neg (by linarith) hΔGv
  have hrS : (rStar : ℝ) = -2 * γ / ΔGv := Real.coe_toNNReal _ hpos.le
  set s : ℝ := (rStar : ℝ) with hs_def
  have hs : 0 < s := by rw [hrS]; exact hpos
  -- `γ = a s / 2`.
  have hγs : γ = a * s / 2 := by
    have hne : ΔGv ≠ 0 := hΔGv.ne
    rw [hrS, ha_def]
    field_simp
  -- `W r = (2 π a / 3) r² (3 s - 2 r)`.
  have hWs : ∀ r : ℝ≥0, W r = 2 * Real.pi * a / 3 * (r : ℝ) ^ 2 * (3 * s - 2 * (r : ℝ)) := by
    intro r
    rw [hW r, hγs, ha_def]
    ring
  -- The difference of two values.
  have hdiff : ∀ x y : ℝ≥0, W y - W x = 2 * Real.pi * a / 3 * ((y : ℝ) - x) *
      (3 * s * ((x : ℝ) + y) - 2 * ((x : ℝ) ^ 2 + x * y + (y : ℝ) ^ 2)) := by
    intro x y
    rw [hWs x, hWs y]
    ring
  have hc : 0 < 2 * Real.pi * a / 3 := by positivity
  refine ⟨Real.toNNReal_pos.mpr hpos, hrS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The derivative of the cubic, transferred to `W ∘ Real.toNNReal` on `[0, ∞)`.
    intro r _hr
    have hp : HasDerivAt (fun x : ℝ => (4 / 3) * Real.pi * x ^ 3 * ΔGv +
        4 * Real.pi * x ^ 2 * γ) (4 * Real.pi * r * (r * ΔGv + 2 * γ)) r := by
      have h1 := ((hasDerivAt_pow 3 r).const_mul ((4 / 3) * Real.pi)).mul_const ΔGv
      have h2 := ((hasDerivAt_pow 2 r).const_mul (4 * Real.pi)).mul_const γ
      convert h1.add h2 using 1
      rw [show (3 - 1 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl]
      push_cast
      ring
    refine hp.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) _hr
    rw [hW, Real.coe_toNNReal _ hx]
  · intro r hr hrs
    have : 0 < r * ΔGv + 2 * γ := by
      rw [hγs, ha_def]
      nlinarith
    positivity
  · intro r hr
    have hr0 : 0 < r := hs.trans hr
    have : r * ΔGv + 2 * γ < 0 := by
      rw [hγs, ha_def]
      nlinarith
    have h4 : 0 < 4 * Real.pi * r := by positivity
    nlinarith
  · intro x hx y hy hxy
    have hx' : (x : ℝ) ≤ s := hx
    have hy' : (y : ℝ) ≤ s := hy
    have hxy' : (x : ℝ) < y := hxy
    have hx0 : (0 : ℝ) ≤ x := x.2
    have hfac : 0 < 3 * s * ((x : ℝ) + y) - 2 * ((x : ℝ) ^ 2 + x * y + (y : ℝ) ^ 2) := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx'), mul_nonneg hx0 (sub_nonneg.mpr hy'),
        mul_nonneg (hx0.trans hxy'.le) (sub_nonneg.mpr hy'), mul_pos hs (sub_pos.mpr hxy')]
    have := hdiff x y
    have hpos' : 0 < W y - W x := by
      rw [this]
      exact mul_pos (mul_pos hc (sub_pos.mpr hxy')) hfac
    linarith
  · intro x hx y hy hxy
    have hx' : s ≤ (x : ℝ) := hx
    have hy' : s ≤ (y : ℝ) := hy
    have hxy' : (x : ℝ) < y := hxy
    have hfac : 3 * s * ((x : ℝ) + y) - 2 * ((x : ℝ) ^ 2 + x * y + (y : ℝ) ^ 2) < 0 := by
      nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hx'), mul_nonneg (hs.le.trans hx')
        (sub_nonneg.mpr hx'), mul_pos (hs.trans_le hx') (sub_pos.mpr hxy'),
        mul_nonneg (hs.le.trans hy') (sub_nonneg.mpr hy')]
    have := hdiff x y
    have hneg : W y - W x < 0 := by
      rw [this]
      exact mul_neg_of_pos_of_neg (mul_pos hc (sub_pos.mpr hxy')) hfac
    linarith
  · intro r hr
    have hr' : (r : ℝ) ≠ s := fun h => hr (NNReal.coe_injective h)
    have hr0 : (0 : ℝ) ≤ r := r.2
    have hid : W rStar - W r = 2 * Real.pi * a / 3 * ((r : ℝ) - s) ^ 2 * (2 * (r : ℝ) + s) := by
      rw [hWs, hWs]
      ring
    have hsq : 0 < ((r : ℝ) - s) ^ 2 := by
      have : (r : ℝ) - s ≠ 0 := sub_ne_zero.mpr hr'
      positivity
    have : 0 < W rStar - W r := by
      rw [hid]
      have : 0 < 2 * (r : ℝ) + s := by linarith
      positivity
    linarith
  · have hne : ΔGv ≠ 0 := hΔGv.ne
    rw [hW, show ((rStar : ℝ≥0) : ℝ) = -2 * γ / ΔGv from hrS]
    field_simp
    ring
  · rw [hWs, ← hs_def]
    have : (3 : ℝ) * s - 2 * s = s := by ring
    rw [this]
    positivity

end Domains.Chemistry.Thermodynamics.HomogeneousNucleation
