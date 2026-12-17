/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.SphericalMassDistribution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Flat rotation curves and the singular isothermal sphere -/

open Filter MeasureTheory Real Set
open scoped Topology

namespace Domains.Physics

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Fix positive `G` and `v₀`. The spherical density `ρ` is measurable and nonnegative on
`[0, ∞)`, bounded on compact subintervals of `(0, ∞)`, and `ρ(s) min(s², 1)` is integrable on
`[0, ∞)`. Values at negative radii play no role. Write `M(r) = 4π ∫₀ʳ ρ(s) s² ds` and measure
circular speed as `√(r ‖g‖)` in the Newtonian field at distance `r` along the first axis.

On `(0, R)` the following are equivalent: the speed is everywhere `v₀`, the enclosed mass is
`v₀² r / G` at every radius, and the density is `v₀² / (4π G r²)` Lebesgue-almost everywhere.
The mass reconstruction `M(r) = v_c(r)² r / G` uses spherical symmetry, not flatness.
For `R = ∞` the inverse-square law takes the singular isothermal form `σ² / (2π G r²)`
almost everywhere, with dispersion parameter `σ = v₀ / √2`, and `M(r)` tends to infinity.
The assumption `_hR` restricts to nonempty radial ranges; the equivalences also hold on an
empty range.

Source: J. Bovy, *Dynamics and Astrophysics of Galaxies* (Princeton University Press, 2026),
[§2.4.5](https://galaxiesbook.org/chapters/I-01.-Gravitation_4-Examples-of-spherical-potentials.html)
for power-law mass and speed, and
[§5.6.2](https://galaxiesbook.org/chapters/I-04.-Equilibria-of-Collisionless-Stellar-Systems_6-Spherical-distribution-functions.html)
for the dispersion convention. The interval equivalences with an almost-everywhere density,
the reconstruction and the mass limit are derived here. -/
public theorem flatRotationCurve {G v₀ : ℝ} (hG : 0 < G) (hv : 0 < v₀)
    (R : WithTop ℝ) (_hR : 0 < R) (ρ : ℝ → ℝ)
    (hρmeas : Measurable (fun s : Ici (0 : ℝ) => ρ s))
    (hρnonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ ρ s)
    (hρbounded : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (ρ '' Icc a b))
    (hρintegrable : IntegrableOn (fun s => ρ s * min (s ^ 2) 1) (Ici (0 : ℝ))) :
    let I := {r : ℝ | 0 < r ∧ (r : WithTop ℝ) < R}
    let M (r : ℝ) := 4 * π * ∫ s in (0 : ℝ)..r, ρ s * s ^ 2
    let g (x : V) := (-G) • ∫ y : V, (ρ ‖y‖ / ‖x - y‖ ^ 3) • (x - y)
    let v_c (r : ℝ) := √(r * ‖g (EuclideanSpace.single 0 r)‖)
    let flat := ∀ r ∈ I, v_c r = v₀
    let linear := ∀ r ∈ I, M r = v₀ ^ 2 * r / G
    let inverseSquare := ∀ᵐ r ∂volume.restrict I, ρ r = v₀ ^ 2 / (4 * π * G * r ^ 2)
    (flat ↔ linear) ∧ (linear ↔ inverseSquare) ∧
      (∀ r ∈ I, M r = v_c r ^ 2 * r / G) ∧
      (R = ⊤ → inverseSquare →
        let σ := v₀ / √2
        (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ρ r = σ ^ 2 / (2 * π * G * r ^ 2)) ∧
        Tendsto M atTop atTop) := by
  intro I M g v_c flat linear inverseSquare
  obtain ⟨hmass, hfield⟩ := WantedExt.Physics.sphericalMassDistribution_field_circularVelocity
    hG ρ hρmeas hρnonneg hρbounded hρintegrable
  have hrec (r : ℝ) (hr : r ∈ I) : M r = v_c r ^ 2 * r / G := by
    have hr₀ : 0 < r := hr.1
    let x : V := EuclideanSpace.single 0 r
    have hx : ‖x‖ = r := by simp [x, PiLp.norm_single, abs_of_pos hr₀]
    have hx₀ : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hr₀)
    have hs : v_c r ^ 2 = G * M r / r := ((hfield x hx₀).2.2.2.2.2 r hx).2
    rw [hs]
    field_simp
  have hflat : flat ↔ linear := by
    apply forall₂_congr
    intro r hr
    rw [hrec r hr, div_left_inj₀ hG.ne', mul_left_inj' hr.1.ne']
    exact (sq_eq_sq₀ (show 0 ≤ v_c r from sqrt_nonneg _) hv.le).symm
  have hI : IsOpen I := by
    dsimp only [I]
    cases R using WithTop.recTopCoe with
    | top => simpa [Ioi] using (isOpen_Ioi (a := (0 : ℝ)))
    | coe R => simpa [Ioo] using (isOpen_Ioo (a := (0 : ℝ)) (b := R))
  have hlinear : linear ↔ inverseSquare := by
    unfold inverseSquare
    rw [ae_restrict_iff' hI.measurableSet]
    constructor
    · intro h
      -- One null set suffices on the entire positive half-line, even for an infinite cutoff.
      have hd := fun n : ℕ => (hmass (n + 1) (by positivity)).1.ae_hasDerivAt_integral
      filter_upwards [ae_all_iff.mpr hd] with r hdr hr
      have hr₀ : 0 < r := hr.1
      obtain ⟨n, hn⟩ := exists_nat_gt r
      have hrn : r ∈ uIcc (0 : ℝ) (n + 1) := by
        rw [uIcc_of_le (by positivity)]
        exact ⟨hr₀.le, by linarith⟩
      have hM := (hdr n hrn 0 left_mem_uIcc).const_mul (4 * π)
      have he : M =ᶠ[𝓝 r] fun s => v₀ ^ 2 * s / G := (hI.eventually_mem hr).mono h
      have hline := ((hasDerivAt_id' r).const_mul (v₀ ^ 2)).div_const G
      have heq := hM.unique (hline.congr_of_eventuallyEq he)
      field_simp at heq ⊢
      linarith only [heq]
    · intro h r hr
      have he : (∫ s in (0 : ℝ)..r, ρ s * s ^ 2) =
          ∫ _s in (0 : ℝ)..r, v₀ ^ 2 / (4 * π * G) := by
        apply intervalIntegral.integral_congr_ae
        rw [uIoc_of_le hr.1.le]
        filter_upwards [h] with s hs hsr
        rw [hs ⟨hsr.1, (WithTop.coe_le_coe.mpr hsr.2).trans_lt hr.2⟩]
        rw [← div_div, div_mul_cancel₀ _ (pow_ne_zero 2 hsr.1.ne')]
      dsimp only [M]
      rw [he, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp
  refine ⟨hflat, hlinear, hrec, ?_⟩
  intro htop hinv σ
  have hmem (r : ℝ) (hr : 0 < r) : r ∈ I := ⟨hr, by rw [htop]; exact WithTop.coe_lt_top _⟩
  constructor
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [(ae_restrict_iff' hI.measurableSet).mp hinv] with r hr hr₀
    rw [hr (hmem r hr₀), show σ = v₀ / √2 from rfl, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · have hlim : Tendsto (fun r : ℝ => v₀ ^ 2 * r / G) atTop atTop :=
      (tendsto_id.const_mul_atTop (pow_pos hv 2)).atTop_div_const hG
    exact hlim.congr' ((eventually_gt_atTop 0).mono fun r hr =>
      (hlinear.mpr hinv r (hmem r hr)).symm)

end Domains.Physics
