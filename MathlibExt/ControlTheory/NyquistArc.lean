/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

import Mathlib.Tactic.Ring

/-!
# Circular arcs for the Nyquist contour

Mathlib's `circleMap` parametrizes both the large arc about the origin and the small arcs
about poles. The lemmas separate the radius from the angle in uniform estimates and in a
local pole factorization.

## References

* K. J. Åström and R. M. Murray, *Feedback Systems*, 2nd ed., §10.2, Figure 10.4.
-/

@[expose] public section

namespace ControlTheory.NyquistArc

open Set Polynomial

/-- A function continuous at the centre approaches its value there uniformly on the shrinking
circles, without any restriction on the angles. -/
theorem exists_uniform_dist_arc_lt {g : ℂ → ℂ} {c : ℂ} (hg : ContinuousAt g c) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ r θ : ℝ, 0 < r → r < δ → dist (g (circleMap c r θ)) (g c) < η := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hg η hη
  refine ⟨δ, hδ, fun r θ hr hrδ => h ?_⟩
  rwa [Metric.mem_sphere.1 (circleMap_mem_sphere' c r θ), abs_of_pos hr]

/-- For a factor `g` continuous and nonzero at `c`, the relative error `g(z)/g(c) - 1`
is uniformly small on sufficiently small circles about `c`. -/
theorem exists_uniform_relative_error_lt {g : ℂ → ℂ} {c : ℂ} (hg : ContinuousAt g c)
    (hgc : g c ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r θ : ℝ, 0 < r → r < δ → ‖g (circleMap c r θ) / g c - 1‖ < η := by
  have h : ContinuousAt (fun z => g z / g c - 1) c :=
    (hg.div_const (g c)).sub continuousAt_const
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_dist_arc_lt h hη
  refine ⟨δ, hδ, fun r θ hr hrd => ?_⟩
  simpa [dist_eq_norm, div_self hgc] using hbound r θ hr hrd

private theorem inv_pow_circleMap_sub_center (c : ℂ) (r θ : ℝ) (k : ℕ) :
    ((circleMap c r θ - c) ^ k)⁻¹ = ((r : ℂ) ^ k)⁻¹ *
      Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) := by
  rw [circleMap_sub_center, circleMap_zero]
  simp [mul_pow, ← Complex.exp_nat_mul, Complex.exp_neg, mul_assoc, mul_comm]

/-- A local factorization `f(z) = (z-c)⁻ᵏ g(z)` with a continuous nonzero factor at `c`
gives the polar pole factorization on every sufficiently small circle. The remainder
`g(z)/g(c) - 1` is bounded in norm by any prescribed positive tolerance, uniformly in angle. -/
theorem exists_uniform_pole_factorization {f g : ℂ → ℂ} {c : ℂ} {k : ℕ} {ρ η : ℝ}
    (hρ : 0 < ρ) (hg : ContinuousAt g c) (hgc : g c ≠ 0) (hη : 0 < η)
    (hf : ∀ z : ℂ, 0 < dist z c → dist z c < ρ → f z = ((z - c) ^ k)⁻¹ * g z) :
    ∃ δ > 0, ∀ r θ : ℝ, 0 < r → r < δ →
      let e := g (circleMap c r θ) / g c - 1
      ‖e‖ < η ∧ f (circleMap c r θ) =
        g c * ((r : ℂ) ^ k)⁻¹ * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) * (1 + e) := by
  obtain ⟨δ, hδ, herr⟩ := exists_uniform_relative_error_lt hg hgc hη
  refine ⟨min ρ δ, lt_min hρ hδ, fun r θ hr hrd => ⟨herr r θ hr (lt_min_iff.1 hrd).2, ?_⟩⟩
  have hd : dist (circleMap c r θ) c = r := Metric.mem_sphere.1 (circleMap_mem_sphere c hr.le θ)
  rw [hf _ (by simpa only [hd] using hr) (by simpa only [hd] using (lt_min_iff.1 hrd).1),
    inv_pow_circleMap_sub_center]
  rw [show 1 + (g (circleMap c r θ) / g c - 1) = g (circleMap c r θ) / g c by ring]
  calc
    _ = (((r : ℂ) ^ k)⁻¹ * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))) *
        (g c * (g (circleMap c r θ) / g c)) := by rw [mul_div_cancel₀ _ hgc]
    _ = _ := by ring

/-- A radial error estimate outside a ball about the origin holds at every angle on any
nonnegative-radius circle outside the same ball. -/
theorem uniform_dist_arc_lt_of_radial {g : ℂ → ℂ} {w : ℂ} {η R₀ R : ℝ}
    (h : ∀ z : ℂ, R₀ ≤ ‖z‖ → dist (g z) w < η) (hR : 0 ≤ R) (h₀ : R₀ ≤ R) :
    ∀ θ : ℝ, dist (g (circleMap 0 R θ)) w < η := by
  intro θ
  apply h
  simpa only [norm_circleMap_zero, abs_of_nonneg hR] using h₀

/-- The open-loop value `n(z)/d(z)` for real polynomials `n` and `d`. As with Lean division,
the function is total; its values at roots of `d` are not used as pole values. -/
noncomputable def rationalValue (n d : Polynomial ℝ) (z : ℂ) : ℂ := aeval z n / aeval z d

/-- Away from roots of the denominator, the characteristic value `1 + n(z)/d(z)` has
numerator `d + n` over the same denominator. -/
theorem one_add_rationalValue_eq {n d : Polynomial ℝ} {z : ℂ} (hz : aeval z d ≠ 0) :
    1 + rationalValue n d z = aeval z (d + n) / aeval z d := by
  simp only [rationalValue, map_add, add_div, div_self hz]

/-- The real number `Δ` is the endpoint difference of a continuous argument of `g` on
`[a,b]`, with `a ≤ b`. Nonvanishing and the phase identity are required on the entire
closed interval. On a singleton this forces `Δ = 0`. -/
def IsArgumentChange (g : ℝ → ℂ) (a b Δ : ℝ) : Prop :=
  a ≤ b ∧ ∃ q : ℝ → ℝ, ContinuousOn q (Icc a b) ∧
    (∀ t ∈ Icc a b, g t ≠ 0 ∧ Complex.exp ((q t : ℂ) * Complex.I) = g t / (‖g t‖ : ℂ)) ∧
    q b - q a = Δ

/-- The interior of the right half-disc of radius `R`, excluding the closed discs of radius
`r` about the imaginary-axis centres in `centres`. -/
def indentedInterior (centres : Set ℂ) (R r : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ ‖z‖ < R ∧ ∀ c ∈ centres, r < dist z c}

end ControlTheory.NyquistArc
