/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.BernoulliStreamline

/-!
# Pressure difference across a narrowing for an ideal fluid

The pressure difference across a narrowing of a steady ideal flow, from continuity and equal heads.

## i. Overview

Blood, like any incompressible fluid in steady flow, speeds up where its tube narrows, and, for
nonzero flow at equal potential in the ideal model, its pressure drops there. For two sections of
areas `A₁` and `A₂` with uniform axial speeds `v₁` and `v₂`, continuity of the volume flow,
`A₁ v₁ = A₂ v₂`, and the equality of the Bernoulli heads at equal potential give
`p₁ - p₂ = (ρ v₁² / 2) (A₁² / A₂² - 1)`, at two points of a streamline of a steady inviscid flow of
constant density `ρ > 0` in particular.

For a density `ρ > 0`, continuity `A₁ v₁ = A₂ v₂` with `A₂ > 0` and the equality of the two
heads, `p₁ + ρ v₁² / 2 = p₂ + ρ v₂² / 2`, give the pressure difference: substituting
`v₂ = A₁ v₁ / A₂` turns `p₁ - p₂ = ρ (v₂² - v₁²) / 2` into the formula in `A₁ / A₂`. When the tube
narrows, `A₂ < A₁`, and the fluid moves, the pressure is lower and the speed higher in the
narrowing. No viscous losses, unsteadiness or wall compliance are modelled.

Along a streamline of a steady flow, `EarthScience.bernoulli_along_streamline` gives the equality
of the Bernoulli head `p / ρ + ‖u‖² / 2 + Φ` at the two points. With equal potentials and
`‖u‖ = |vᵢ|` there, it is the equality of the two heads above.

## ii. Key results

- `EarthScience.pressure_sub_eq_of_head_eq`: the pressure difference between the two sections from
  continuity and the equality of the heads, and the lower pressure and higher speed in a narrowing.
- `EarthScience.pressure_sub_eq_of_streamline`: the same conclusions at two points of equal
  potential on a streamline of a steady inviscid flow.

## iii. Table of contents

- A. Pressure difference across a narrowing

## iv. References

- W. Moebs, S. J. Ling, J. Sanny, *University Physics Volume 1*, OpenStax (2016),
  <https://openstax.org/books/university-physics-volume-1>: Section 14.5, "Fluid Dynamics",
  equation (14.14); Section 14.6, "Bernoulli's Equation", equation (14.16) and "Bernoulli's
  principle".
-/

@[expose] public section

namespace EarthScience

/-! ## A. Pressure difference across a narrowing -/

/-- **Pressure difference across a narrowing, from continuity and equal heads.** Let `ρ > 0`, and
let `p₁`, `p₂`, `v₁`, `v₂`, `A₁` and `A₂ > 0` be reals with continuity `A₁ v₁ = A₂ v₂` and equal
heads `p₁ + ρ v₁² / 2 = p₂ + ρ v₂² / 2`. Then:

1. `p₁ - p₂ = (ρ v₁² / 2) (A₁² / A₂² - 1)`;
2. if moreover `A₂ < A₁` and `v₁ ≠ 0`, then `p₂ < p₁` and `|v₁| < |v₂|`.

Source: W. Moebs, S. J. Ling, J. Sanny, *University Physics Volume 1*, OpenStax (2016) (the
version read): Section 14.5, "Fluid Dynamics", equation (14.14), the equation of continuity for an
incompressible fluid; Section 14.6, "Bernoulli's Equation", equation (14.16) and "Bernoulli's
principle", its form `p₁ + ρ v₁² / 2 = p₂ + ρ v₂² / 2` at constant depth. The formula in terms of
`A₁ / A₂` is derived here from these two equations. -/
theorem pressure_sub_eq_of_head_eq {ρ p₁ p₂ v₁ v₂ A₁ A₂ : ℝ} (hρ : 0 < ρ) (hA₂ : 0 < A₂)
    (hcont : A₁ * v₁ = A₂ * v₂) (hhead : p₁ + ρ * v₁ ^ 2 / 2 = p₂ + ρ * v₂ ^ 2 / 2) :
    p₁ - p₂ = ρ * v₁ ^ 2 / 2 * (A₁ ^ 2 / A₂ ^ 2 - 1) ∧
      (A₂ < A₁ → v₁ ≠ 0 → p₂ < p₁ ∧ |v₁| < |v₂|) := by
  have hv₂' : v₂ = A₁ * v₁ / A₂ := by
    rw [eq_div_iff hA₂.ne', mul_comm, hcont]
  have h1 : p₁ - p₂ = ρ / 2 * (v₂ ^ 2 - v₁ ^ 2) := by linarith
  have hdiff : p₁ - p₂ = ρ * v₁ ^ 2 / 2 * (A₁ ^ 2 / A₂ ^ 2 - 1) := by
    rw [h1, hv₂']
    field_simp
  refine ⟨hdiff, fun hA hv => ⟨?_, ?_⟩⟩
  · have hratio : 1 < A₁ ^ 2 / A₂ ^ 2 := by
      rw [one_lt_div (by positivity)]
      nlinarith
    have hv : 0 < v₁ ^ 2 := by positivity
    nlinarith [hdiff, mul_pos (mul_pos hρ hv) (sub_pos.2 hratio)]
  · rw [hv₂', abs_div, abs_mul, abs_of_pos hA₂, abs_of_pos (hA₂.trans hA), lt_div_iff₀ hA₂]
    have : 0 < |v₁| := abs_pos.2 hv
    nlinarith

/-- **Pressure difference across a narrowing for an ideal fluid.** Let `u` be a steady velocity
field, `p` a pressure and `Φ` a potential on three-dimensional Euclidean space, and `ρ > 0` a
constant density. Let `γ` be an integral curve of `u` on an open preconnected set `s` of
parameters, such that `u`, `p` and `Φ` are differentiable at every point `γ t`, `t ∈ s`, and the
Euler balance dotted with `u`, `⟪u, Du u⟫ + (1 / ρ) Dp u + DΦ u = 0`, holds there. Take
`a, b ∈ s` with `Φ (γ a) = Φ (γ b)`, reals `v₁`, `v₂` with `‖u (γ a)‖ = |v₁|` and
`‖u (γ b)‖ = |v₂|`, and reals `A₁` and `A₂ > 0` with `A₁ v₁ = A₂ v₂`. Then:

1. `p (γ a) - p (γ b) = (ρ v₁² / 2) (A₁² / A₂² - 1)`;
2. if moreover `A₂ < A₁` and `v₁ ≠ 0`, then `p (γ b) < p (γ a)` and `|v₁| < |v₂|`.

The source's version: equation (14.14) is the equation of continuity `A₁ v₁ = A₂ v₂` for an
incompressible fluid; Bernoulli's equation is derived for an incompressible fluid with no viscous
forces, and (14.16) holds along a streamline; at constant depth, Bernoulli's principle reads
`p₁ + ρ v₁² / 2 = p₂ + ρ v₂² / 2`, with `p₂ < p₁` when `v₂ > v₁`.

Source: W. Moebs, S. J. Ling, J. Sanny, *University Physics Volume 1*, OpenStax (2016) (the
version read): Section 14.5, "Fluid Dynamics", equation (14.14); Section 14.6, "Bernoulli's
Equation", equation (14.16) and "Bernoulli's principle". The formula in terms of `A₁ / A₂` is
derived here from these two equations. -/
theorem pressure_sub_eq_of_streamline
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hγ : IsIntegralCurveOn γ (fun _ => u) s)
    (hu : ∀ t ∈ s, DifferentiableAt ℝ u (γ t))
    (hp : ∀ t ∈ s, DifferentiableAt ℝ p (γ t))
    (hΦ : ∀ t ∈ s, DifferentiableAt ℝ Φ (γ t))
    (hEuler : ∀ t ∈ s, @inner ℝ _ _ (u (γ t)) ((fderiv ℝ u (γ t)) (u (γ t))) +
      (1 / ρ) * (fderiv ℝ p (γ t)) (u (γ t)) + (fderiv ℝ Φ (γ t)) (u (γ t)) = 0)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hheight : Φ (γ a) = Φ (γ b))
    {v₁ v₂ A₁ A₂ : ℝ} (hv₁ : ‖u (γ a)‖ = |v₁|) (hv₂ : ‖u (γ b)‖ = |v₂|) (hA₂ : 0 < A₂)
    (hcont : A₁ * v₁ = A₂ * v₂) :
    p (γ a) - p (γ b) = ρ * v₁ ^ 2 / 2 * (A₁ ^ 2 / A₂ ^ 2 - 1) ∧
      (A₂ < A₁ → v₁ ≠ 0 → p (γ b) < p (γ a) ∧ |v₁| < |v₂|) := by
  have hhead := EarthScience.bernoulli_along_streamline u p Φ ρ hρ γ hs hs' hγ hu hp hΦ hEuler
    ha hb
  rw [hv₁, hv₂, sq_abs, sq_abs, hheight] at hhead
  have h : p (γ a) + ρ * v₁ ^ 2 / 2 = p (γ b) + ρ * v₂ ^ 2 / 2 := by
    field_simp at hhead
    linarith
  exact pressure_sub_eq_of_head_eq hρ hA₂ hcont h

end EarthScience
