/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Pappus's centroid theorem for volumes -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace WantedExt.Geometry

/-- **Pappus's centroid theorem for volumes.** Let `0 < a < b` and let `f` and `g` be
continuous on `[a,b]` with `g ≤ f` there. The planar region `F` consists of `(x,z)` with
`a ≤ x ≤ b` and `g x ≤ z ≤ f x`. Its Lebesgue area is `A = ∫ (f - g)`, assumed positive,
and its first radial moment is `∫ x * (f x - g x)`, with both integrals from `a` to `b`.
The region misses the axis. The distance of its constant-density centroid to the axis is
its first radial moment divided by `A`. The solid `S` consists of
`(x * cos θ, x * sin θ, z)` for `(x,z) ∈ F` and real `θ`. Its volume is `2π` times the
centroid distance times `A`. The area, first radial moment and volume are finite.

For `0 < r < R`, the disc of radius `r` centered at `(R,z₀)` is such a region, with graphs
`z₀ ± sqrt (r² - (x - R)²)` over `[R-r,R+r]`. It has area `π r²` and centroid distance `R`;
its solid of revolution has volume `2π² R r²`.

Source: G. Strang and E. Herman, *Calculus Volume 2*, OpenStax, §2.6, Theorem 2.14 and its
proof for two graphs, for the area, centroid and volume formulas; Example 2.34 and Exercise
293 for the torus. https://openstax.org/books/calculus-volume-2/pages/2-6-moments-and-centers-of-mass
The source does not prove the explicit Lebesgue-measure finiteness and integrability clauses
or state the torus example for arbitrary vertical center `z₀`. -/
public theorem_wanted pappus_guldinus_volume_theorem :
    let region (a b : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
      {p | p.1 ∈ Icc a b ∧ g p.1 ≤ p.2 ∧ p.2 ≤ f p.1}
    let revolve (F : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
      {p | ∃ q ∈ F, ∃ θ : ℝ, p = (q.1 * Real.cos θ, q.1 * Real.sin θ, q.2)}
    let area (a b : ℝ) (f g : ℝ → ℝ) : ℝ := ∫ x in a..b, f x - g x
    let moment (a b : ℝ) (f g : ℝ → ℝ) : ℝ := ∫ x in a..b, x * (f x - g x)
    (∀ (a b : ℝ) (f g : ℝ → ℝ), 0 < a → a < b →
      ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) → (∀ x ∈ Icc a b, g x ≤ f x) →
      let F := region a b f g
      let S := revolve F
      let A := area a b f g
      let xbar := moment a b f g / A
      0 < A →
        Disjoint F {p | p.1 = 0} ∧
        volume F < ∞ ∧ volume.real F = A ∧
        IntegrableOn (fun p : ℝ × ℝ => p.1) F ∧ (∫ p in F, p.1) = moment a b f g ∧
        xbar = |(∫ p in F, p.1) / A| ∧
        volume S < ∞ ∧ volume.real S = 2 * Real.pi * xbar * A) ∧
    (∀ (r R z₀ : ℝ), 0 < r → r < R →
      let a := R - r
      let b := R + r
      let f := fun x => z₀ + Real.sqrt (r ^ 2 - (x - R) ^ 2)
      let g := fun x => z₀ - Real.sqrt (r ^ 2 - (x - R) ^ 2)
      let disc : Set (ℝ × ℝ) := {p | (p.1 - R) ^ 2 + (p.2 - z₀) ^ 2 ≤ r ^ 2}
      0 < a ∧ a < b ∧ ContinuousOn f (Icc a b) ∧ ContinuousOn g (Icc a b) ∧
        (∀ x ∈ Icc a b, g x ≤ f x) ∧ disc = region a b f g ∧
        area a b f g = Real.pi * r ^ 2 ∧ moment a b f g / area a b f g = R ∧
        volume (revolve disc) < ∞ ∧ volume.real (revolve disc) = 2 * Real.pi ^ 2 * R * r ^ 2)

end WantedExt.Geometry
