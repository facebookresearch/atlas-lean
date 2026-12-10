/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import MathlibExt.Analysis.Complex.RiemannMapping

/-!
# Cardy's conformal crossing functional in Carleson's triangular coordinates
-/

@[expose] public section

open Set
open scoped OnePoint

namespace MathlibExt.Probability.CardyConformalCrossingWanted

/-- A bounded Jordan domain with four counterclockwise boundary marks. The continuous argument
lift has winding number one about an interior point; no boundary smoothness is required. -/
def IsJordanQuad (D : Set ℂ) (a b c d : ℂ) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
    ∃ γ : ℝ → ℂ, Continuous γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      InjOn γ (Ico 0 (2 * Real.pi)) ∧ range γ = frontier D ∧
      (∃ z ∈ D, ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 (2 * Real.pi)) ∧
        (∀ t ∈ Icc 0 (2 * Real.pi),
          Complex.exp (θ t * Complex.I) = (γ t - z) / (‖γ t - z‖ : ℂ)) ∧
        θ (2 * Real.pi) = θ 0 + 2 * Real.pi) ∧
      ∃ tb tc td : ℝ, 0 < tb ∧ tb < tc ∧ tc < td ∧ td < 2 * Real.pi ∧
        a = γ 0 ∧ b = γ tb ∧ c = γ tc ∧ d = γ td

/-- The third vertex of the unit-side equilateral triangle, whose first two vertices are `0, 1`. -/
noncomputable def triangleVertex : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)

/-- The open equilateral triangle with vertices `0`, `1`, and `exp (iπ/3)`. -/
noncomputable def triangle : Set ℂ := interior (convexHull ℝ {0, 1, triangleVertex})

/-- A holomorphic bijection of interiors that extends to a homeomorphism of closures. -/
def IsConformalHomeomorph (D E : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f D ∧ BijOn f D E ∧ ContinuousOn f (closure D) ∧
    BijOn f (closure D) (closure E) ∧
    ContinuousOn (Function.invFunOn f (closure D)) (closure E)

/-- `f` is a conformal closure homeomorphism of `D` onto the open triangle
(`IsConformalHomeomorph D triangle f`) with `f a = 0`, `f b = 1` and `f c = exp (iπ/3)`. -/
def IsNormalizedTriangleMap (D : Set ℂ) (a b c : ℂ) (f : ℂ → ℂ) : Prop :=
  IsConformalHomeomorph D triangle f ∧ f a = 0 ∧ f b = 1 ∧ f c = triangleVertex

/-- A chosen map `f` with `IsNormalizedTriangleMap D a b c f` (a conformal closure homeomorphism of
`D` onto the triangle taking `a, b, c` to `0, 1, exp (iπ/3)`) when one exists; an arbitrary function
otherwise. -/
noncomputable def triangleMap (D : Set ℂ) (a b c : ℂ) : ℂ → ℂ :=
  Classical.epsilon (IsNormalizedTriangleMap D a b c)

/-- The distance from the image of `d` under `triangleMap D a b c` to the vertex `exp (iπ/3)`. -/
noncomputable def cardyCrossing (D : Set ℂ) (a b c d : ℂ) : ℝ :=
  ‖triangleMap D a b c d - triangleVertex‖

/-- The closure of the upper half-plane in the Riemann sphere, including infinity. -/
noncomputable def upperHalfPlaneClosure : Set (OnePoint ℂ) :=
  closure ((fun z : ℂ => (z : OnePoint ℂ)) '' UpperHalfPlane.upperHalfPlaneSet)

/-- A conformal upper-half-plane coordinate extending to a closure homeomorphism and sending
`(a, b, c, d)` to `(0, η, 1, ∞)`. Its restriction to the interior is finite-valued. -/
def IsHalfPlaneNormalization (D : Set ℂ) (a b c d : ℂ) (η : ℝ)
    (F : ℂ → OnePoint ℂ) : Prop :=
  ContinuousOn F (closure D) ∧ BijOn F (closure D) upperHalfPlaneClosure ∧
    ContinuousOn (Function.invFunOn F (closure D)) upperHalfPlaneClosure ∧
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧
      BijOn f D UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ z ∈ D, F z = (f z : OnePoint ℂ)) ∧
    F a = ((0 : ℂ) : OnePoint ℂ) ∧ F b = ((η : ℂ) : OnePoint ℂ) ∧
    F c = ((1 : ℂ) : OnePoint ℂ) ∧ F d = ∞

/-- Cardy's integral `Γ(2/3) / Γ(1/3)² · ∫₀^η (u(1 − u))^(−2/3) du`; for `η` outside `[0, 1]` the
negative base is read with `x^(−2/3) = −|x|^(−2/3) / 2` for `x < 0`. -/
noncomputable def cardyIntegral (η : ℝ) : ℝ :=
  Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2 *
    ∫ u in (0 : ℝ)..η, Real.rpow (u * (1 - u)) (-2 / 3)

/-- Cardy's conformally invariant crossing functional in Carleson's coordinates. For every bounded
Jordan quad, the selected map is the unique conformal closure homeomorphism taking `(a, b, c)` to
`(0, 1, exp (iπ/3))`; the fourth mark lies on the remaining side and its distance from the third
vertex lies in `(0, 1)`. This distance is invariant under conformal maps of marked Jordan domains.
There is an upper-half-plane normalization `(a, b, c, d) ↦ (0, η, 1, ∞)` with `0 < η < 1`, and every
such normalization gives the Gamma-weighted integral `cardyIntegral η`. The integral is integrable
at its endpoint singularity.

Sources: J. L. Cardy, *Critical percolation in finite geometries*, J. Phys. A 25 (1992), L201–L206,
https://doi.org/10.1088/0305-4470/25/4/009; W. Werner, *Lectures on two-dimensional critical
percolation*, IAS/Park City Math. Ser. 16 (2009), Section 2, https://doi.org/10.1090/pcms/016.
-/
theorem_wanted cardyConformalCrossing (D : Set ℂ) (a b c d : ℂ)
    (hquad : IsJordanQuad D a b c d) :
    let Φ := triangleMap D a b c
    IsNormalizedTriangleMap D a b c Φ ∧
      (∀ ψ : ℂ → ℂ, IsNormalizedTriangleMap D a b c ψ → EqOn Φ ψ (closure D)) ∧
      Φ d ∈ segment ℝ triangleVertex 0 ∧
      cardyCrossing D a b c d = ‖Φ d - triangleVertex‖ ∧
      cardyCrossing D a b c d ∈ Ioo 0 1 ∧
      (∀ (E : Set ℂ) (g : ℂ → ℂ), IsJordanQuad E (g a) (g b) (g c) (g d) →
        IsConformalHomeomorph D E g →
        cardyCrossing D a b c d = cardyCrossing E (g a) (g b) (g c) (g d)) ∧
      (∃ η ∈ Ioo (0 : ℝ) 1, ∃ F : ℂ → OnePoint ℂ,
        IsHalfPlaneNormalization D a b c d η F) ∧
      (∀ (η : ℝ) (F : ℂ → OnePoint ℂ), η ∈ Ioo 0 1 →
        IsHalfPlaneNormalization D a b c d η F →
        IntervalIntegrable (fun u : ℝ => Real.rpow (u * (1 - u)) (-2 / 3))
          MeasureTheory.volume 0 η ∧ cardyCrossing D a b c d = cardyIntegral η)

end MathlibExt.Probability.CardyConformalCrossingWanted
