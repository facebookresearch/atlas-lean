/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Biology.OneThirdPowerLawWanted

open Matrix

/-- Determinant of two plane vectors, `u 0 * v 1 - u 1 * v 0`. -/
noncomputable def planarDet (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.det ![![u 0, u 1], ![v 0, v 1]]

/-- Affine image `t ↦ M x(t) + c` of a plane trajectory, for a real 2×2 matrix `M` and a
vector `c`; an equi-affine image when `det M = 1`. -/
noncomputable def affineImage (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t => WithLp.toLp 2 (M *ᵥ x t) + c

/-- Euclidean speed `v(t) = |ẋ(t)|` of a plane trajectory on `[t₀, t₁]`,
with the derivative taken within the interval. -/
noncomputable def speed (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  ‖derivWithin x (Set.Icc t₀ t₁) t‖

/-- Second time derivative `ẍ(t)` of a plane trajectory on `[t₀, t₁]`,
with derivatives taken within the interval. -/
noncomputable def accel (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  derivWithin (fun s => derivWithin x (Set.Icc t₀ t₁) s) (Set.Icc t₀ t₁) t

/-- Unsigned Euclidean curvature `κ(t) = |det(ẋ(t), ẍ(t))| / v(t)^3` (taken to be 0 where
`v(t) = 0`). -/
noncomputable def curvature (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  |planarDet (derivWithin x (Set.Icc t₀ t₁) t) (accel x t₀ t₁ t)| / (speed x t₀ t₁ t) ^ 3

/-- Equi-affine speed `σ̇(t) = |det(ẋ(t), ẍ(t))|^(1/3)`. -/
noncomputable def equiAffineSpeed (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  |planarDet (derivWithin x (Set.Icc t₀ t₁) t) (accel x t₀ t₁ t)| ^ (1 / 3 : ℝ)

/-- Equi-affine arc length `σ(t) = ∫_{t₀}^t σ̇(τ) dτ`, the integral of the
equi-affine speed over `[t₀, t]`. -/
noncomputable def equiAffineLength (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  ∫ τ in t₀..t, equiAffineSpeed x t₀ t₁ τ

/-- Radius of curvature `ρ(t) = 1 / κ(t)` (taken to be 0 where `κ(t) = 0`). -/
noncomputable def radius (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  (curvature x t₀ t₁ t)⁻¹

/-- Angular velocity `A(t) = κ(t) v(t)` of the tangent. -/
noncomputable def angularVelocity (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  curvature x t₀ t₁ t * speed x t₀ t₁ t

/-- **The one-third power law is motion at constant equi-affine speed**
(Flash and Handzel 2007, Sect. 3.5, Proposition). Let `x` be a `C^2` planar hand
trajectory on `[t₀, t₁]` with speed `v(t) = |ẋ(t)| > 0` and curvature `κ(t) > 0`
(derivatives within the interval). For any constant `G > 0` the following are
equivalent: the equi-affine speed is constant, `σ̇ ≡ G`; the one-third power law
`v = G κ^(-1/3) = G ρ^(1/3)`; the two-thirds power law `A = κv = G κ^(2/3)`; and
`κv^3 ≡ G^3`. Moreover the equi-affine speed `σ̇` and the equi-affine arc length
`σ` are invariant under every equi-affine map `x ↦ Mx + c` with `det M = 1`.
The source identity `A = κv` is taken as the definition of `angularVelocity`,
and `ρ = 1/κ` as the definition of `radius`. The interval is assumed nonempty
(`t₀ ≤ t₁`), as the source's time interval presupposes.

Sources: T. Flash and A. A. Handzel, "Affine differential geometry analysis of
human arm movements", Biological Cybernetics 96(6) (2007), 577-601,
https://doi.org/10.1007/s00422-007-0145-5; F. Lacquaniti, C. Terzuolo and
P. Viviani, "The law relating the kinematic and figural aspects of drawing
movements", Acta Psychologica 54 (1983), 115-130. -/
public theorem_wanted oneThirdPowerLaw_equiv
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ G : ℝ)
    (ht : t₀ ≤ t₁)
    (hx : ContDiffOn ℝ 2 x (Set.Icc t₀ t₁))
    (hv : ∀ t ∈ Set.Icc t₀ t₁, 0 < speed x t₀ t₁ t)
    (hκ : ∀ t ∈ Set.Icc t₀ t₁, 0 < curvature x t₀ t₁ t)
    (hG : 0 < G) :
    ((∀ t ∈ Set.Icc t₀ t₁, equiAffineSpeed x t₀ t₁ t = G)
      ↔ (∀ t ∈ Set.Icc t₀ t₁,
        speed x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (-1 / 3 : ℝ) ∧
        speed x t₀ t₁ t = G * (radius x t₀ t₁ t) ^ (1 / 3 : ℝ)))
    ∧ (((∀ t ∈ Set.Icc t₀ t₁,
        speed x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (-1 / 3 : ℝ) ∧
        speed x t₀ t₁ t = G * (radius x t₀ t₁ t) ^ (1 / 3 : ℝ))
      ↔ (∀ t ∈ Set.Icc t₀ t₁,
        angularVelocity x t₀ t₁ t = curvature x t₀ t₁ t * speed x t₀ t₁ t ∧
        angularVelocity x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (2 / 3 : ℝ)))
    ∧ (((∀ t ∈ Set.Icc t₀ t₁,
        angularVelocity x t₀ t₁ t = curvature x t₀ t₁ t * speed x t₀ t₁ t ∧
        angularVelocity x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (2 / 3 : ℝ))
      ↔ (∀ t ∈ Set.Icc t₀ t₁,
        curvature x t₀ t₁ t * (speed x t₀ t₁ t) ^ 3 = G ^ 3))
    ∧ (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2)),
        M.det = 1 →
        (∀ t ∈ Set.Icc t₀ t₁,
          equiAffineSpeed (affineImage M c x) t₀ t₁ t
            = equiAffineSpeed x t₀ t₁ t)
        ∧ (∀ t ∈ Set.Icc t₀ t₁,
          equiAffineLength (affineImage M c x) t₀ t₁ t
            = equiAffineLength x t₀ t₁ t))))

end WantedExt.Biology.OneThirdPowerLawWanted
