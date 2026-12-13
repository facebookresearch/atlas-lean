/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Larmor's theorem -/

open Set
open scoped Matrix InnerProductSpace

namespace WantedExt.Physics

/-- The rotation `x ↦ exp(t[ω]×) x` of Euclidean three-space, where `[ω]× y = ω × y`. -/
@[expose] public noncomputable def larmorRotation (ω : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (NormedSpace.exp (t • LinearMap.toMatrix'
      (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) ω))) *ᵥ
        (EuclideanSpace.equiv (Fin 3) ℝ) x)

/-- Larmor's theorem for a nonzero charge `q` of positive mass `m` in a constant magnetic
field `B` and a continuous, axially equivariant force on an open rotation-invariant domain `U`.
The ambient function `F` is used only on `U`. Rotations about `B` are parametrized by
`exp(θ[B]×)`; for `B = 0` this family is the identity and imposes no symmetry restriction.

On any open time domain `I`, `rRot` and its first derivative are differentiable; continuity
of the second derivative is not assumed. Set `ωL = -(q / (2 * m)) • B` and
`r(t) = exp(t[ωL]×) rRot(t)`. The laboratory Lorentz equation holds if and only if the
rotating trajectory satisfies the field-free equation plus `m ωL × (ωL × rRot)`.

The correction is `-m ‖ωL‖² rRot⊥`, points toward the field axis, vanishes on that axis,
and has magnitude `q² ‖B‖² ‖rRot⊥‖ / (4m)`. Here the perpendicular component is the
orthogonal-projection remainder for `ℝ B`, so at zero field it is the entire vector.
The correction combines outward centrifugal force with the inward magnetic force on the
frame's velocity. Under `B ↦ ε B` it scales exactly as `ε²` and has zero derivative at
`ε = 0`: this is the first-order field-free interpretation, with the quadratic correction
retained in the exact equation. The rotation frequency is `|q| ‖B‖ / (2m)`; for an electron
with `q = -qe`, its angular velocity is `(qe / (2m)) • B`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books (2010), Section 34-5, Eqs. (34.18)–(34.22),
https://www.feynmanlectures.caltech.edu/II_34.html. This section gives the weak-field
cancellation for a central force; it does not derive the exact quadratic remainder or state
the extension to an arbitrary axially equivariant force on an open domain. -/
public theorem_wanted larmor_theorem {q m : ℝ} (hq : q ≠ 0) (hm : 0 < m)
    (B : EuclideanSpace ℝ (Fin 3)) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U)
    (hUrot : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x ∈ U →
      larmorRotation B θ x ∈ U)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hF : ContinuousOn F U)
    (hFrot : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x ∈ U →
      F (larmorRotation B θ x) = larmorRotation B θ (F x))
    (I : Set ℝ) (hI : IsOpen I)
    (rRot : ℝ → EuclideanSpace ℝ (Fin 3)) (hrRot : MapsTo rRot I U)
    (hrDiff : DifferentiableOn ℝ rRot I)
    (hrDiff₂ : DifferentiableOn ℝ (deriv rRot) I) :
    let cross : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun x y =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) x)
          ((EuclideanSpace.equiv (Fin 3) ℝ) y))
    let ωL := -(q / (2 * m)) • B
    let r : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => larmorRotation ωL t (rRot t)
    let perp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      x - (Submodule.span ℝ {B}).orthogonalProjectionOnto x
    let correction : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun b x =>
      let ω := -(q / (2 * m)) • b
      m • cross ω (cross ω x)
    let centrifugal : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x => -(m • cross ωL (cross ωL x))
    let frameMagnetic : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x => q • cross (cross ωL x) B
    MapsTo r I U ∧ DifferentiableOn ℝ r I ∧ DifferentiableOn ℝ (deriv r) I ∧
    (∀ t ∈ I,
      (m • deriv (deriv r) t = F (r t) + q • cross (deriv r t) B ↔
        m • deriv (deriv rRot) t = F (rRot t) + correction B (rRot t))) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      correction B x = (-m * ‖ωL‖ ^ 2) • perp x ∧
      ‖correction B x‖ = q ^ 2 * ‖B‖ ^ 2 * ‖perp x‖ / (4 * m) ∧
      ⟪correction B x, perp x⟫_ℝ ≤ 0 ∧
      (correction B x = 0 ↔ B = 0 ∨ x ∈ Submodule.span ℝ {B}) ∧
      centrifugal x = (m * ‖ωL‖ ^ 2) • perp x ∧
      frameMagnetic x = (-2 * m * ‖ωL‖ ^ 2) • perp x ∧
      correction B x = centrifugal x + frameMagnetic x) ∧
    (∀ (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      correction (ε • B) x = ε ^ 2 • correction B x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), correction 0 x = 0 ∧
      HasDerivAt (fun ε : ℝ => correction (ε • B) x) 0 0) ∧
    ‖ωL‖ = |q| * ‖B‖ / (2 * m) ∧
    (∀ qe : ℝ, 0 < qe → q = -qe → ωL = (qe / (2 * m)) • B)

end WantedExt.Physics
