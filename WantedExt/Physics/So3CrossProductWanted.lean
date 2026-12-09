/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import MathlibExt.Geometry.Rotations
public import MathlibExt.LinearAlgebra.CrossProduct
public import Physlib.Mathematics.Modules.CrossProductMatrix

/-! # Lie algebra so(3) and the cross-product isomorphism -/

namespace WantedExt.Physics

open scoped Matrix Matrix.Norms.Elementwise

/-- **The hat map identifies the cross product with the matrix commutator on so(3).**

The hat map `ω ↦ !![0, -ω 2, ω 1; ω 2, 0, -ω 0; -ω 1, ω 0, 0]` is a real linear
bijection onto `so(3) = {A | Aᵀ = -A}`. It acts by `hat ω *ᵥ x = ω ⨯₃ x` and identifies
the cross product with the matrix commutator `comm A B = A * B - B * A`, including the cyclic
nested-commutator Jacobi identity. With `normSq ω = ∑ i, ω i ^ 2`, the Euclidean squared norm,
`hat ω ^ 2 = Matrix.of (fun i j => ω i * ω j) - normSq ω • 1` and
`hat ω ^ 3 = -normSq ω • hat ω`. For `R ∈ SO(3)`, `R * hat ω * Rᵀ = hat (R *ᵥ ω)`.

Curves are represented by ambient real matrix-valued functions that are `C¹` and take values in
`SO(3)` on their open time domain; `deriv R t` denotes their matrix derivative. For `ε > 0`, a
curve on `(-ε, ε)` through the identity has `deriv R 0 ∈ so(3)`. On any open time domain, both
`deriv R t * (R t)ᵀ` and `(R t)ᵀ * deriv R t` belong to `so(3)` at every time in the domain.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press, 2017, Section 3.2.2, Propositions 3.8 and 3.9, pp. 76–79,
https://doi.org/10.1017/9781316661239.

Source: R. M. Murray, Z. Li and S. S. Sastry,
*A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, Chapter 2,
Sections 2.2.1–2.2.2, Lemmas 2.1 and 2.3, and Section 2.4.1, Lemma 2.12, pp. 23–28 and 51–52,
https://doi.org/10.1201/9781315136370. -/
public theorem_wanted so3_crossProduct :
    let hat := Matrix.crossProductMatrix
    let comm : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ →
        Matrix (Fin 3) (Fin 3) ℝ := fun A B => A * B - B * A
    let normSq : (Fin 3 → ℝ) → ℝ := fun ω => ∑ i, ω i ^ 2
    (∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ,
      ∀ ω, (e ω : Matrix (Fin 3) (Fin 3) ℝ) = hat ω) ∧
    (∀ ω : Fin 3 → ℝ,
      hat ω = !![0, -ω 2, ω 1; ω 2, 0, -ω 0; -ω 1, ω 0, 0]) ∧
    (∀ ω x : Fin 3 → ℝ, hat ω *ᵥ x = ω ⨯₃ x) ∧
    (∀ a b : Fin 3 → ℝ, comm (hat a) (hat b) = hat (a ⨯₃ b)) ∧
    (∀ a b c : Fin 3 → ℝ,
      comm (hat a) (comm (hat b) (hat c)) +
        comm (hat b) (comm (hat c) (hat a)) +
        comm (hat c) (comm (hat a) (hat b)) = 0) ∧
    (∀ ω : Fin 3 → ℝ,
      hat ω ^ 2 = Matrix.of (fun i j => ω i * ω j) -
        normSq ω • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      hat ω ^ 3 = -normSq ω • hat ω) ∧
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ,
      R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      ∀ ω : Fin 3 → ℝ, R * hat ω * Rᵀ = hat (R *ᵥ ω)) ∧
    (∀ (ε : ℝ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      0 < ε → ContDiffOn ℝ 1 R (Set.Ioo (-ε) ε) →
      (∀ t ∈ Set.Ioo (-ε) ε, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) →
      R 0 = 1 → deriv R 0 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
    (∀ (U : Set ℝ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsOpen U → ContDiffOn ℝ 1 R U →
      (∀ t ∈ U, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) →
      ∀ t ∈ U,
        deriv R t * (R t)ᵀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧
        (R t)ᵀ * deriv R t ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ)

end WantedExt.Physics
