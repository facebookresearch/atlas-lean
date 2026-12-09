/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Physlib.Mathematics.Modules.CrossProductMatrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathlibExt.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add


/-!
# Lie algebra so(3) and the cross-product isomorphism

The hat and vee maps identify three-dimensional real vectors with skew-symmetric matrices.
The matrix commutator, powers and rotation conjugation agree with the cross-product formulas.
Differentiating orthogonality locally proves the spatial and body angular-velocity statements
for matrix-valued derivatives on open domains, including the tangent statement at the identity.

## Main results

- `MathlibExt.Physics.so3_crossProduct`: the linear equivalence, hat formula, action,
  commutator, Jacobi identity, powers, conjugation and rotation-curve tangent statements.

## References

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
  Cambridge University Press, 2017, Section 3.2.2, Propositions 3.8 and 3.9, pp. 76–79,
  https://doi.org/10.1017/9781316661239.
- R. M. Murray, Z. Li and S. S. Sastry,
  *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, Chapter 2,
  Sections 2.2.1–2.2.2, Lemmas 2.1 and 2.3, and Section 2.4.1, Lemma 2.12, pp. 23–28 and 51–52,
  https://doi.org/10.1201/9781315136370.
-/

public section

namespace MathlibExt.Physics

open scoped Matrix Matrix.Norms.Elementwise

private noncomputable def hatEquiv :
    (Fin 3 → ℝ) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ where
  toFun ω := ⟨Matrix.crossProductMatrix ω,
    (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (Matrix.crossProductMatrix_transpose ω)⟩
  invFun A := Matrix.crossProductVee (A : Matrix (Fin 3) (Fin 3) ℝ)
  left_inv := Matrix.crossProductVee_crossProductMatrix
  right_inv A := Subtype.ext (Matrix.crossProductMatrix_crossProductVee
    ((LieAlgebra.Orthogonal.mem_so _ _ _).mp A.property))
  map_add' a b := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.crossProductMatrix] <;> ring
  map_smul' c a := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.crossProductMatrix]

private lemma hat_comm (a b : Fin 3 → ℝ) :
    Matrix.crossProductMatrix a * Matrix.crossProductMatrix b -
      Matrix.crossProductMatrix b * Matrix.crossProductMatrix a =
        Matrix.crossProductMatrix (a ⨯₃ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.crossProductMatrix, cross_apply] <;> ring

private lemma hat_powers (ω : Fin 3 → ℝ) :
    Matrix.crossProductMatrix ω ^ 2 = Matrix.of (fun i j => ω i * ω j) -
      (∑ i, ω i ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    Matrix.crossProductMatrix ω ^ 3 = -(∑ i, ω i ^ 2) • Matrix.crossProductMatrix ω := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.crossProductMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma hat_conjugation (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    R * Matrix.crossProductMatrix ω * Rᵀ = Matrix.crossProductMatrix (R *ᵥ ω) := by
  obtain ⟨hOrth, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hR
  have hmul := (Matrix.mem_orthogonalGroup_iff _ _).mp hOrth
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  have hcross := Matrix.mulVec_cross_mulVec_of_mem_orthogonalGroup hOrth ω (Rᵀ *ᵥ x)
  rw [hdet, one_smul] at hcross
  calc
    (R * Matrix.crossProductMatrix ω * Rᵀ) *ᵥ x =
        R *ᵥ (ω ⨯₃ (Rᵀ *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.crossProductMatrix_mulVec]
    _ = (R *ᵥ ω) ⨯₃ x := by
      simpa only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] using hcross.symm
    _ = Matrix.crossProductMatrix (R *ᵥ ω) *ᵥ x :=
      (Matrix.crossProductMatrix_mulVec _ _).symm

private lemma spatial_skew (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (hD : HasDerivAt R D t)
    (hOrth : ∀ᶠ s in nhds t, R s * (R s)ᵀ = 1) :
    D * (R t)ᵀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  have hentry (a b : Fin 3) : HasDerivAt (fun s => R s a b) (D a b) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hD a) b
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (fun k _ => (hentry j k).mul (hentry i k))
  have heq : (fun s => ∑ k, R s j k * R s i k) =ᶠ[nhds t]
      (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) j i) := by
    filter_upwards [hOrth] with s hs
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A j i) hs
  have hzero := hsum.unique ((hasDerivAt_const t
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) j i)).congr_of_eventuallyEq heq)
  have hadd : (D * (R t)ᵀ) j i + (D * (R t)ᵀ) i j = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib, mul_comm] using hzero
  exact eq_neg_of_add_eq_zero_left hadd

private lemma curve_skew (U : Set ℝ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hU : IsOpen U) (hR : ContDiffOn ℝ 1 R U)
    (hOrth : ∀ t ∈ U, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : ℝ) (ht : t ∈ U) :
    deriv R t * (R t)ᵀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧
      (R t)ᵀ * deriv R t ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  have hD := (hR.differentiableOn_one.differentiableAt (hU.mem_nhds ht)).hasDerivAt
  have hlocal : ∀ᶠ s in nhds t, R s * (R s)ᵀ = 1 := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (Matrix.mem_orthogonalGroup_iff _ _).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp (hOrth s hs)).1
  refine ⟨spatial_skew R (deriv R t) t hD hlocal, ?_⟩
  have hDT : HasDerivAt (fun s => (R s)ᵀ) (deriv R t)ᵀ t :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr
      (fun j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hD j) i))
  have hlocalT : ∀ᶠ s in nhds t, (R s)ᵀ * ((R s)ᵀ)ᵀ = 1 := by
    filter_upwards [hlocal] with s hs
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hs
  have hskew := (LieAlgebra.Orthogonal.mem_so _ _ _).mp
    (spatial_skew (fun s => (R s)ᵀ) (deriv R t)ᵀ t hDT hlocalT)
  rw [LieAlgebra.Orthogonal.mem_so]
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg] using
    congrArg Matrix.transpose hskew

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
public theorem so3_crossProduct :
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
    := by
  dsimp only
  refine ⟨⟨hatEquiv, fun _ => rfl⟩, fun _ => rfl, Matrix.crossProductMatrix_mulVec,
    hat_comm, ?_, hat_powers, hat_conjugation, ?_, curve_skew⟩
  · intro a b c
    let : LieRing (Matrix (Fin 3) (Fin 3) ℝ) := LieRing.ofAssociativeRing
    exact lie_jacobi (Matrix.crossProductMatrix a) (Matrix.crossProductMatrix b)
      (Matrix.crossProductMatrix c)
  · intro ε R hε hR hOrth hzero
    have ht : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    simpa only [hzero, Matrix.transpose_one, Matrix.mul_one] using
      (curve_skew (Set.Ioo (-ε) ε) R isOpen_Ioo hR hOrth 0 ht).1

end MathlibExt.Physics
