/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.GeneralizedKleinInequality
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

open scoped InnerProductSpace

namespace MathlibExtTest.Analysis.InnerProductSpace.GeneralizedKleinInequality

open MathlibExt.Analysis.InnerProductSpace.GeneralizedKleinInequality Matrix

/-!
# Tests for the generalized Klein inequality

For `f x = x ^ 2` and `f' x = 2 * x` the theorem reads
`re tr(2 B (A - B)) ≤ re tr(A ^ 2) - re tr(B ^ 2)`. On the plane `EuclideanSpace ℂ (Fin 2)`, for
commuting diagonal operators `A = diag(a 0, a 1)` and `B = diag(b 0, b 1)` with real entries, both
sides are computed from the matrices: the right side minus the left is
`(a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2`, so in this case the inequality is the nonnegativity of a sum
of squares. For `A = diag(1, 3)` and `B = diag(0, 2)` the left side is
`2 * 0 * (1 - 0) + 2 * 2 * (3 - 2) = 4` and the right side is `(1 + 9) - (0 + 4) = 6`; for `A = B`
both sides are `0`.

For `f x = x * log x`, convex on `[0, ∞)` with derivative `log x + 1` at every `x > 0`, the theorem
applies with `S = [0, ∞)` to `0 ≤ A` and to `B` with positive spectrum, although `f` has no
derivative at `0`, which may be an eigenvalue of `A`.

The wanted placeholder that the theorem replaces recorded its statement without
`[FiniteDimensional ℂ E]`. That statement holds as well: on an infinite-dimensional space
`LinearMap.trace` is `0`, so both sides vanish.
-/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The theorem for `f x = x ^ 2`, `f' x = 2 * x` and `S = ℝ`. -/
theorem klein_sq {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    RCLike.re (LinearMap.trace ℂ E (((2 : ℝ) • B).toLinearMap ∘ₗ (A - B).toLinearMap)) ≤
      RCLike.re (LinearMap.trace ℂ E (A ^ 2).toLinearMap) -
        RCLike.re (LinearMap.trace ℂ E (B ^ 2).toLinearMap) := by
  have h := generalized_klein_inequality hA hB (S := Set.univ) (f := (· ^ 2)) (f' := (2 * ·))
    even_two.convexOn_pow (Set.subset_univ _) (Set.subset_univ _)
    (fun b _ => by simpa using hasDerivAt_pow 2 b)
  rwa [cfc_pow_id A 2, cfc_pow_id B 2, cfc_const_mul_id (2 : ℝ) B] at h

/-- The theorem for `f x = x * log x` on `S = [0, ∞)`, for `0 ≤ A` and `B` with positive
spectrum: `f` needs a derivative only at the eigenvalues of `B`. -/
theorem klein_mul_log {A B : E →L[ℂ] E} (hA : 0 ≤ A) (hB : IsSelfAdjoint B)
    (hBpos : ∀ b ∈ spectrum ℝ B, 0 < b) :
    RCLike.re (LinearMap.trace ℂ E
        ((cfc (fun x => Real.log x + 1) B).toLinearMap ∘ₗ (A - B).toLinearMap)) ≤
      RCLike.re (LinearMap.trace ℂ E (cfc (fun x => x * Real.log x) A).toLinearMap) -
        RCLike.re (LinearMap.trace ℂ E (cfc (fun x => x * Real.log x) B).toLinearMap) :=
  generalized_klein_inequality hA.isSelfAdjoint hB Real.convexOn_mul_log
    (fun _ hx => Set.mem_Ici.mpr (spectrum_nonneg_of_nonneg hA hx))
    (fun b hb => Set.mem_Ici.mpr (hBpos b hb).le)
    (fun b hb => Real.hasDerivAt_mul_log (hBpos b hb).ne')

end General

section InfiniteDimension

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- On an infinite-dimensional space every trace is `0`. -/
private theorem trace_eq_zero_of_not_finiteDimensional (hF : ¬FiniteDimensional ℂ F)
    (T : F →ₗ[ℂ] F) : LinearMap.trace ℂ F T = 0 := by
  classical
  have h : ¬∃ s : Finset F, Nonempty (Module.Basis s ℂ F) := by
    rintro ⟨s, ⟨b⟩⟩
    exact hF (Module.Finite.of_basis b)
  simp [LinearMap.trace, h]

/-- The statement without `[FiniteDimensional ℂ F]`, as the wanted placeholder recorded it, also
holds: in finite dimension it is the theorem, and otherwise both sides are `0`. -/
example {A B : F →L[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {S : Set ℝ} {f f' : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    (hAS : spectrum ℝ A ⊆ S) (hBS : spectrum ℝ B ⊆ S)
    (hderiv : ∀ b ∈ spectrum ℝ B, HasDerivAt f (f' b) b) :
    RCLike.re (LinearMap.trace ℂ F ((cfc f' B).toLinearMap ∘ₗ (A - B).toLinearMap)) ≤
      RCLike.re (LinearMap.trace ℂ F (cfc f A).toLinearMap) -
        RCLike.re (LinearMap.trace ℂ F (cfc f B).toLinearMap) := by
  by_cases hF : FiniteDimensional ℂ F
  · exact generalized_klein_inequality hA hB hf hAS hBS hderiv
  · simp only [trace_eq_zero_of_not_finiteDimensional hF, map_zero, sub_zero, le_refl]

end InfiniteDimension

noncomputable section Plane

/-- The operator of a complex `2 × 2` matrix on the plane `EuclideanSpace ℂ (Fin 2)`. -/
private abbrev op (M : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M

private theorem trace_op (M : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ _ (op M).toLinearMap = M.trace := by
  rw [coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]

/-- The diagonal operator with real entries `d 0` and `d 1`. -/
private abbrev diag (d : Fin 2 → ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  op (diagonal fun i => (d i : ℂ))

private theorem isSelfAdjoint_diag (d : Fin 2 → ℝ) : IsSelfAdjoint (diag d) := by
  refine IsSelfAdjoint.map (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
  refine isHermitian_diagonal_of_self_adjoint _ ?_
  ext i
  simp

/-- The left side of `klein_sq` for diagonal operators, from the matrices. -/
private theorem lhs_diag (a b : Fin 2 → ℝ) :
    RCLike.re (LinearMap.trace ℂ _ (((2 : ℝ) • diag b).toLinearMap ∘ₗ
      (diag a - diag b).toLinearMap)) = 2 * b 0 * (a 0 - b 0) + 2 * b 1 * (a 1 - b 1) := by
  have h : ((2 : ℝ) • diag b).toLinearMap ∘ₗ (diag a - diag b).toLinearMap =
      (op (diagonal fun i => ((2 * b i * (a i - b i) : ℝ) : ℂ))).toLinearMap := by
    have h2 : (2 : ℝ) • diag b = diag b + diag b := by
      ext x : 1
      rw [smul_apply, add_apply, two_smul]
    rw [h2]
    simp only [diag, op]
    rw [← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.mul_def, ← map_add,
      ← map_sub, ← map_mul, diagonal_add, diagonal_sub, diagonal_mul_diagonal]
    congr 3
    ext i
    push_cast
    ring
  rw [h, trace_op, trace_diagonal, Fin.sum_univ_two]
  simp

/-- The right side of `klein_sq` for diagonal operators, from the matrices. -/
private theorem rhs_diag (a b : Fin 2 → ℝ) :
    RCLike.re (LinearMap.trace ℂ _ (diag a ^ 2).toLinearMap) -
        RCLike.re (LinearMap.trace ℂ _ (diag b ^ 2).toLinearMap) =
      (a 0 ^ 2 + a 1 ^ 2) - (b 0 ^ 2 + b 1 ^ 2) := by
  simp only [diag, op, ← map_pow, diagonal_pow, trace_op, trace_diagonal, Fin.sum_univ_two]
  simp [← Complex.ofReal_pow]

/-- For diagonal `A` and `B`, the right side of `klein_sq` minus its left side is
`(a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2`: in this commuting case the theorem for `x ^ 2` is the
nonnegativity of a sum of squares. -/
example (a b : Fin 2 → ℝ) :
    (RCLike.re (LinearMap.trace ℂ _ (diag a ^ 2).toLinearMap) -
        RCLike.re (LinearMap.trace ℂ _ (diag b ^ 2).toLinearMap)) -
      RCLike.re (LinearMap.trace ℂ _ (((2 : ℝ) • diag b).toLinearMap ∘ₗ
        (diag a - diag b).toLinearMap)) = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [lhs_diag, rhs_diag]
  ring

/-- For `A = diag(1, 3)` and `B = diag(0, 2)` the left side of `klein_sq` is `4`. -/
example :
    RCLike.re (LinearMap.trace ℂ _ (((2 : ℝ) • diag ![0, 2]).toLinearMap ∘ₗ
      (diag ![1, 3] - diag ![0, 2]).toLinearMap)) = 4 := by
  rw [lhs_diag]
  norm_num

/-- For `A = diag(1, 3)` and `B = diag(0, 2)` the right side of `klein_sq` is `6`. -/
example :
    RCLike.re (LinearMap.trace ℂ _ (diag ![1, 3] ^ 2).toLinearMap) -
      RCLike.re (LinearMap.trace ℂ _ (diag ![0, 2] ^ 2).toLinearMap) = 6 := by
  rw [rhs_diag]
  norm_num

/-- For `A = B` both sides of `klein_sq` are `0`. -/
example (a : Fin 2 → ℝ) :
    RCLike.re (LinearMap.trace ℂ _ (((2 : ℝ) • diag a).toLinearMap ∘ₗ
      (diag a - diag a).toLinearMap)) = 0 ∧
    RCLike.re (LinearMap.trace ℂ _ (diag a ^ 2).toLinearMap) -
      RCLike.re (LinearMap.trace ℂ _ (diag a ^ 2).toLinearMap) = 0 := by
  rw [lhs_diag, rhs_diag]
  constructor <;> ring

end Plane

#print axioms klein_sq
#print axioms klein_mul_log
#print axioms generalized_klein_inequality

end MathlibExtTest.Analysis.InnerProductSpace.GeneralizedKleinInequality
