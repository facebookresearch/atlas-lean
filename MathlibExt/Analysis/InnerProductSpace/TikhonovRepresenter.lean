/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# The representer form of Tikhonov-regularised solutions

Let `A : H →ₗ[ℝ] Y` be a linear map between real inner product spaces with adjoint `A⋆` (given as
a map satisfying `⟪A x, z⟫ = ⟪x, A⋆ z⟫`) and let `λ > 0`. If `f̂` solves the regularised normal
equation `A⋆ A f̂ + λ f̂ = A⋆ y` and `K⁻¹` is a right inverse of `A A⋆ + λ`, then
`f̂ = A⋆ (K⁻¹ y)`: the solution lies in the range of the adjoint (the push-through identity). The
proof shows that the difference `d` satisfies `‖A d‖ ^ 2 + λ ‖d‖ ^ 2 = 0`.

## Main results

* `LinearMap.eq_adjoint_apply_of_regularized_normal_eq`
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace LinearMap

/-- In real inner product spaces, if the adjoint pair `(A, A⋆)` satisfies
`A⋆ (A f̂) + λ • f̂ = A⋆ y` with `λ > 0` and `K⁻¹` is a right inverse of `A A⋆ + λ`, then
`f̂ = A⋆ (K⁻¹ y)`. -/
theorem eq_adjoint_apply_of_regularized_normal_eq
    {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : H →ₗ[ℝ] Y)
    (Astar : Y →ₗ[ℝ] H)
    (hadj : ∀ (x : H) (z : Y),
      @inner ℝ Y _ (A x) z = @inner ℝ H _ x (Astar z))
    (y : Y)
    (lam : ℝ)
    (hlam : lam > 0)
    (fhat : H)
    (hnormal : Astar (A fhat) + lam • fhat = Astar y)
    (Kinv : Y →ₗ[ℝ] Y)
    (hKinv : ∀ z, A (Astar (Kinv z)) + lam • Kinv z = z) :
    fhat = Astar (Kinv y) := by
  let c : Y := Kinv y
  have hc : A (Astar c) + lam • c = y := by
    simpa [c] using hKinv y
  have hc_normal :
      Astar (A (Astar c)) + lam • Astar c = Astar y := by
    simpa using congrArg (fun u => Astar u) hc
  let d : H := fhat - Astar c
  have hd : Astar (A d) + lam • d = 0 := by
    calc
      Astar (A d) + lam • d =
          (Astar (A fhat) + lam • fhat) -
            (Astar (A (Astar c)) + lam • Astar c) := by
              simp only [d, map_sub, smul_sub]
              abel
      _ = 0 := by
        rw [hnormal, hc_normal]
        simp
  have hsum :
      @inner ℝ Y _ (A d) (A d) +
          lam * @inner ℝ H _ d d = 0 := by
    calc
      @inner ℝ Y _ (A d) (A d) +
            lam * @inner ℝ H _ d d =
          @inner ℝ H _ d (Astar (A d)) +
            lam * @inner ℝ H _ d d := by
              rw [hadj d (A d)]
      _ = @inner ℝ H _ d (Astar (A d) + lam • d) := by
        simp [inner_add_right, inner_smul_right]
      _ = 0 := by
        rw [hd]
        simp
  have hnormsum : ‖A d‖ ^ 2 + lam * ‖d‖ ^ 2 = 0 := by
    simpa [real_inner_self_eq_norm_sq] using hsum
  have hA : 0 ≤ ‖A d‖ ^ 2 := sq_nonneg _
  have hd_nonneg : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
  have hprod_nonneg : 0 ≤ lam * ‖d‖ ^ 2 :=
    mul_nonneg (le_of_lt hlam) hd_nonneg
  have hprod_le : lam * ‖d‖ ^ 2 ≤ 0 := by
    linarith
  have hprod : lam * ‖d‖ ^ 2 = 0 :=
    le_antisymm hprod_le hprod_nonneg
  have hdsq : ‖d‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hlam)
  have hmul : ‖d‖ * ‖d‖ = 0 := by
    simpa [pow_two] using hdsq
  have hdnorm : ‖d‖ = 0 := by
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact h
  have hd0 : d = 0 := norm_eq_zero.mp hdnorm
  have hsub : fhat - Astar c = 0 := by
    simpa [d] using hd0
  have hf : fhat = Astar c := sub_eq_zero.mp hsub
  simpa [c] using hf

end LinearMap
