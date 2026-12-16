/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The sharp comparison of two inner products

Using the second inner product to represent the first gives a self-adjoint operator. The
largest eigenvalue of this operator is the best constant for comparing the squared norms.

## Main results

* `InnerProductSpace.Core.exists_greatest_generalized_eigenvalue_eq_iSup`: the largest
  generalized eigenvalue is the supremum of the quotient and gives the comparison bound.
-/

public section

open RCLike Module

namespace InnerProductSpace.Core

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

private theorem re_self_pos (A : Core 𝕜 V) {x : V} (hx : x ≠ 0) : 0 < re (A.inner x x) := by
  let : NormedAddCommGroup V := A.toNormedAddCommGroup
  let : InnerProductSpace 𝕜 V := InnerProductSpace.ofCore A.toCore
  exact (norm_sq_eq_re_inner (𝕜 := 𝕜) x) ▸ sq_pos_of_pos (norm_pos_iff.mpr hx)

/-- **Sharp comparison of squared norms by the largest generalized eigenvalue.**
Let $A,B$ be inner products on the same nonzero finite-dimensional real or complex vector space.
The largest real $m$ for
which $A(x,y)=mB(x,y)$ holds for some nonzero $x$ and all $y$ exists and is positive. It is the
supremum of $A(x,x)/B(x,x)$ over nonzero $x$, and $A(x,x)\le m B(x,x)$ for every $x$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6B, Exercise 16, p. 209](https://linear.axler.net/LADR4e.pdf#page=223), for existence of a
positive norm comparison constant. For the squared norms, the sharp comparison constant and its
characterization as the largest generalized eigenvalue are derived here. -/
theorem exists_greatest_generalized_eigenvalue_eq_iSup [FiniteDimensional 𝕜 V] [Nontrivial V]
    (A B : Core 𝕜 V) : ∃ m : ℝ, 0 < m ∧
      IsGreatest {r : ℝ | ∃ x : V, x ≠ 0 ∧ ∀ y, A.inner x y = (r : 𝕜) * B.inner x y} m ∧
      (⨆ x : {x : V // x ≠ 0}, re (A.inner x x) / re (B.inner x x)) = m ∧
      ∀ x : V, re (A.inner x x) ≤ m * re (B.inner x x) := by
  let a : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜 := by
    let : NormedAddCommGroup V := A.toNormedAddCommGroup
    let : InnerProductSpace 𝕜 V := InnerProductSpace.ofCore A.toCore
    exact innerₛₗ 𝕜
  let : NormedAddCommGroup V := B.toNormedAddCommGroup
  let : InnerProductSpace 𝕜 V := InnerProductSpace.ofCore B.toCore
  let : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let T : End 𝕜 V := (toDual 𝕜 V).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp a)
  have hrep (x y : V) : inner 𝕜 (T x) y = A.inner x y := toDual_symm_apply
  have hT : T.IsSymmetric := fun x y ↦ calc
    inner 𝕜 (T x) y = A.inner x y := hrep x y
    _ = (starRingEnd 𝕜) (A.inner y x) := (A.conj_inner_symm x y).symm
    _ = (starRingEnd 𝕜) (inner 𝕜 (T y) x) := congrArg _ (hrep y x).symm
    _ = inner 𝕜 x (T y) := inner_conj_symm _ _
  let L : V →L[𝕜] V := LinearMap.toContinuousLinearMap T
  let q (x : {x : V // x ≠ 0}) := re (A.inner x x) / re (B.inner x x)
  have hq (x : {x : V // x ≠ 0}) : q x = L.rayleighQuotient x := by
    change _ = re (inner 𝕜 (T x) x) / ‖(x : V)‖ ^ 2
    rw [hrep, norm_sq_eq_re_inner (𝕜 := 𝕜)]
  have hle (x : {x : V // x ≠ 0}) : q x ≤ ⨆ z, q z := by
    refine le_ciSup (f := q) ⟨‖L‖, ?_⟩ x
    rintro _ ⟨z, rfl⟩
    rw [hq]; exact (le_abs_self _).trans (L.rayleighQuotient_le_norm z)
  let m := ⨆ z, q z
  have hm : T.HasEigenvalue (m : 𝕜) := by
    simpa only [m, q, ← hrep, norm_sq_eq_re_inner (𝕜 := 𝕜)] using
      hT.hasEigenvalue_iSup_of_finiteDimensional
  obtain ⟨v, hv⟩ := hm.exists_hasEigenvector
  have heig (y : V) : A.inner v y = (m : 𝕜) * B.inner v y := by
    rw [← hrep, hv.apply_eq_smul, inner_smul_left, conj_ofReal]
  have hrq {r : ℝ} {x : V} (hx : x ≠ 0) (he : ∀ y, A.inner x y = (r : 𝕜) * B.inner x y) :
      q ⟨x, hx⟩ = r := by
    change re (A.inner x x) / re (B.inner x x) = r
    rw [he, re_ofReal_mul, mul_div_cancel_right₀ _ (re_self_pos B hx).ne']
  refine ⟨m, ?_, ⟨⟨v, hv.2, heig⟩, ?_⟩, rfl, ?_⟩
  · rw [← hrq hv.2 heig]
    exact div_pos (re_self_pos A hv.2) (re_self_pos B hv.2)
  · rintro r ⟨x, hx, he⟩
    exact (hrq hx he).symm.le.trans (hle ⟨x, hx⟩)
  · intro x
    by_cases hx : x = 0
    · subst x
      change re (a 0 0) ≤ m * re (inner 𝕜 (0 : V) 0)
      simp
    · exact (div_le_iff₀ (re_self_pos B hx)).mp (hle ⟨x, hx⟩)

end InnerProductSpace.Core
