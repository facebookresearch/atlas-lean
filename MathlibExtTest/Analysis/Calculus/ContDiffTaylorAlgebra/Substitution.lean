/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Substitution

/-! # Clients for smooth pullback of Taylor quotients -/

open scoped ContDiff
open ContDiffTaylor MvPolynomial

noncomputable section

namespace SmoothTaylorSubstitutionTest

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private def mixedMap (y : E₂) : E₁ := WithLp.toLp 2 (fun _ ↦ 3 + y 0 * y 1)

private theorem mixedMap_smooth : ContDiff ℝ ∞ mixedMap := by
  apply contDiff_piLp'
  intro i
  exact contDiff_const.add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))

private abbrev coordinate (i : Fin 2) : smoothFunctions E₂ := increment 0 i

private theorem mixedMap_increment (h : ContDiff ℝ ∞ mixedMap) :
    Subalgebra.functionPrecomp (smoothFunctions E₁) (smoothFunctions E₂) mixedMap
      (fun f ↦ (show ContDiff ℝ ∞ f.val from f.property).comp h)
      (increment (mixedMap 0) 0) = coordinate 0 * coordinate 1 := by
  apply Subtype.ext
  funext y
  change (mixedMap y - mixedMap 0) 0 = (y - 0) 0 * (y - 0) 1
  rw [PiLp.sub_apply, sub_zero]
  change (3 + y 0 * y 1) - (3 + (0 : E₂) 0 * (0 : E₂) 1) = _
  simp

/-- The native smooth quotient pullback replaces the target increment at the nonzero
image point by the mixed product of the two source increments. -/
example (k : ℕ) :
    smoothQuotientPullback mixedMap_smooth (0 : E₂) k
      (Ideal.Quotient.mk _ (increment (mixedMap 0) 0)) =
        Ideal.Quotient.mk (coordinateIdeal (0 : E₂) ^ (k + 1))
          (coordinate 0 * coordinate 1) := by
  rw [smoothQuotientPullback_mk, mixedMap_increment mixedMap_smooth]

private abbrev mixed : MvPolynomial (Fin 2) ℝ := X 0 * X 1

private theorem mixed_class_ne_zero :
    (Ideal.Quotient.mk (idealOfVars (Fin 2) ℝ ^ 3) mixed : TaylorQuotient 2 2) ≠ 0 := by
  intro h
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp h
  have heq : mixed = monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) 1 := by
    simp only [mixed, X, monomial_mul_monomial, one_mul]
  rw [heq, monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero] at hm
  norm_num [Finsupp.degree_single] at hm

/-- Substitution on the actual order-two polynomial quotient keeps the nonzero mixed term.
The constant `3` from the image point is not part of the coordinate increment. -/
example : taylorQuotientPullback mixedMap_smooth (0 : E₂) 2 (Ideal.Quotient.mk _ (X 0)) =
    Ideal.Quotient.mk _ mixed ∧
    taylorQuotientPullback mixedMap_smooth (0 : E₂) 2 (Ideal.Quotient.mk _ (X 0)) ≠ 0 := by
  have h : taylorQuotientPullback mixedMap_smooth (0 : E₂) 2 (Ideal.Quotient.mk _ (X 0)) =
      Ideal.Quotient.mk _ mixed := by
    rw [taylorQuotientPullback_mk, aeval_X, mixedMap_increment mixedMap_smooth]
    simp [map_mul]
  exact ⟨h, h.symm ▸ mixed_class_ne_zero⟩

/-- A polynomial representative retains its scalar coefficients while its variable is
replaced by the mixed coordinate increment. -/
example : taylorQuotientPullback mixedMap_smooth (0 : E₂) 2
    (Ideal.Quotient.mk _ (C 2 * X 0 + 1)) = Ideal.Quotient.mk _ (C 2 * mixed + 1) := by
  rw [taylorQuotientPullback_mk, map_add, map_mul, aeval_C, aeval_X, map_one,
    mixedMap_increment mixedMap_smooth]
  change algebraMap ℝ (TaylorQuotient 2 2) 2 * _ + 1 = _
  rw [← (Ideal.Quotient.mkₐ ℝ (idealOfVars (Fin 2) ℝ ^ 3)).commutes (2 : ℝ)]
  simp only [Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.algebraMap_eq, map_add, map_mul,
    map_one, taylorAlgHom_increment, mixed]

/-- The same variable maps to zero at order one; the mixed term has degree two. -/
example : taylorQuotientPullback mixedMap_smooth (0 : E₂) 1 (Ideal.Quotient.mk _ (X 0)) =
    0 := by
  rw [taylorQuotientPullback_X, mixedMap_increment mixedMap_smooth, map_mul,
    taylorAlgHom_increment, taylorAlgHom_increment, ← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_two]
  exact Ideal.mul_mem_mul Ideal.mem_span_range_self Ideal.mem_span_range_self

end SmoothTaylorSubstitutionTest
