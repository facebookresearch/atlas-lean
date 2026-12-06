/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Prod
import Mathlib.Basic.Real.Basic
import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

open CategoryTheory CommAlgCat

universe u v

section ArbitraryBase

variable {R : Type u} [CommRing R] (A : CommAlgCat.{v} R) (B : Reduced.{u, v} R)

example (f : A ⟶ B.obj) :
    (reductionUnit R).app A ≫ (((reductionAdjunction R).homEquiv A B).symm f).hom = f := by
  have h := ((reductionAdjunction R).homEquiv A B).apply_symm_apply f
  rw [Adjunction.homEquiv_unit, reductionAdjunction_unit] at h
  exact h

example (f : (reductionReflector R).obj A ⟶ B) :
    ((reductionAdjunction R).homEquiv A B).symm ((reductionUnit R).app A ≫ f.hom) = f := by
  have h := ((reductionAdjunction R).homEquiv A B).symm_apply_apply f
  rw [Adjunction.homEquiv_unit, reductionAdjunction_unit] at h
  exact h

end ArbitraryBase

private abbrev RealDual := CommAlgCat.of ℝ (DualNumber ℝ)

private theorem eps_ne_zero : (DualNumber.eps : DualNumber ℝ) ≠ 0 := by
  intro h
  have h' := congrArg TrivSqZeroExt.snd h
  exact one_ne_zero h'

example : ∃ x : RealDual, x ≠ 0 ∧ x ^ 2 = 0 ∧ (reductionUnit ℝ).app RealDual x = 0 := by
  refine ⟨DualNumber.eps, eps_ne_zero, DualNumber.eps_pow_two, ?_⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)

private abbrev Stage := CommAlgCat.of ℝ (DualNumber ℝ × DualNumber ℝ)

private def swapFactors : Stage ⟶ Stage :=
  CommAlgCat.ofHom ((AlgHom.snd ℝ (DualNumber ℝ) (DualNumber ℝ)).prod (AlgHom.fst ℝ _ _))

example :
    (reductionFunctor ℝ).map swapFactors (Ideal.Quotient.mk (nilradical Stage) (1, 0)) =
      Ideal.Quotient.mk (nilradical Stage) (0, 1) :=
  reductionMap_mk swapFactors _

example : (reductionFunctor ℝ).map swapFactors ≠ 𝟙 _ := by
  intro h
  have h' := congrArg (fun f : (reductionFunctor ℝ).obj Stage ⟶ _ ↦
    f (Ideal.Quotient.mk (nilradical Stage) (1, 0))) h
  change Ideal.Quotient.mk (nilradical Stage) (0, 1) =
    Ideal.Quotient.mk (nilradical Stage) (1, 0) at h'
  have hnil : IsNilpotent (((0, 1) : Stage) - (1, 0)) :=
    mem_nilradical.mp (Ideal.Quotient.eq.mp h')
  let scalar : Stage →ₐ[ℝ] ℝ := (TrivSqZeroExt.fstHom ℝ ℝ ℝ).comp (AlgHom.snd ℝ _ _)
  have hs : scalar (((0, 1) : Stage) - (1, 0)) = (1 : ℝ) := by
    rw [map_sub]
    change (1 : ℝ) - 0 = 1
    exact sub_zero _
  have hscalar := hnil.map scalar
  rw [hs] at hscalar
  exact one_ne_zero (IsReduced.eq_zero _ hscalar)
