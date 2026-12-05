/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Abelian.Ext.GradedRing
import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveGradedRing
import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCocycleProductSizeEquiv

/-!
# Graded-ring transport between native Ext carrier universes

The existing additive Ext size equivalence, in an actual common derived category,
preserves native composition and the degree-zero unit. These laws yield a ring map on
the native DirectSum rings. The earned injective-model ring comparison commutes with
that map; its raw Hom universe is unchanged. No new pointwise Ext carrier or small
intermediate-resolution Hom space is introduced.
-/

noncomputable section

universe u v wD w₁ w₂

open CategoryTheory CochainComplex HomComplex

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasDerivedCategory.{wD} C] [HasExt.{w₁} C] [HasExt.{w₂} C]

/-- The existing Ext size equivalence extends to an actual ring map on the native
graded self Ext rings, preserving the explicit native End product order. -/
noncomputable def gradedSizeRingHom (X : C) :
    (⨁ n : ℕ, Ext.{w₁} X X n) →+* ⨁ n : ℕ, Ext.{w₂} X X n :=
  DirectSum.toSemiring
    (fun n =>
      (DirectSum.of (fun k : ℕ => Ext.{w₂} X X k) n).comp
        (sizeEquiv.{wD, w₁, w₂, v, u} X X n).toAddMonoidHom)
    (by
      change DirectSum.of _ 0
          (sizeEquiv.{wD, w₁, w₂, v, u} X X 0 (mk₀.{w₁, v, u} (𝟙 X))) =
        DirectSum.of _ 0 (mk₀.{w₂, v, u} (𝟙 X))
      rw [sizeEquiv_mk₀.{wD, w₁, w₂, v, u}])
    (by
      intro i j α β
      change DirectSum.of _ (i + j)
          (sizeEquiv.{wD, w₁, w₂, v, u} X X (i + j)
            (β.comp α (add_comm j i))) =
        DirectSum.of _ i (sizeEquiv.{wD, w₁, w₂, v, u} X X i α) *
          DirectSum.of _ j (sizeEquiv.{wD, w₁, w₂, v, u} X X j β)
      rw [DirectSum.of_mul_of, sizeEquiv_comp.{wD, w₁, w₂, v, u}])

/-- A homogeneous Ext class changes carrier by the unchanged native additive size
equivalence in exactly its original grade. -/
@[simp]
theorem gradedSizeRingHom_of {X : C} (n : ℕ) (α : Ext.{w₁} X X n) :
    gradedSizeRingHom X (DirectSum.of (fun k : ℕ => Ext.{w₁} X X k) n α) =
      DirectSum.of (fun k : ℕ => Ext.{w₂} X X k) n
        (sizeEquiv.{wD, w₁, w₂, v, u} X X n α) := by
  simp only [gradedSizeRingHom, DirectSum.toSemiring, DirectSum.toAddMonoid_of,
    AddMonoidHom.comp_apply]

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasDerivedCategory.{wD} C] [HasExt.{w₁} C] [HasExt.{w₂} C] {X : C}

/-- The actual graded injective-model ring map is independent of the native Ext
carrier universe. The source size ring map and both computed component maps use the
same supplied resolution and its same raw Hom universe. -/
theorem gradedRingHom_sizeEquiv (I : InjectiveResolution X)
    (x : ⨁ n : ℕ, Ext.{w₁} X X n) :
    (show (⨁ n : ℕ, Ext.{w₂} X X n) →+*
        ⨁ z : ℤ, CohomologyClass I.cochainComplex I.cochainComplex z from I.gradedRingHom)
      ((show (⨁ n : ℕ, Ext.{w₁} X X n) →+* ⨁ n : ℕ, Ext.{w₂} X X n from
        Abelian.Ext.gradedSizeRingHom X) x) =
      (show (⨁ n : ℕ, Ext.{w₁} X X n) →+*
        ⨁ z : ℤ, CohomologyClass I.cochainComplex I.cochainComplex z from I.gradedRingHom) x := by
  refine DirectSum.induction_on x (by simp) (fun n α => ?_)
    (fun x y hx hy => ?_)
  · rw [Abelian.Ext.gradedSizeRingHom_of, gradedRingHom_of, gradedRingHom_of]
    have hE : I.extEquivCohomologyClass.{w₂, v, u}
        (Abelian.Ext.sizeEquiv.{wD, w₁, w₂, v, u} X X n α) =
        I.extEquivCohomologyClass.{w₁, v, u} α := by
      apply I.extEquivCohomologyClass.{w₂, v, u}.symm.injective
      simpa only [Equiv.symm_apply_apply] using
        I.extEquivCohomologyClass_symm_sizeEquiv.{wD, w₁, w₂, v, u}
          (I.extEquivCohomologyClass.{w₁, v, u} α)
    exact congrArg (fun σ =>
      DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ) (CohomologyClass.liftClassOfQuasiIso I.ι' σ)) hE
  · rw [map_add, map_add, map_add, hx, hy]

end CategoryTheory.InjectiveResolution
