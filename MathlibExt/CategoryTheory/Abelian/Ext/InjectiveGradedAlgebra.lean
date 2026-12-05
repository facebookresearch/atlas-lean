/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveGradedRing
import MathlibExt.CategoryTheory.Abelian.Ext.GradedAlgebra
import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexGradedAlgebra
import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexProductLinear
import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# Scalar-compatible graded comparisons for actual injective models

The native linear Ext cohomology equivalence and the uniquely earned augmentation
lift give a linear component map in the genuine Ext and Hom carrier universes.
Its scalar law upgrades the already proved graded ring map and ring equivalence to
native algebra maps. Both algebra structures use the existing native scalar modules;
neither the Ext product nor its carrier is transported from an expected outcome.
-/

noncomputable section

universe u v w uR

open CategoryTheory CochainComplex HomComplex

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}

section RingScalar

variable (R : Type uR) [Ring R] [Linear R C]

private noncomputable def endComponentLinearEquiv (I : InjectiveResolution X) (n : ℕ) :
    Ext.{w} X X n ≃ₗ[R] CohomologyClass I.cochainComplex I.cochainComplex (n : ℤ) :=
  (I.extLinearEquivCohomologyClass (R₀ := R)).trans
    { toAddEquiv :=
        (CohomologyClass.precompAddEquivOfQuasiIso (L := I.cochainComplex) I.ι' (n : ℤ)).symm
      map_smul' := by
        intro r σ
        exact CohomologyClass.liftClassOfQuasiIso_smul I.ι' r σ }

/-- The actual Ext chart followed by the earned augmentation lift respects scalars
in any native R-linear abelian category. Ext and raw Hom universes remain independent. -/
theorem lift_ext_smul (I : InjectiveResolution X) {n : ℕ} (r : R)
    (α : Ext.{w} X X n) :
    CohomologyClass.liftClassOfQuasiIso I.ι' (I.extEquivCohomologyClass (r • α)) =
      r • CohomologyClass.liftClassOfQuasiIso I.ι' (I.extEquivCohomologyClass α) :=
  (endComponentLinearEquiv R I n).map_smul r α

end RingScalar

section AlgebraScalar

variable (R : Type uR) [CommRing R] [Linear R C]

/-- The actual graded ring comparison is an R-algebra map. Its scalar compatibility
comes from the native linear Ext chart and the earned KI lift. -/
noncomputable def gradedAlgHom (I : InjectiveResolution X) :
    (⨁ n : ℕ, Ext.{w} X X n) →ₐ[R]
      ⨁ z : ℤ, CohomologyClass I.cochainComplex I.cochainComplex z :=
  { I.gradedRingHom with
    commutes' := by
      intro r
      rw [Abelian.Ext.graded_algebraMap R X r,
        CohomologyClass.graded_algebraMap R I.cochainComplex r,
        I.gradedRingHom_of]
      rw [lift_ext_smul R I r (Ext.mk₀ (𝟙 X)), I.lift_ext_identity_eq_model_identity] }

/-- The graded equivalence for a supplied injective resolution respects the native
scalar algebras. Its inverse is the already earned native ring inverse. -/
noncomputable def gradedAlgEquiv (I : InjectiveResolution X) :
    (⨁ n : ℕ, Ext.{w} X X n) ≃ₐ[R]
      ⨁ z : ℤ, CohomologyClass I.cochainComplex I.cochainComplex z :=
  { I.gradedRingEquiv with
    commutes' := (gradedAlgHom R I).commutes }

/-- The algebra comparison has the same computed homogeneous component as the
native graded ring comparison, using the actual augmentation lift. -/
@[simp]
theorem gradedAlgEquiv_of (I : InjectiveResolution X) (n : ℕ) (α : Ext.{w} X X n) :
    gradedAlgEquiv R I (DirectSum.of (fun k : ℕ => Ext.{w} X X k) n α) =
      DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ) (CohomologyClass.liftClassOfQuasiIso I.ι' (I.extEquivCohomologyClass α)) :=
  I.gradedRingEquiv_of n α

end AlgebraScalar

end CategoryTheory.InjectiveResolution
