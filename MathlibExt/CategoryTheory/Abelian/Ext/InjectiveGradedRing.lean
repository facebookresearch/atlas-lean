/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.GradedRing
public import MathlibExt.Algebra.Homology.HomotopyCategory.InjectiveGradedRing
public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCocycleProduct

/-!
# An actual graded-ring comparison for a supplied injective resolution

The two native DirectSum rings have independent multiplication data: native Ext
composition on one side and the independently descended cocycle product on the other.
The component map first applies the native Ext cohomology chart and then the uniquely
earned augmentation lift. Its multiplication law is proved from the existing product
comparison. The degree-zero multiplicative bijection earns its unit law; no unit or
ring-isomorphism conclusion is an input.

The inverse uses the actual vanishing of negative self cohomology classes of the
supplied native injective resolution. Ext carrier and raw Hom universes stay separate.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CochainComplex HomComplex
open scoped DirectSum

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}

private noncomputable def endComponentAddEquiv (I : InjectiveResolution X) (n : ℕ) :
    Ext.{w} X X n ≃+ CohomologyClass I.cochainComplex I.cochainComplex (n : ℤ) :=
  I.extEquivCohomologyClass.trans
    (CohomologyClass.precompAddEquivOfQuasiIso (L := I.cochainComplex) I.ι' (n : ℤ)).symm

private theorem endComponentAddEquiv_comp (I : InjectiveResolution X)
    {a b c : ℕ} (α : Ext.{w} X X a) (β : Ext.{w} X X b) (h : a + b = c) :
    endComponentAddEquiv I c (α.comp β h) =
      (endComponentAddEquiv I a α).comp (endComponentAddEquiv I b β)
        (show (a : ℤ) + (b : ℤ) = c by omega) := by
  change CohomologyClass.liftClassOfQuasiIso I.ι'
      (I.extEquivCohomologyClass (α.comp β h)) =
    (CohomologyClass.liftClassOfQuasiIso I.ι' (I.extEquivCohomologyClass α)).comp
      (CohomologyClass.liftClassOfQuasiIso I.ι' (I.extEquivCohomologyClass β)) _
  apply (CohomologyClass.precomp_bijective_of_quasiIso
    (L := I.cochainComplex) I.ι' (c : ℤ)).injective
  rw [CohomologyClass.precomp_liftClassOfQuasiIso,
    CohomologyClass.precomp_product, CohomologyClass.precomp_liftClassOfQuasiIso]
  change I.extEquivCohomologyClass (α.comp β h) =
    cohomologyClassProduct I I (I.extEquivCohomologyClass α)
      (I.extEquivCohomologyClass β) (show (a : ℤ) + (b : ℤ) = c by omega)
  apply I.extEquivCohomologyClass.symm.injective
  simpa only [AddEquiv.symm_apply_apply] using
    (cohomologyClassProduct_ext I I (I.extEquivCohomologyClass α)
      (I.extEquivCohomologyClass β) h).symm

private noncomputable def zeroComponentRingEquiv (I : InjectiveResolution X) :
    Ext.{w} X X 0 ≃+* CohomologyClass I.cochainComplex I.cochainComplex 0 :=
  { endComponentAddEquiv I 0 with
    map_mul' := by
      intro α β
      change endComponentAddEquiv I 0 (β.comp α (zero_add 0)) =
        (endComponentAddEquiv I 0 β).comp (endComponentAddEquiv I 0 α) (zero_add 0)
      exact endComponentAddEquiv_comp I β α (zero_add 0) }

/-- The earned augmentation lift of the native degree-zero identity is the actual
identity class of the supplied injective model. The unit law follows from the proved
degree-zero multiplicative bijection. -/
theorem lift_ext_identity_eq_model_identity (I : InjectiveResolution X) :
    CohomologyClass.liftClassOfQuasiIso I.ι'
        (I.extEquivCohomologyClass (Ext.mk₀ (𝟙 X))) =
      CohomologyClass.mk (Cocycle.ofHom (𝟙 I.cochainComplex)) := by
  exact (zeroComponentRingEquiv I).map_one

/-- The ring map from the native graded self Ext ring to the integer-graded raw
cohomology endomorphism ring of a supplied injective resolution. Its unit and product
laws are earned before invoking native DirectSum.toSemiring. -/
noncomputable def gradedRingHom (I : InjectiveResolution X) :
    (⨁ n : ℕ, Ext.{w} X X n) →+*
      ⨁ z : ℤ, CohomologyClass I.cochainComplex I.cochainComplex z :=
  DirectSum.toSemiring
    (fun n =>
      (DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ)).comp (endComponentAddEquiv I n).toAddMonoidHom)
    (by
      change DirectSum.of _ 0 (endComponentAddEquiv I 0 (Ext.mk₀ (𝟙 X))) =
        DirectSum.of _ 0 (CohomologyClass.mk (Cocycle.ofHom (𝟙 I.cochainComplex)))
      exact congrArg (DirectSum.of _ 0) (I.lift_ext_identity_eq_model_identity))
    (by
      intro i j α β
      change DirectSum.of _ ((i + j : ℕ) : ℤ)
          (endComponentAddEquiv I (i + j) (β.comp α (add_comm j i))) =
        DirectSum.of _ (i : ℤ) (endComponentAddEquiv I i α) *
          DirectSum.of _ (j : ℤ) (endComponentAddEquiv I j β)
      rw [DirectSum.of_mul_of, endComponentAddEquiv_comp I β α (add_comm j i)]
      simp only [Nat.cast_add])

private theorem gradedRingHom_of_component (I : InjectiveResolution X) (n : ℕ)
    (α : Ext.{w} X X n) :
    gradedRingHom I (DirectSum.of (fun k : ℕ => Ext.{w} X X k) n α) =
      DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ) (endComponentAddEquiv I n α) := by
  simp only [gradedRingHom, DirectSum.toSemiring, DirectSum.toAddMonoid_of,
    AddMonoidHom.comp_apply]

/-- The homogeneous component of the ring comparison is the native Ext chart
followed by the augmentation lift earned from K-injective locality. -/
@[simp]
theorem gradedRingHom_of (I : InjectiveResolution X) (n : ℕ) (α : Ext.{w} X X n) :
    gradedRingHom I (DirectSum.of (fun k : ℕ => Ext.{w} X X k) n α) =
      DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ) (CohomologyClass.liftClassOfQuasiIso I.ι'
          (I.extEquivCohomologyClass α)) :=
  gradedRingHom_of_component I n α

private noncomputable def inverseComponent (I : InjectiveResolution X) :
    (z : ℤ) → CohomologyClass I.cochainComplex I.cochainComplex z →+
      ⨁ n : ℕ, Ext.{w} X X n
  | .ofNat n =>
    (DirectSum.of (fun k : ℕ => Ext.{w} X X k) n).comp
      (endComponentAddEquiv I n).symm.toAddMonoidHom
  | .negSucc _ => 0

private noncomputable def inverseAddHom (I : InjectiveResolution X) :
    (⨁ z : ℤ, CohomologyClass I.cochainComplex I.cochainComplex z) →+
      ⨁ n : ℕ, Ext.{w} X X n :=
  DirectSum.toAddMonoid (inverseComponent I)

private theorem inverseAddHom_left_inverse (I : InjectiveResolution X) :
    Function.LeftInverse (inverseAddHom I) (gradedRingHom I) := by
  intro x
  refine DirectSum.induction_on x (by simp) (fun n α => ?_)
    (fun x y hx hy => ?_)
  · rw [gradedRingHom_of_component]
    simp only [inverseAddHom, DirectSum.toAddMonoid_of, inverseComponent,
      AddMonoidHom.comp_apply, AddEquiv.symm_apply_apply]
  · rw [map_add, map_add, hx, hy]

private theorem inverseAddHom_right_inverse (I : InjectiveResolution X) :
    Function.RightInverse (inverseAddHom I) (gradedRingHom I) := by
  intro x
  refine DirectSum.induction_on x (by simp) (fun z σ => ?_)
    (fun x y hx hy => ?_)
  · cases z with
    | ofNat n =>
      simp only [inverseAddHom, DirectSum.toAddMonoid_of, inverseComponent,
        AddMonoidHom.comp_apply]
      rw [gradedRingHom_of_component, AddEquiv.apply_symm_apply]
    | negSucc n =>
      have hσ := I.endCohomologyClass_eq_zero_of_neg
        (n := Int.negSucc n) (by omega) σ
      simp only [hσ, map_zero]
  · rw [map_add, map_add, hx, hy]

/-- The graded-ring equivalence between native self Ext and raw self cohomology of
a supplied injective resolution. Negative raw components vanish by the native
extension-support theorem, rather than by an assumed output identification. -/
noncomputable def gradedRingEquiv (I : InjectiveResolution X) :
    (⨁ n : ℕ, Ext.{w} X X n) ≃+*
      ⨁ z : ℤ, CohomologyClass I.cochainComplex I.cochainComplex z where
  toFun := gradedRingHom I
  invFun := inverseAddHom I
  left_inv := inverseAddHom_left_inverse I
  right_inv := inverseAddHom_right_inverse I
  map_mul' := (gradedRingHom I).map_mul
  map_add' := (gradedRingHom I).map_add

/-- The ring equivalence retains the explicit computed homogeneous component map. -/
@[simp]
theorem gradedRingEquiv_of (I : InjectiveResolution X) (n : ℕ) (α : Ext.{w} X X n) :
    gradedRingEquiv I (DirectSum.of (fun k : ℕ => Ext.{w} X X k) n α) =
      DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ) (CohomologyClass.liftClassOfQuasiIso I.ι'
          (I.extEquivCohomologyClass α)) :=
  gradedRingHom_of I n α

end CategoryTheory.InjectiveResolution
