/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.QuasiIsoGradedTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveGradedEnd
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Actual projective comparison maps and native Ext transport

A supplied comparison map over an object isomorphism is a quasi-isomorphism
by its actual augmentation square. Its constructed inverse class maps to
the inverse object morphism in native Ext. Consequently the cohomology
transport agrees with native Ext transport and with the published canonical
resolution models. All comparison-map choices are independent without an
assumed comparison-result equality or a global resolution existence premise.
-/

@[expose] public section
noncomputable section

open CategoryTheory CochainComplex HomComplex Abelian

universe w v u

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X X' Y Y' Z : C} {P : ProjectiveResolution X} {P' : ProjectiveResolution X'}

/-- The actual augmentation square makes a comparison over an isomorphism a quasi-isomorphism. -/
instance Hom.quasiIso_hom'_of_isIso {f : X ⟶ X'} [IsIso f] (a : Hom P P' f) :
    QuasiIso a.hom' := by
  letI : QuasiIso (a.hom' ≫ P'.π') := by
    rw [a.hom'_comp_π']
    infer_instance
  exact quasiIso_of_comp_right a.hom' P'.π'

/-- Native projective comparison homotopies extend to the actual integer cochain maps. -/
def Hom.comparisonHomotopy {f : X ⟶ X'} (a a' : Hom P P' f) :
    Homotopy a.hom' a'.hom' :=
  (liftHomotopy f a.hom a'.hom a.hom_comp_π a'.hom_comp_π).extend
    ComplexShape.embeddingDownNat

/-- Every coefficient complex admits comparison-independent source transport. -/
theorem sourceQuasiIsoTransport_comparison_independent {f : X ⟶ X'} [IsIso f]
    (a a' : Hom P P' f) {T : CochainComplex C ℤ} {n : ℤ}
    (x : CohomologyClass P.cochainComplex T n) :
    CohomologyClass.sourceEquivOfQuasiIso a.hom' n x =
      CohomologyClass.sourceEquivOfQuasiIso a'.hom' n x :=
  CohomologyClass.sourceEquivOfQuasiIso_homotopy (a.comparisonHomotopy a') n x

variable [HasExt.{w} C]

/-- Every actual projective comparison represents the native object morphism in degree zero. -/
theorem gradedClassEquiv_of_hom {f : X ⟶ X'} (a : Hom P P' f) :
    P.gradedClassEquiv P' 0 (CohomologyClass.mk (Cocycle.ofHom a.hom')) = Ext.mk₀ f := by
  have h := P.gradedClassEquiv_postcomp P a 0
    (CohomologyClass.mk (Cocycle.ofHom (𝟙 P.cochainComplex)))
  have hid : (CohomologyClass.mk (Cocycle.ofHom (𝟙 P.cochainComplex))).postcomp a.hom' =
      CohomologyClass.mk (Cocycle.ofHom a.hom') :=
    CohomologyClass.precomp_id _
  rw [hid, gradedClassEquiv_id, Ext.mk₀_id_comp] at h
  exact h

/-- The actual inverse class represents the inverse object morphism, as a proved conclusion. -/
theorem gradedClassEquiv_inverseClass (e : X ≅ X') (a : Hom P P' e.hom) :
    P'.gradedClassEquiv P 0 (CohomologyClass.inverseClassOfQuasiIso a.hom') = Ext.mk₀ e.inv := by
  have h := P'.gradedClassEquiv_comp P P'
    (CohomologyClass.inverseClassOfQuasiIso a.hom')
    (CohomologyClass.mk (Cocycle.ofHom a.hom')) rfl
  rw [CohomologyClass.inverseClass_comp_hom, gradedClassEquiv_id,
    gradedClassEquiv_of_hom] at h
  have hi := congrArg (fun z : Ext.{w} X' X' 0 => z.comp (Ext.mk₀ e.inv) rfl) h
  rw [Ext.mk₀_id_comp, Ext.comp_assoc _ _ _ rfl rfl rfl, Ext.mk₀_comp_mk₀,
    e.hom_inv_id, Ext.comp_mk₀_id] at hi
  exact hi.symm

/-- Fixed coefficient transport is the native source-isomorphism action on Ext. -/
theorem fromCohomologyClass_source_quasiIso (e : X ≅ X') (a : Hom P P' e.hom)
    {n : ℕ} (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P'.fromCohomologyClass (CohomologyClass.sourceEquivOfQuasiIso a.hom' (n : ℤ) x) =
      (Ext.mk₀ e.inv).comp (P.fromCohomologyClass x) (zero_add n) := by
  change P'.fromCohomologyClass
      ((CohomologyClass.inverseClassOfQuasiIso a.hom').comp x (zero_add (n : ℤ))) = _
  rw [fromCohomologyClass_comp]
  change (P'.gradedClassEquiv P 0 (CohomologyClass.inverseClassOfQuasiIso a.hom')).comp
      (P.fromCohomologyClass x) (zero_add n) = _
  rw [gradedClassEquiv_inverseClass]

/-- Arbitrary actual coefficient maps remain natural after source comparison transport. -/
theorem fromCohomologyClass_source_quasiIso_postcomp (e : X ≅ X') (a : Hom P P' e.hom)
    {n : ℕ} (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ))
    (g : Y ⟶ Z) :
    P'.fromCohomologyClass
        (CohomologyClass.sourceEquivOfQuasiIso a.hom' (n : ℤ)
          (x.postcomp ((singleFunctor C 0).map g))) =
      ((Ext.mk₀ e.inv).comp (P.fromCohomologyClass x) (zero_add n)).comp
        (Ext.mk₀ g) (add_zero n) := by
  rw [CohomologyClass.sourceEquivOfQuasiIso_postcomp, fromCohomologyClass_postcomp,
    fromCohomologyClass_source_quasiIso]

variable {Q : ProjectiveResolution Y} {Q' : ProjectiveResolution Y'}

/-- Both actual resolution comparisons give the native two-sided Ext isomorphism transport. -/
theorem gradedClassEquiv_quasiIso_transport (e : X ≅ X') (f : Y ≅ Y')
    (a : Hom P P' e.hom) (b : Hom Q Q' f.hom) (n : ℕ)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    P'.gradedClassEquiv Q' n
        (CohomologyClass.coefficientEquivOfQuasiIso a.hom' b.hom' (n : ℤ) x) =
      ((Ext.mk₀ e.inv).comp (P.gradedClassEquiv Q n x) (zero_add n)).comp
        (Ext.mk₀ f.hom) (add_zero n) := by
  rw [CohomologyClass.coefficientEquivOfQuasiIso_apply, gradedClassEquiv_postcomp]
  change (P'.fromCohomologyClass
      ((CohomologyClass.sourceEquivOfQuasiIso a.hom' (n : ℤ) x).postcomp Q.π')).comp _ _ = _
  rw [← CohomologyClass.sourceEquivOfQuasiIso_postcomp,
    fromCohomologyClass_source_quasiIso]
  rfl

/-- Finite sums of actual comparison transports agree with native total Ext transport. -/
theorem gradedHomEquiv_quasiIso_transport (e : X ≅ X') (f : Y ≅ Y')
    (a : Hom P P' e.hom) (b : Hom Q Q' f.hom)
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom
      P.cochainComplex Q.cochainComplex) :
    P'.gradedHomEquiv Q'
        (CohomologyClass.gradedCoefficientEquivOfQuasiIso Int.ofNatHom.toAddMonoidHom
          a.hom' b.hom' x) = Ext.gradedHomIso e f (P.gradedHomEquiv Q x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n x =>
    rw [CohomologyClass.gradedCoefficientEquivOfQuasiIso_include,
      gradedHomEquiv_include, gradedClassEquiv_quasiIso_transport,
      gradedHomEquiv_include, Ext.gradedHomIso_include]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Actual identity-endpoint comparison maps agree with the canonical two-variable model change. -/
theorem gradedHomModelChange_eq_quasiIso_transport
    {P' : ProjectiveResolution X} {Q' : ProjectiveResolution Y}
    (a : Hom P P' (𝟙 X)) (b : Hom Q Q' (𝟙 Y))
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom
      P.cochainComplex Q.cochainComplex) :
    P.gradedHomModelChange Q P' Q' x =
      CohomologyClass.gradedCoefficientEquivOfQuasiIso Int.ofNatHom.toAddMonoidHom
        a.hom' b.hom' x := by
  apply (P'.gradedHomEquiv Q').injective
  change P'.gradedHomEquiv Q' ((P'.gradedHomEquiv Q').symm (P.gradedHomEquiv Q x)) = _
  rw [AddEquiv.apply_symm_apply,
    gradedHomEquiv_quasiIso_transport (Iso.refl X) (Iso.refl Y), Ext.gradedHomIso_refl]

/-- The canonical graded End model change is computed by every actual comparison map. -/
theorem gradedEndModelChange_eq_quasiIso_transport {P' : ProjectiveResolution X}
    (a : Hom P P' (𝟙 X)) (x : CohomologyClass.PositiveEnd P.cochainComplex) :
    P.gradedEndModelChange P' x =
      CohomologyClass.gradedEndEquivOfQuasiIso Int.ofNatHom.toAddMonoidHom a.hom' x :=
  gradedHomModelChange_eq_quasiIso_transport a a x

/-- All actual source and target comparison choices give the same transported class. -/
theorem gradedQuasiIsoTransport_comparison_independent (e : X ≅ X') (f : Y ≅ Y')
    (a a' : Hom P P' e.hom) (b b' : Hom Q Q' f.hom)
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom
      P.cochainComplex Q.cochainComplex) :
    CohomologyClass.gradedCoefficientEquivOfQuasiIso Int.ofNatHom.toAddMonoidHom
        a.hom' b.hom' x =
      CohomologyClass.gradedCoefficientEquivOfQuasiIso Int.ofNatHom.toAddMonoidHom
        a'.hom' b'.hom' x := by
  apply (P'.gradedHomEquiv Q').injective
  rw [gradedHomEquiv_quasiIso_transport, gradedHomEquiv_quasiIso_transport]

/-- A supplied reverse comparison computes the actual inverse class at identity endpoints. -/
theorem inverseClass_eq_reverse_comparison {P' : ProjectiveResolution X}
    (a : Hom P P' (𝟙 X)) (b : Hom P' P (𝟙 X)) :
    CohomologyClass.inverseClassOfQuasiIso a.hom' =
      CohomologyClass.mk (Cocycle.ofHom b.hom') := by
  apply (P'.gradedClassEquiv P 0).injective
  rw [gradedClassEquiv_inverseClass (Iso.refl X), gradedClassEquiv_of_hom]

end CategoryTheory.ProjectiveResolution
