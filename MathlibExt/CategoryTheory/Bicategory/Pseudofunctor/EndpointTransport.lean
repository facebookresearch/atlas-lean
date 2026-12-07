/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import MathlibExt.CategoryTheory.Bicategory.EqToHom
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransExt
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic

/-!
# Endpoint transport for strong transformations and modifications

Complete strong transformations, modifications, and their isomorphisms are
transported only after their endpoint indices have been identified. Component
projection first compares values in one typed fiber; no category-dictionary
equality or strict unit law is imposed.

The full equality-boundary transport Iso is also evaluated at an object.

The forward component proof is adapted from the recovered
Pseudofunctor.StrongTrans.Hom.transportIsoOfHEq_hom_app_heq formalization in
MathlibExt/CategoryTheory/Bicategory/Pseudofunctor/StrongTransExt.lean.
This module isolates that existing proof from the extensionality core.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
variable {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The canonical modification category on explicit `StrongTrans` types.
This exported scoped bridge supports the raw endpoints of transported isomorphisms. -/
scoped instance homCategoryOfStrongTrans {F' G' : Pseudofunctor B C} :
    Category (StrongTrans F' G') := homCategory

/-- The same category dictionary for the local endpoint-transport proofs. -/
local instance homCategoryLocal {F' G' : Pseudofunctor B C} :
    Category (StrongTrans F' G') := homCategory

/-- Transport a complete strong transformation along endpoint equalities. -/
def transportEndpoints
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    (eta : StrongTrans F1 G1) : StrongTrans F0 G0 := by
  cases hF
  cases hG
  exact eta

/-- The complete original transformation is retained by transport. -/
theorem transportEndpoints_heq
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    (eta : StrongTrans F1 G1) :
    HEq eta (transportEndpoints hF hG eta) := by
  cases hF
  cases hG
  rfl

/-- Object components of the endpoint transport. -/
theorem transportEndpoints_app_heq
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    (eta : StrongTrans F1 G1) (a : B) :
    HEq (eta.app a) ((transportEndpoints hF hG eta).app a) := by
  cases hF
  cases hG
  rfl

/-- A literal dependent rewrite uses the same transport value. -/
theorem transportEndpoints_eq_rw
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    (eta : StrongTrans F1 G1) :
    (show StrongTrans F0 G0 from by
      rw [hF, hG]
      exact eta) = transportEndpoints hF hG eta := by
  cases hF
  cases hG
  rfl

/-- Project a whole heterogeneous equality after identifying its endpoints. -/
theorem app_heq_of_endpoint_eqs
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta : StrongTrans F0 G0} (theta : StrongTrans F1 G1)
    (hEta : HEq eta theta) (a : B) : HEq (eta.app a) (theta.app a) := by
  let theta0 : StrongTrans F0 G0 := transportEndpoints hF hG theta
  have hTheta0 : HEq theta theta0 := transportEndpoints_heq hF hG theta
  have hEtaTheta0 : HEq eta theta0 := hEta.trans hTheta0
  have hEq : eta = theta0 := eq_of_heq hEtaTheta0
  have hAppEq : eta.app a = theta0.app a :=
    congrArg (fun z : StrongTrans F0 G0 => z.app a) hEq
  have hTransport : HEq (theta.app a) (theta0.app a) :=
    transportEndpoints_app_heq hF hG theta a
  exact (heq_of_eq hAppEq).trans hTransport.symm

namespace Hom

/-- Transport a modification only after identifying all four indices. -/
def transportEndpoints
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 theta0 : StrongTrans F0 G0}
    {eta1 theta1 : StrongTrans F1 G1}
    (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
    (Gamma : StrongTrans.Hom eta1 theta1) :
    StrongTrans.Hom eta0 theta0 := by
  cases hF
  cases hG
  have hEtaEq : eta0 = eta1 := eq_of_heq hEta
  have hThetaEq : theta0 = theta1 := eq_of_heq hTheta
  cases hEtaEq
  cases hThetaEq
  exact Gamma

/-- Modification transport retains the whole value. -/
theorem transportEndpoints_heq
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 theta0 : StrongTrans F0 G0}
    {eta1 theta1 : StrongTrans F1 G1}
    (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
    (Gamma : StrongTrans.Hom eta1 theta1) :
    HEq Gamma (transportEndpoints hF hG hEta hTheta Gamma) := by
  cases hF
  cases hG
  have hEtaEq : eta0 = eta1 := eq_of_heq hEta
  have hThetaEq : theta0 = theta1 := eq_of_heq hTheta
  cases hEtaEq
  cases hThetaEq
  rfl

/-- Components of a modification transported through all four indices. -/
theorem transportEndpoints_app_heq
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 theta0 : StrongTrans F0 G0}
    {eta1 theta1 : StrongTrans F1 G1}
    (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
    (Gamma : StrongTrans.Hom eta1 theta1) (a : B) :
    HEq (Gamma.as.app a)
      ((transportEndpoints hF hG hEta hTheta Gamma).as.app a) := by
  cases hF
  cases hG
  have hEtaEq : eta0 = eta1 := eq_of_heq hEta
  have hThetaEq : theta0 = theta1 := eq_of_heq hTheta
  cases hEtaEq
  cases hThetaEq
  rfl

/-- Safely evaluate a whole modification HEq after endpoint transport. -/
theorem app_heq_of_endpoint_eqs
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 theta0 : StrongTrans F0 G0}
    {eta1 theta1 : StrongTrans F1 G1}
    (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
    {Gamma0 : StrongTrans.Hom eta0 theta0}
    (Gamma1 : StrongTrans.Hom eta1 theta1)
    (hGamma : HEq Gamma0 Gamma1) (a : B) :
    HEq (Gamma0.as.app a) (Gamma1.as.app a) := by
  let Gamma1' : StrongTrans.Hom eta0 theta0 :=
    transportEndpoints hF hG hEta hTheta Gamma1
  have hTransport : HEq Gamma1 Gamma1' :=
    transportEndpoints_heq hF hG hEta hTheta Gamma1
  have hSame : HEq Gamma0 Gamma1' := hGamma.trans hTransport
  have hEq : Gamma0 = Gamma1' := eq_of_heq hSame
  have hAppEq : Gamma0.as.app a = Gamma1'.as.app a :=
    congrArg (fun z : StrongTrans.Hom eta0 theta0 => z.as.app a) hEq
  have hAppTransport : HEq (Gamma1.as.app a) (Gamma1'.as.app a) :=
    transportEndpoints_app_heq hF hG hEta hTheta Gamma1 a
  exact (heq_of_eq hAppEq).trans hAppTransport.symm

end Hom

/-- Transport an Iso in the native modification category through all indices. -/
def transportIsoEndpoints
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 theta0 : StrongTrans F0 G0}
    {eta1 theta1 : StrongTrans F1 G1}
    (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
    (X1 : eta1 ≅ theta1) : eta0 ≅ theta0 := by
  cases hF
  cases hG
  have hEtaEq : eta0 = eta1 := eq_of_heq hEta
  have hThetaEq : theta0 = theta1 := eq_of_heq hTheta
  cases hEtaEq
  cases hThetaEq
  exact X1

/-- Iso transport retains the complete Iso. -/
theorem transportIsoEndpoints_heq
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 theta0 : StrongTrans F0 G0}
    {eta1 theta1 : StrongTrans F1 G1}
    (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
    (X1 : eta1 ≅ theta1) :
    HEq X1 (transportIsoEndpoints hF hG hEta hTheta X1) := by
  cases hF
  cases hG
  have hEtaEq : eta0 = eta1 := eq_of_heq hEta
  have hThetaEq : theta0 = theta1 := eq_of_heq hTheta
  cases hEtaEq
  cases hThetaEq
  rfl

/-- The transported hom modification. -/
theorem transportIsoEndpoints_hom_heq
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 theta0 : StrongTrans F0 G0}
    {eta1 theta1 : StrongTrans F1 G1}
    (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
    (X1 : eta1 ≅ theta1) :
    HEq X1.hom (transportIsoEndpoints hF hG hEta hTheta X1).hom := by
  cases hF
  cases hG
  have hEtaEq : eta0 = eta1 := eq_of_heq hEta
  have hThetaEq : theta0 = theta1 := eq_of_heq hTheta
  cases hEtaEq
  cases hThetaEq
  rfl

/-- Project a complete Iso HEq only after all dependent indices agree. -/
theorem iso_hom_heq_of_endpoint_eqs
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 theta0 : StrongTrans F0 G0}
    {eta1 theta1 : StrongTrans F1 G1}
    (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
    {X0 : eta0 ≅ theta0} (X1 : eta1 ≅ theta1)
    (hX : HEq X0 X1) : HEq X0.hom X1.hom := by
  let X1' : eta0 ≅ theta0 :=
    transportIsoEndpoints hF hG hEta hTheta X1
  have hTransport : HEq X1 X1' :=
    transportIsoEndpoints_heq hF hG hEta hTheta X1
  have hSame : HEq X0 X1' := hX.trans hTransport
  have hEq : X0 = X1' := eq_of_heq hSame
  have hHomEq : X0.hom = X1'.hom :=
    congrArg (fun X : eta0 ≅ theta0 => X.hom) hEq
  have hHomTransport : HEq X1.hom X1'.hom :=
    transportIsoEndpoints_hom_heq hF hG hEta hTheta X1
  exact (heq_of_eq hHomEq).trans hHomTransport.symm

/-- Object component of the transported hom-modification comparison. -/
theorem iso_hom_app_heq_of_endpoint_eqs
    {F0 F1 G0 G1 : Pseudofunctor B C}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 theta0 : StrongTrans F0 G0}
    {eta1 theta1 : StrongTrans F1 G1}
    (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
    {X0 : eta0 ≅ theta0} (X1 : eta1 ≅ theta1)
    (hX : HEq X0 X1) (a : B) :
    HEq (X0.hom.as.app a) (X1.hom.as.app a) := by
  have hHom : HEq X0.hom X1.hom :=
    iso_hom_heq_of_endpoint_eqs hF hG hEta hTheta X1 hX
  exact Hom.app_heq_of_endpoint_eqs
    hF hG hEta hTheta X1.hom hHom a

/-- Object component of the hom of the full forward endpoint-transport Iso for
strong transformations. -/
theorem Hom.transportIsoOfHEq_hom_app_heq
    {F₀ F₁ G₀ G₁ : Pseudofunctor B C} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {x : StrongTrans F₀ F₁} {y : StrongTrans G₀ G₁}
    (hx : x = eqToHom hF) (hy : y = eqToHom hG)
    {l flat : StrongTrans F₀ G₀} {r : StrongTrans F₁ G₁}
    (core : l ≅ flat) (hk : HEq flat r) (a : B) :
    HEq ((Bicategory.transportIsoOfHEq hF hG hx hy core hk).hom.as.app a)
      ((ρ_ (l.app a)).hom ≫ core.hom.as.app a ≫ (λ_ (flat.app a)).inv) := by
  cases hF
  cases hG
  change x = 𝟙 F₀ at hx
  change y = 𝟙 G₀ at hy
  cases hx
  cases hy
  cases hk
  apply heq_of_eq
  dsimp [Bicategory.transportIsoOfHEq, Bicategory.isoCompEqToHomOfHEq]
  simp only [homCategory_comp_as_app,
    Iso.refl_hom, StrongTrans.comp_app,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    whiskerLeft_as_app, whiskerRight_as_app,
    rightUnitor_hom_as_app, leftUnitor_inv_as_app]
  have hIdF : (CategoryStruct.id (𝟙 F₀) : Hom (𝟙 F₀) (𝟙 F₀)).as.app a = 𝟙 _ := rfl
  have hIdG : (CategoryStruct.id (𝟙 G₀) : Hom (𝟙 G₀) (𝟙 G₀)).as.app a = 𝟙 _ := rfl
  simp only [hIdF, hIdG]
  bicategory

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

/-- Left whiskering preserves whole strong-transformation HEq after explicit
equalities identify both pseudofunctor endpoints. -/
theorem pfWhiskerLeft_heq_of_endpoint_eqs
    (F : Pseudofunctor A B)
    {G0 G1 H0 H1 : Pseudofunctor B C}
    (hG : G0 = G1) (hH : H0 = H1)
    {eta0 : StrongTrans G0 H0} (eta1 : StrongTrans G1 H1)
    (hEta : HEq eta0 eta1) :
    HEq (pfWhiskerLeft F eta0) (pfWhiskerLeft F eta1) := by
  cases hG
  cases hH
  have hEtaEq : eta0 = eta1 := eq_of_heq hEta
  cases hEtaEq
  rfl

/-- Right whiskering preserves whole strong-transformation HEq after explicit
equalities identify both pseudofunctor endpoints. -/
theorem pfWhiskerRight_heq_of_endpoint_eqs
    {F0 F1 G0 G1 : Pseudofunctor A B}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 : StrongTrans F0 G0} (eta1 : StrongTrans F1 G1)
    (hEta : HEq eta0 eta1) (H : Pseudofunctor B C) :
    HEq (pfWhiskerRight eta0 H) (pfWhiskerRight eta1 H) := by
  cases hF
  cases hG
  have hEtaEq : eta0 = eta1 := eq_of_heq hEta
  cases hEtaEq
  rfl

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA wC vA vC uA uC

/-- Equality-induced strong transformations have the original identity component
after their freely supplied pseudofunctor endpoint equality is eliminated. -/
theorem eqToHom_pf_app_heq
    {A : Type uA} [instA : Bicategory.{wA, vA} A]
    {C : Type uC} [instC : Bicategory.{wC, vC} C]
    {P Q : A ⥤ᵖ C} (e : P = Q) (a : A) :
    HEq
      (@StrongTrans.app A instA C instC P Q
        (@eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) P Q e) a)
      (@CategoryStruct.id C instC.toCategoryStruct (P.obj a)) := by
  cases e
  exact HEq.rfl

/-- Native point data of the weak equality-path split, at freely quantified PF endpoints. -/
theorem eqToHomTransIso_point_data
    {A : Type uA} [instA : Bicategory.{wA, vA} A]
    {C : Type uC} [instC : Bicategory.{wC, vC} C]
    (P Q R : A ⥤ᵖ C) (e : P = Q) (e' : Q = R) (a : A) :
    let q0 : @StrongTrans A instA C instC P Q :=
      @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) P Q e
    let q1 : @StrongTrans A instA C instC Q R :=
      @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) Q R e'
    let q : @StrongTrans A instA C instC P R :=
      @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC)
        P R (e.trans e')
    let raw : @StrongTrans A instA C instC P R :=
      @StrongTrans.vcomp A instA C instC P Q R q0 q1
    let nativePF : Bicategory (A ⥤ᵖ C) := inferInstance
    let HC : Category (@StrongTrans A instA C instC P R) :=
      @StrongTrans.homCategory A instA C instC P R
    let X : @Iso (@StrongTrans A instA C instC P R) HC q raw :=
      @Bicategory.eqToHomTransIso (A ⥤ᵖ C) nativePF P Q R e e'
    HEq (q.app a) (𝟙 (P.obj a)) ∧
      HEq (raw.app a) (𝟙 (P.obj a) ≫ 𝟙 (P.obj a)) ∧
      HEq ((@Iso.hom (@StrongTrans A instA C instC P R) HC q raw X).as.app a)
        (λ_ (𝟙 (P.obj a))).inv := by
  cases e
  cases e'
  dsimp only
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor.StrongTrans

open _root_.CategoryTheory.Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wA wB vA vB uA uB

public theorem eqToHom_pf_naturalityIso_heq
    {A : Type uA} [instA : Bicategory.{wA, vA} A]
    {B : Type uB} [instB : Bicategory.{wB, vB} B]
    (P Q : @Pseudofunctor A instA B instB) (e : P = Q)
    {a0 a1 : A} (f : a0 ⟶ a1) :
    let q : @StrongTrans A instA B instB P Q :=
      @eqToHom (@Pseudofunctor A instA B instB)
        (@StrongTrans.categoryStruct A instA B instB) P Q e
    let rawHom := @Quiver.Hom B instB.toCategoryStruct.toQuiver (P.obj a0) (Q.obj a1)
    let rawCat : Category rawHom :=
      @Bicategory.homCategory B instB (P.obj a0) (Q.obj a1)
    let rawSource : rawHom := P.map f ≫ q.app a1
    let rawTarget : rawHom := q.app a0 ≫ Q.map f
    let rawIso : @Iso rawHom rawCat rawSource rawTarget :=
      @StrongTrans.naturality A instA B instB P Q q a0 a1 f
    let targetHom := @Quiver.Hom B instB.toCategoryStruct.toQuiver (P.obj a0) (P.obj a1)
    let targetCat : Category targetHom :=
      @Bicategory.homCategory B instB (P.obj a0) (P.obj a1)
    let targetSource : targetHom := P.map f ≫ 𝟙 (P.obj a1)
    let targetTarget : targetHom := 𝟙 (P.obj a0) ≫ P.map f
    let targetIso : @Iso targetHom targetCat targetSource targetTarget :=
      (ρ_ (P.map f)) ≪≫ (λ_ (P.map f)).symm
    HEq rawIso targetIso := by
  -- P/Q/e were freely quantified above. No caller's computed path is eliminated here.
  cases e
  exact HEq.rfl

end CategoryTheory.Pseudofunctor.StrongTrans
