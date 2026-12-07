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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
import Batteries.Tactic.Lint

/-!
# Whole endpoint transport clients

Exercise arbitrary endpoint equalities and whole transformation/modification
HEqs, rather than reflexivity-only transports. The symbolic identity-shaped
client is the indexed projection needed by the Bicat associator unit proof.
-/

namespace CategoryTheory.Pseudofunctor.StrongTrans.EndpointTransportTests

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

local instance homCategoryLocal {F G : Pseudofunctor A B} :
    Category (StrongTrans F G) := StrongTrans.homCategory

section Values

variable {F0 F1 G0 G1 : Pseudofunctor A B}
variable (hF : F0 = F1) (hG : G0 = G1) (eta : StrongTrans F1 G1)

example : StrongTrans F0 G0 := transportEndpoints hF hG eta

example : HEq eta (transportEndpoints hF hG eta) :=
  transportEndpoints_heq hF hG eta

example (a : A) :
    HEq (eta.app a) ((transportEndpoints hF hG eta).app a) :=
  transportEndpoints_app_heq hF hG eta a

example :
    (show StrongTrans F0 G0 from by rw [hF, hG]; exact eta) =
      transportEndpoints hF hG eta :=
  transportEndpoints_eq_rw hF hG eta

example {theta : StrongTrans F0 G0} (h : HEq theta eta) (a : A) :
    HEq (theta.app a) (eta.app a) :=
  app_heq_of_endpoint_eqs hF hG eta h a

end Values

section Modifications

variable {F0 F1 G0 G1 : Pseudofunctor A B}
variable {eta0 theta0 : StrongTrans F0 G0} {eta1 theta1 : StrongTrans F1 G1}
variable (hF : F0 = F1) (hG : G0 = G1)
variable (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
variable (Gamma1 : StrongTrans.Hom eta1 theta1)

example : StrongTrans.Hom eta0 theta0 :=
  StrongTrans.Hom.transportEndpoints hF hG hEta hTheta Gamma1

example : HEq Gamma1
    (StrongTrans.Hom.transportEndpoints hF hG hEta hTheta Gamma1) :=
  StrongTrans.Hom.transportEndpoints_heq hF hG hEta hTheta Gamma1

example (a : A) : HEq (Gamma1.as.app a)
    ((StrongTrans.Hom.transportEndpoints hF hG hEta hTheta Gamma1).as.app a) :=
  StrongTrans.Hom.transportEndpoints_app_heq hF hG hEta hTheta Gamma1 a

example {Gamma0 : StrongTrans.Hom eta0 theta0}
    (hGamma : HEq Gamma0 Gamma1) (a : A) :
    HEq (Gamma0.as.app a) (Gamma1.as.app a) :=
  StrongTrans.Hom.app_heq_of_endpoint_eqs hF hG hEta hTheta Gamma1 hGamma a

end Modifications

section Isomorphisms

variable {F0 F1 G0 G1 : Pseudofunctor A B}
variable {eta0 theta0 : StrongTrans F0 G0} {eta1 theta1 : StrongTrans F1 G1}
variable (hF : F0 = F1) (hG : G0 = G1)
variable (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1)
variable (X1 : eta1 ≅ theta1)

example : eta0 ≅ theta0 := transportIsoEndpoints hF hG hEta hTheta X1

example : HEq X1 (transportIsoEndpoints hF hG hEta hTheta X1) :=
  transportIsoEndpoints_heq hF hG hEta hTheta X1

example : HEq X1.hom (transportIsoEndpoints hF hG hEta hTheta X1).hom :=
  transportIsoEndpoints_hom_heq hF hG hEta hTheta X1

example {X0 : eta0 ≅ theta0} (hX : HEq X0 X1) : HEq X0.hom X1.hom :=
  iso_hom_heq_of_endpoint_eqs hF hG hEta hTheta X1 hX

example {X0 : eta0 ≅ theta0} (hX : HEq X0 X1) (a : A) :
    HEq (X0.hom.as.app a) (X1.hom.as.app a) :=
  iso_hom_app_heq_of_endpoint_eqs hF hG hEta hTheta X1 hX a

end Isomorphisms

section IdentityShape

variable {K : Pseudofunctor A B} {s0 s1 s2 : StrongTrans K K}

example (hs0 : s0 = s1) (gamma : StrongTrans.Hom s0 s1)
    (delta : StrongTrans.Hom s1 s2)
    (hWhole : HEq
      (@CategoryStruct.comp (StrongTrans K K)
        (StrongTrans.homCategory (F := K) (G := K)).toCategoryStruct
        s0 s1 s2 gamma delta) delta) (a : A) :
    HEq
      ((@CategoryStruct.comp (StrongTrans K K)
        (StrongTrans.homCategory (F := K) (G := K)).toCategoryStruct
        s0 s1 s2 gamma delta).as.app a)
      (delta.as.app a) :=
  StrongTrans.Hom.app_heq_of_endpoint_eqs
    (F0 := K) (F1 := K) (G0 := K) (G1 := K)
    (eta0 := s0) (theta0 := s2) (eta1 := s1) (theta1 := s2)
    (Gamma0 := @CategoryStruct.comp (StrongTrans K K)
      (StrongTrans.homCategory (F := K) (G := K)).toCategoryStruct
      s0 s1 s2 gamma delta)
    (rfl : K = K) (rfl : K = K) (heq_of_eq hs0) HEq.rfl delta hWhole a

end IdentityShape

end CategoryTheory.Pseudofunctor.StrongTrans.EndpointTransportTests

#check @CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints
#check @CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_heq
#check @CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_app_heq
#check @CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_eq_rw
#check @CategoryTheory.Pseudofunctor.StrongTrans.app_heq_of_endpoint_eqs
#check @CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportEndpoints
#check @CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportEndpoints_heq
#check @CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportEndpoints_app_heq
#check @CategoryTheory.Pseudofunctor.StrongTrans.Hom.app_heq_of_endpoint_eqs
#check @CategoryTheory.Pseudofunctor.StrongTrans.transportIsoEndpoints
#check @CategoryTheory.Pseudofunctor.StrongTrans.transportIsoEndpoints_heq
#check @CategoryTheory.Pseudofunctor.StrongTrans.transportIsoEndpoints_hom_heq
#check @CategoryTheory.Pseudofunctor.StrongTrans.iso_hom_heq_of_endpoint_eqs
#check @CategoryTheory.Pseudofunctor.StrongTrans.iso_hom_app_heq_of_endpoint_eqs
#check @CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportIsoOfHEq_hom_app_heq

#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_app_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_eq_rw
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.app_heq_of_endpoint_eqs
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportEndpoints
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportEndpoints_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportEndpoints_app_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.Hom.app_heq_of_endpoint_eqs
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportIsoEndpoints
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportIsoEndpoints_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportIsoEndpoints_hom_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.iso_hom_heq_of_endpoint_eqs
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.iso_hom_app_heq_of_endpoint_eqs
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportIsoOfHEq_hom_app_heq

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[
    ``CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints,
    ``CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_heq,
    ``CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_app_heq,
    ``CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_eq_rw,
    ``CategoryTheory.Pseudofunctor.StrongTrans.app_heq_of_endpoint_eqs,
    ``CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportEndpoints,
    ``CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportEndpoints_heq,
    ``CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportEndpoints_app_heq,
    ``CategoryTheory.Pseudofunctor.StrongTrans.Hom.app_heq_of_endpoint_eqs,
    ``CategoryTheory.Pseudofunctor.StrongTrans.transportIsoEndpoints,
    ``CategoryTheory.Pseudofunctor.StrongTrans.transportIsoEndpoints_heq,
    ``CategoryTheory.Pseudofunctor.StrongTrans.transportIsoEndpoints_hom_heq,
    ``CategoryTheory.Pseudofunctor.StrongTrans.iso_hom_heq_of_endpoint_eqs,
    ``CategoryTheory.Pseudofunctor.StrongTrans.iso_hom_app_heq_of_endpoint_eqs,
    ``CategoryTheory.Pseudofunctor.StrongTrans.Hom.transportIsoOfHEq_hom_app_heq]
  if declarations.size != 15 || declarations.toList.eraseDups.length != 15 then
    throwError "endpoint owner audit requires fourteen new declarations and one existing getter"
  for declarationName in declarations do
    let axioms ← Lean.collectAxioms declarationName
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"endpoint owner audit: {declarations.size} passed"

namespace CategoryTheory.Pseudofunctor.EndpointTransportPointTests

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA wC vA vC uA uC

-- Freely quantified endpoint equality at six independent native universe levels.
example
    {A : Type uA} [instA : Bicategory.{wA, vA} A]
    {C : Type uC} [instC : Bicategory.{wC, vC} C]
    {P Q : A ⥤ᵖ C} (e : P = Q) (a : A) :
    HEq
      (@StrongTrans.app A instA C instC P Q
        (@eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) P Q e) a)
      (@CategoryStruct.id C instC.toCategoryStruct (P.obj a)) :=
  eqToHom_pf_app_heq e a

example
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
        (λ_ (𝟙 (P.obj a))).inv :=
  eqToHomTransIso_point_data P Q R e e' a

-- Reflexive endpoint paths still produce the native weak unitor split, not an identity Iso.
example
    {A : Type uA} [instA : Bicategory.{wA, vA} A]
    {C : Type uC} [instC : Bicategory.{wC, vC} C]
    (P : A ⥤ᵖ C) (a : A) :
    let nativePF : Bicategory (A ⥤ᵖ C) := inferInstance
    let I : @StrongTrans A instA C instC P P := @StrongTrans.id A instA C instC P
    let II : @StrongTrans A instA C instC P P :=
      @StrongTrans.vcomp A instA C instC P P P I I
    let HC : Category (@StrongTrans A instA C instC P P) :=
      @StrongTrans.homCategory A instA C instC P P
    let X : @Iso (@StrongTrans A instA C instC P P) HC I II :=
      @Bicategory.eqToHomTransIso (A ⥤ᵖ C) nativePF P P P rfl rfl
    let W : (𝟙 (P.obj a)) ≅ (𝟙 (P.obj a) ≫ 𝟙 (P.obj a)) :=
      @Pseudofunctor.modIsoApp A instA C instC P P I II X a
    W = (λ_ (𝟙 (P.obj a))).symm ∧ W.inv = (λ_ (𝟙 (P.obj a))).hom := by
  let nativePF : Bicategory (A ⥤ᵖ C) := inferInstance
  let I : @StrongTrans A instA C instC P P := @StrongTrans.id A instA C instC P
  let II : @StrongTrans A instA C instC P P :=
    @StrongTrans.vcomp A instA C instC P P P I I
  let HC : Category (@StrongTrans A instA C instC P P) :=
    @StrongTrans.homCategory A instA C instC P P
  let X : @Iso (@StrongTrans A instA C instC P P) HC I II :=
    @Bicategory.eqToHomTransIso (A ⥤ᵖ C) nativePF P P P rfl rfl
  dsimp only
  have h := eqToHomTransIso_point_data P P P rfl rfl a
  dsimp only at h
  have hWhole : Pseudofunctor.modIsoApp X a = (λ_ (𝟙 (P.obj a))).symm := by
    apply Iso.ext
    exact eq_of_heq h.2.2
  exact ⟨hWhole,
    congrArg (fun (J : (𝟙 (P.obj a)) ≅ (𝟙 (P.obj a) ≫ 𝟙 (P.obj a))) => J.inv) hWhole⟩

end CategoryTheory.Pseudofunctor.EndpointTransportPointTests

#check @CategoryTheory.Pseudofunctor.eqToHomTransIso_point_data
#print axioms CategoryTheory.Pseudofunctor.eqToHomTransIso_point_data

namespace CategoryTheory.Pseudofunctor.EndpointTransportWhiskeringTests

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

-- These native three-parent clients have nine genuinely independent levels.
example (F : Pseudofunctor A B)
    {G0 G1 H0 H1 : Pseudofunctor B C}
    (hG : G0 = G1) (hH : H0 = H1)
    {eta0 : StrongTrans G0 H0} (eta1 : StrongTrans G1 H1) (hEta : HEq eta0 eta1) :
    HEq (pfWhiskerLeft F eta0) (pfWhiskerLeft F eta1) :=
  pfWhiskerLeft_heq_of_endpoint_eqs F hG hH eta1 hEta

example {F0 F1 G0 G1 : Pseudofunctor A B}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 : StrongTrans F0 G0} (eta1 : StrongTrans F1 G1) (hEta : HEq eta0 eta1)
    (H : Pseudofunctor B C) :
    HEq (pfWhiskerRight eta0 H) (pfWhiskerRight eta1 H) :=
  pfWhiskerRight_heq_of_endpoint_eqs hF hG eta1 hEta H

end CategoryTheory.Pseudofunctor.EndpointTransportWhiskeringTests

#check @CategoryTheory.Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs
#check @CategoryTheory.Pseudofunctor.pfWhiskerRight_heq_of_endpoint_eqs
#print axioms CategoryTheory.Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs
#print axioms CategoryTheory.Pseudofunctor.pfWhiskerRight_heq_of_endpoint_eqs

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[
    ``CategoryTheory.Pseudofunctor.eqToHom_pf_app_heq,
    ``CategoryTheory.Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs,
    ``CategoryTheory.Pseudofunctor.pfWhiskerRight_heq_of_endpoint_eqs,
    ``CategoryTheory.Pseudofunctor.eqToHomTransIso_point_data]
  if declarations.size != 4 || declarations.toList.eraseDups.length != 4 then
    throwError "supplemental endpoint audit requires four distinct owners"
  for declarationName in declarations do
    let axioms ← Lean.collectAxioms declarationName
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"supplemental public endpoint audit: {declarations.size} passed"
