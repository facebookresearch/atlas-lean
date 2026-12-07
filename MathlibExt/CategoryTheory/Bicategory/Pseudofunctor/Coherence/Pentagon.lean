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

public import Mathlib.CategoryTheory.EqToHom
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
import MathlibExt.CategoryTheory.Bicategory.HEq
import MathlibExt.CategoryTheory.Transport
import MathlibExt.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.WhiskeringEq
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange

/-!
# The right-first pentagon coherence of pseudofunctor composition

The three-factor associator source and the two-associator target are the
actual strong transformations between the left- and right-associated
composite pseudofunctors. A full modification isomorphism compares them.
Equality paths are composed with the native weak-bicategory
eqToHomTransIso, and whiskering comparisons retain the mapped identity
constraints.

All five bicategories have fifteen independent universe parameters.
The source component is the literal right-associated two-cap word, while
the target component is the composite of two identity one-cells. No
strict contraction of that target is imposed.

This bicategorical construction is independent of a chosen tricategory
Data instance. Data component bridges and outer naturality in the four
pseudofunctors are separate from the statements here.

Mathematical convention: Gurski Proposition 6.3.5, right-first Bicat*
as in Remark 6.3.2.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.BicatPentagon

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC wD wE vA vB vC vD vE uA uB uC uD uE

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]
variable {D : Type uD} [instD : Bicategory.{wD, vD} D]
variable {E : Type uE} [instE : Bicategory.{wE, vE} E]

/-- The literal three-factor right-first pentagon source. -/
def source (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) (I : D ⥤ᵖ E) :
    @StrongTrans A instA E instE (((F.comp G).comp H).comp I)
      (F.comp (G.comp (H.comp I))) := by
  let P : A ⥤ᵖ D := (F.comp G).comp H
  let P' : A ⥤ᵖ D := F.comp (G.comp H)
  let K : B ⥤ᵖ E := (G.comp H).comp I
  let K' : B ⥤ᵖ E := G.comp (H.comp I)
  let T0 : A ⥤ᵖ E := P.comp I
  let T1 : A ⥤ᵖ E := P'.comp I
  let T2 : A ⥤ᵖ E := F.comp K
  let T3 : A ⥤ᵖ E := F.comp K'
  let qP : @StrongTrans A instA D instD P P' :=
    @eqToHom (A ⥤ᵖ D) (@StrongTrans.categoryStruct A instA D instD) P P'
      (comp_assoc F G H)
  let qK : @StrongTrans B instB E instE K K' :=
    @eqToHom (B ⥤ᵖ E) (@StrongTrans.categoryStruct B instB E instE) K K'
      (comp_assoc G H I)
  let R : @StrongTrans A instA E instE T0 T1 :=
    hcomp qP (@StrongTrans.id D instD E instE I)
  let alpha : @StrongTrans A instA E instE T1 T2 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T1 T2
      (comp_assoc F (G.comp H) I)
  let L : @StrongTrans A instA E instE T2 T3 :=
    hcomp (@StrongTrans.id A instA B instB F) qK
  exact @StrongTrans.vcomp A instA E instE T0 T1 T3 R
    (@StrongTrans.vcomp A instA E instE T1 T2 T3 alpha L)

/-- The literal two-associator pentagon target. -/
def target (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) (I : D ⥤ᵖ E) :
    @StrongTrans A instA E instE (((F.comp G).comp H).comp I)
      (F.comp (G.comp (H.comp I))) := by
  let T0 : A ⥤ᵖ E := ((F.comp G).comp H).comp I
  let M : A ⥤ᵖ E := (F.comp G).comp (H.comp I)
  let T3 : A ⥤ᵖ E := F.comp (G.comp (H.comp I))
  let d0 : @StrongTrans A instA E instE T0 M :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T0 M
      (comp_assoc (F.comp G) H I)
  let d1 : @StrongTrans A instA E instE M T3 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) M T3
      (comp_assoc F G (H.comp I))
  exact @StrongTrans.vcomp A instA E instE T0 M T3 d0 d1

/-- The full native modification Iso from the actual pentagon source to target.
Naturality is inherited from genuine whiskering and equality-path ModIsos. -/
def modIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) (I : D ⥤ᵖ E) :
    @Iso
      (@StrongTrans A instA E instE (((F.comp G).comp H).comp I)
        (F.comp (G.comp (H.comp I))))
      (@StrongTrans.homCategory A instA E instE (((F.comp G).comp H).comp I)
        (F.comp (G.comp (H.comp I))))
      (source F G H I) (target F G H I) := by
  let nativeAE : Bicategory (A ⥤ᵖ E) := inferInstance
  let P : A ⥤ᵖ D := (F.comp G).comp H
  let P' : A ⥤ᵖ D := F.comp (G.comp H)
  let K : B ⥤ᵖ E := (G.comp H).comp I
  let K' : B ⥤ᵖ E := G.comp (H.comp I)
  let T0 : A ⥤ᵖ E := P.comp I
  let T1 : A ⥤ᵖ E := P'.comp I
  let T2 : A ⥤ᵖ E := F.comp K
  let T3 : A ⥤ᵖ E := F.comp K'
  let M : A ⥤ᵖ E := (F.comp G).comp (H.comp I)
  let eP : P = P' := comp_assoc F G H
  let eK : K = K' := comp_assoc G H I
  let eR : T0 = T1 := congrArg (fun J : A ⥤ᵖ D => J.comp I) eP
  let eA : T1 = T2 := comp_assoc F (G.comp H) I
  let eL : T2 = T3 := congrArg (fun J : B ⥤ᵖ E => F.comp J) eK
  let dEq0 : T0 = M := comp_assoc (F.comp G) H I
  let dEq1 : M = T3 := comp_assoc F G (H.comp I)
  let qP : @StrongTrans A instA D instD P P' :=
    @eqToHom (A ⥤ᵖ D) (@StrongTrans.categoryStruct A instA D instD) P P' eP
  let qK : @StrongTrans B instB E instE K K' :=
    @eqToHom (B ⥤ᵖ E) (@StrongTrans.categoryStruct B instB E instE) K K' eK
  let qR : @StrongTrans A instA E instE T0 T1 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T0 T1 eR
  let qA : @StrongTrans A instA E instE T1 T2 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T1 T2 eA
  let qL : @StrongTrans A instA E instE T2 T3 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T2 T3 eL
  let R : @StrongTrans A instA E instE T0 T1 :=
    hcomp qP (@StrongTrans.id D instD E instE I)
  let L : @StrongTrans A instA E instE T2 T3 :=
    hcomp (@StrongTrans.id A instA B instB F) qK
  let HCR : Category (@StrongTrans A instA E instE T0 T1) :=
    @StrongTrans.homCategory A instA E instE T0 T1
  let HCL : Category (@StrongTrans A instA E instE T2 T3) :=
    @StrongTrans.homCategory A instA E instE T2 T3
  let HC22 : Category (@StrongTrans A instA E instE T2 T2) :=
    @StrongTrans.homCategory A instA E instE T2 T2
  let HC13 : Category (@StrongTrans A instA E instE T1 T3) :=
    @StrongTrans.homCategory A instA E instE T1 T3
  let HC03 : Category (@StrongTrans A instA E instE T0 T3) :=
    @StrongTrans.homCategory A instA E instE T0 T3
  -- Right-whiskering comparison, including I.mapId and the native right unitor.
  let r0 : @StrongTrans A instA E instE T0 T1 := pfWhiskerRight qP I
  let WR : @Iso (@StrongTrans A instA E instE T0 T1) HCR r0 qR :=
    @pfWhiskerRightEqToHom A instA D instD E instE P P' eP I
  let id1 := @StrongTrans.id A instA E instE T1
  let rq : @StrongTrans A instA E instE T0 T1 :=
    @StrongTrans.vcomp A instA E instE T0 T1 T1 qR id1
  let liftR : @Iso (@StrongTrans A instA E instE T0 T1) HCR R rq :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ E) nativeAE T0 T1 T1 r0 qR WR id1
  let unitR : @Iso (@StrongTrans A instA E instE T0 T1) HCR rq qR :=
    @StrongTrans.rightUnitor A instA E instE T0 T1 qR
  let KR : @Iso (@StrongTrans A instA E instE T0 T1) HCR R qR :=
    @Iso.trans (@StrongTrans A instA E instE T0 T1) HCR R rq qR liftR unitR
  -- Left factor: retain K.mapId, then use the full left-whiskering equality Iso.
  let l0 : @StrongTrans A instA E instE T2 T3 := pfWhiskerLeft F qK
  let wrId : @StrongTrans A instA E instE T2 T2 :=
    pfWhiskerRight (@StrongTrans.id A instA B instB F) K
  let id2 := @StrongTrans.id A instA E instE T2
  let one : @Iso (@StrongTrans A instA E instE T2 T2) HC22 wrId id2 :=
    pfWhiskerRightOne F K
  let lm : @StrongTrans A instA E instE T2 T3 :=
    @StrongTrans.vcomp A instA E instE T2 T2 T3 id2 l0
  let liftL : @Iso (@StrongTrans A instA E instE T2 T3) HCL L lm :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ E) nativeAE T2 T2 T3 wrId id2 one l0
  let unitL : @Iso (@StrongTrans A instA E instE T2 T3) HCL lm l0 :=
    @StrongTrans.leftUnitor A instA E instE T2 T3 l0
  let KL0 : @Iso (@StrongTrans A instA E instE T2 T3) HCL L l0 :=
    @Iso.trans (@StrongTrans A instA E instE T2 T3) HCL L lm l0 liftL unitL
  let leftEq : @Iso (@StrongTrans A instA E instE T2 T3) HCL l0 qL :=
    @pfWhiskerLeftEqToHom A instA B instB E instE F K K' eK
  let KL : @Iso (@StrongTrans A instA E instE T2 T3) HCL L qL :=
    @Iso.trans (@StrongTrans A instA E instE T2 T3) HCL L l0 qL KL0 leftEq
  -- Paste into the actual right-associated source.
  let aL : @StrongTrans A instA E instE T1 T3 :=
    @StrongTrans.vcomp A instA E instE T1 T2 T3 qA L
  let qaqL : @StrongTrans A instA E instE T1 T3 :=
    @StrongTrans.vcomp A instA E instE T1 T2 T3 qA qL
  let ALiso : @Iso (@StrongTrans A instA E instE T1 T3) HC13 aL qaqL :=
    @Bicategory.whiskerLeftIso (A ⥤ᵖ E) nativeAE T1 T2 T3 qA L qL KL
  let s0 : @StrongTrans A instA E instE T0 T3 :=
    @StrongTrans.vcomp A instA E instE T0 T1 T3 R aL
  let s1 : @StrongTrans A instA E instE T0 T3 :=
    @StrongTrans.vcomp A instA E instE T0 T1 T3 qR aL
  let path : @StrongTrans A instA E instE T0 T3 :=
    @StrongTrans.vcomp A instA E instE T0 T1 T3 qR qaqL
  let first : @Iso (@StrongTrans A instA E instE T0 T3) HC03 s0 s1 :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ E) nativeAE T0 T1 T3 R qR KR aL
  let second : @Iso (@StrongTrans A instA E instE T0 T3) HC03 s1 path :=
    @Bicategory.whiskerLeftIso (A ⥤ᵖ E) nativeAE T0 T1 T3 qR aL qaqL ALiso
  let paste : @Iso (@StrongTrans A instA E instE T0 T3) HC03 s0 path :=
    @Iso.trans (@StrongTrans A instA E instE T0 T3) HC03 s0 s1 path first second
  -- Compose the equality path by the existing weak bicategory Iso, twice.
  let qAL : @StrongTrans A instA E instE T1 T3 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T1 T3
      (eA.trans eL)
  let reduceAL : @Iso (@StrongTrans A instA E instE T1 T3) HC13 qaqL qAL :=
    (@Bicategory.eqToHomTransIso (A ⥤ᵖ E) nativeAE T1 T2 T3 eA eL).symm
  let shortPath : @StrongTrans A instA E instE T0 T3 :=
    @StrongTrans.vcomp A instA E instE T0 T1 T3 qR qAL
  let liftReduce : @Iso (@StrongTrans A instA E instE T0 T3) HC03 path shortPath :=
    @Bicategory.whiskerLeftIso (A ⥤ᵖ E) nativeAE T0 T1 T3 qR qaqL qAL reduceAL
  let qTotalS : @StrongTrans A instA E instE T0 T3 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T0 T3
      (eR.trans (eA.trans eL))
  let reduceR : @Iso (@StrongTrans A instA E instE T0 T3) HC03 shortPath qTotalS :=
    (@Bicategory.eqToHomTransIso (A ⥤ᵖ E) nativeAE T0 T1 T3 eR (eA.trans eL)).symm
  let compress : @Iso (@StrongTrans A instA E instE T0 T3) HC03 path qTotalS :=
    @Iso.trans (@StrongTrans A instA E instE T0 T3) HC03 path shortPath qTotalS
      liftReduce reduceR
  let sourceReduce : @Iso (@StrongTrans A instA E instE T0 T3) HC03 s0 qTotalS :=
    @Iso.trans (@StrongTrans A instA E instE T0 T3) HC03 s0 path qTotalS paste compress
  -- The target has the other two equality-induced associators.
  let d0 : @StrongTrans A instA E instE T0 M :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T0 M dEq0
  let d1 : @StrongTrans A instA E instE M T3 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) M T3 dEq1
  let t0 : @StrongTrans A instA E instE T0 T3 :=
    @StrongTrans.vcomp A instA E instE T0 M T3 d0 d1
  let qTotalT : @StrongTrans A instA E instE T0 T3 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T0 T3
      (dEq0.trans dEq1)
  let targetReduce : @Iso (@StrongTrans A instA E instE T0 T3) HC03 t0 qTotalT :=
    (@Bicategory.eqToHomTransIso (A ⥤ᵖ E) nativeAE T0 M T3 dEq0 dEq1).symm
  have hTotal : qTotalS = qTotalT := rfl
  let compareTotals : @Iso (@StrongTrans A instA E instE T0 T3) HC03 qTotalS qTotalT :=
    @eqToIso (@StrongTrans A instA E instE T0 T3) HC03 qTotalS qTotalT hTotal
  let atTarget : @Iso (@StrongTrans A instA E instE T0 T3) HC03 s0 qTotalT :=
    @Iso.trans (@StrongTrans A instA E instE T0 T3) HC03 s0 qTotalS qTotalT
      sourceReduce compareTotals
  change @Iso (@StrongTrans A instA E instE T0 T3) HC03 s0 t0
  exact @Iso.trans (@StrongTrans A instA E instE T0 T3) HC03 s0 qTotalT t0
    atTarget targetReduce.symm

end CategoryTheory.Pseudofunctor.BicatPentagon

@[expose] public section

namespace CategoryTheory.Pseudofunctor.BicatPentagon

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC wD wE vA vB vC vD vE uA uB uC uD uE

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]
variable {D : Type uD} [instD : Bicategory.{wD, vD} D]
variable {E : Type uE} [instE : Bicategory.{wE, vE} E]

/-- The actual native pentagon source has the right-associated two-cap word.
All three equality-induced associator components are derived, not assumed. -/
theorem source_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) (I : D ⥤ᵖ E)
    (a : A) :
    @StrongTrans.app A instA E instE (((F.comp G).comp H).comp I)
        (F.comp (G.comp (H.comp I))) (source F G H I) a =
      (I.map (𝟙 (H.obj (G.obj (F.obj a)))) ≫
        𝟙 (I.obj (H.obj (G.obj (F.obj a))))) ≫
      (𝟙 (I.obj (H.obj (G.obj (F.obj a)))) ≫
        (((G.comp H).comp I).map (𝟙 (F.obj a)) ≫
          𝟙 (I.obj (H.obj (G.obj (F.obj a)))))) := by
  let P : A ⥤ᵖ D := (F.comp G).comp H
  let P' : A ⥤ᵖ D := F.comp (G.comp H)
  let K : B ⥤ᵖ E := (G.comp H).comp I
  let K' : B ⥤ᵖ E := G.comp (H.comp I)
  let T1 : A ⥤ᵖ E := P'.comp I
  let T2 : A ⥤ᵖ E := F.comp K
  let eP : P = P' := comp_assoc F G H
  let eK : K = K' := comp_assoc G H I
  let eA : T1 = T2 := comp_assoc F (G.comp H) I
  let qP : @StrongTrans A instA D instD P P' :=
    @eqToHom (A ⥤ᵖ D) (@StrongTrans.categoryStruct A instA D instD) P P' eP
  let qK : @StrongTrans B instB E instE K K' :=
    @eqToHom (B ⥤ᵖ E) (@StrongTrans.categoryStruct B instB E instE) K K' eK
  let alpha : @StrongTrans A instA E instE T1 T2 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T1 T2 eA
  let iD := @CategoryStruct.id D instD.toCategoryStruct (H.obj (G.obj (F.obj a)))
  let x : E := I.obj (H.obj (G.obj (F.obj a)))
  let i := @CategoryStruct.id E instE.toCategoryStruct x
  have hP : @StrongTrans.app A instA D instD P P' qP a = iD :=
    eq_of_heq (@eqToHom_pf_app_heq A instA D instD P P' eP a)
  have hA : @StrongTrans.app A instA E instE T1 T2 alpha a = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA E instE T1 T2 eA a)
  have hK : @StrongTrans.app B instB E instE K K' qK (F.obj a) = i :=
    eq_of_heq (@eqToHom_pf_app_heq B instB E instE K K' eK (F.obj a))
  change
    (I.map (@StrongTrans.app A instA D instD P P' qP a) ≫ i) ≫
        ((@StrongTrans.app A instA E instE T1 T2 alpha a) ≫
          (K.map (𝟙 (F.obj a)) ≫
            @StrongTrans.app B instB E instE K K' qK (F.obj a))) =
      (I.map iD ≫ i) ≫ (i ≫ (K.map (𝟙 (F.obj a)) ≫ i))
  have hMappedP :
      I.map (@StrongTrans.app A instA D instD P P' qP a) = I.map iD :=
    congrArg I.map hP
  exact (congrArg
    (fun m : @Quiver.Hom E instE.toCategoryStruct.toQuiver x x =>
      (m ≫ i) ≫
        ((@StrongTrans.app A instA E instE T1 T2 alpha a) ≫
          (K.map (𝟙 (F.obj a)) ≫
            @StrongTrans.app B instB E instE K K' qK (F.obj a)))) hMappedP).trans
    ((congrArg
      (fun t : @Quiver.Hom E instE.toCategoryStruct.toQuiver x x =>
        (I.map iD ≫ i) ≫
          (t ≫ (K.map (𝟙 (F.obj a)) ≫
            @StrongTrans.app B instB E instE K K' qK (F.obj a)))) hA).trans
      (congrArg
        (fun z : @Quiver.Hom E instE.toCategoryStruct.toQuiver x x =>
          (I.map iD ≫ i) ≫ (i ≫ (K.map (𝟙 (F.obj a)) ≫ z))) hK))

/-- The actual two-associator target component is the composite of two
identity one-cells, not a strictly contracted identity. -/
theorem target_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) (I : D ⥤ᵖ E)
    (a : A) :
    @StrongTrans.app A instA E instE (((F.comp G).comp H).comp I)
        (F.comp (G.comp (H.comp I))) (target F G H I) a =
      𝟙 (I.obj (H.obj (G.obj (F.obj a)))) ≫
        𝟙 (I.obj (H.obj (G.obj (F.obj a)))) := by
  let T0 : A ⥤ᵖ E := ((F.comp G).comp H).comp I
  let M : A ⥤ᵖ E := (F.comp G).comp (H.comp I)
  let T3 : A ⥤ᵖ E := F.comp (G.comp (H.comp I))
  let e0 : T0 = M := comp_assoc (F.comp G) H I
  let e1 : M = T3 := comp_assoc F G (H.comp I)
  let d0 : @StrongTrans A instA E instE T0 M :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T0 M e0
  let d1 : @StrongTrans A instA E instE M T3 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) M T3 e1
  let x : E := I.obj (H.obj (G.obj (F.obj a)))
  let i := @CategoryStruct.id E instE.toCategoryStruct x
  have h0 : @StrongTrans.app A instA E instE T0 M d0 a = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA E instE T0 M e0 a)
  have h1 : @StrongTrans.app A instA E instE M T3 d1 a = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA E instE M T3 e1 a)
  change
    (@StrongTrans.app A instA E instE T0 M d0 a) ≫
        (@StrongTrans.app A instA E instE M T3 d1 a) = i ≫ i
  exact (congrArg
    (fun t : @Quiver.Hom E instE.toCategoryStruct.toQuiver x x =>
      t ≫ @StrongTrans.app A instA E instE M T3 d1 a) h0).trans
    (congrArg
      (fun z : @Quiver.Hom E instE.toCategoryStruct.toQuiver x x => i ≫ z) h1)

end CategoryTheory.Pseudofunctor.BicatPentagon

namespace CategoryTheory.Pseudofunctor.BicatPentagon

open _root_.CategoryTheory.Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wA wB wC wD wE vA vB vC vD vE uA uB uC uD uE

public theorem modIso_point
    {A : Type uA} [instA : Bicategory.{wA, vA} A]
    {B : Type uB} [instB : Bicategory.{wB, vB} B]
    {C : Type uC} [instC : Bicategory.{wC, vC} C]
    {D : Type uD} [instD : Bicategory.{wD, vD} D]
    {E : Type uE} [instE : Bicategory.{wE, vE} E]
    (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) (I : D ⥤ᵖ E) (a : A) :
    let K : B ⥤ᵖ E := (G.comp H).comp I
    let b := F.obj a
    let d := H.obj (G.obj b)
    let x := I.obj d
    let PC := x ⟶ x
    let HC : Category PC := @Bicategory.homCategory E instE x x
    let j : PC := 𝟙 x
    let m : PC := I.map (𝟙 d)
    let n : PC := K.map (𝟙 b)
    let r : PC := m ≫ j
    let l : PC := n ≫ j
    let aCell : PC := j ≫ l
    let W : PC := r ≫ aCell
    let KR : @Iso PC HC r j := ρ_ m ≪≫ I.mapId d
    let KL : @Iso PC HC l j := ρ_ n ≪≫ K.mapId b
    let J : @Iso PC HC W (j ≫ j) :=
      whiskerRightIso KR aCell ≪≫
        whiskerLeftIso j (whiskerLeftIso j KL) ≪≫
        whiskerLeftIso j (λ_ j)
    HEq (modIsoApp (modIso F G H I) a) J := by
  intro K b d x PC HC j m n r l aCell W KR KL J
  let : Category PC := HC
  -- Bank the original five PF vertices, not equal replacement dictionaries.
  let P : A ⥤ᵖ D := (F.comp G).comp H
  let P' : A ⥤ᵖ D := F.comp (G.comp H)
  let K' : B ⥤ᵖ E := G.comp (H.comp I)
  let T0 : A ⥤ᵖ E := P.comp I
  let T1 : A ⥤ᵖ E := P'.comp I
  let T2 : A ⥤ᵖ E := F.comp K
  let T3 : A ⥤ᵖ E := F.comp K'
  let Tm : A ⥤ᵖ E := (F.comp G).comp (H.comp I)
  let nativeAE : Bicategory (A ⥤ᵖ E) := inferInstance
  let M01 := @StrongTrans A instA E instE T0 T1
  let HC01 : Category M01 := @StrongTrans.homCategory A instA E instE T0 T1
  let M23 := @StrongTrans A instA E instE T2 T3
  let HC23 : Category M23 := @StrongTrans.homCategory A instA E instE T2 T3
  let M22 := @StrongTrans A instA E instE T2 T2
  let HC22 : Category M22 := @StrongTrans.homCategory A instA E instE T2 T2
  let M13 := @StrongTrans A instA E instE T1 T3
  let HC13 : Category M13 := @StrongTrans.homCategory A instA E instE T1 T3
  let M03 := @StrongTrans A instA E instE T0 T3
  let HC03 : Category M03 := @StrongTrans.homCategory A instA E instE T0 T3
  let : Category M01 := HC01
  let : Category M23 := HC23
  let : Category M22 := HC22
  let : Category M13 := HC13
  let : Category M03 := HC03
  let eP : P = P' := comp_assoc F G H
  let eK : K = K' := comp_assoc G H I
  let eR : T0 = T1 := congrArg (fun Q : A ⥤ᵖ D => Q.comp I) eP
  let eA : T1 = T2 := comp_assoc F (G.comp H) I
  let eL : T2 = T3 := congrArg (fun Q : B ⥤ᵖ E => F.comp Q) eK
  let eT0 : T0 = Tm := comp_assoc (F.comp G) H I
  let eT1 : Tm = T3 := comp_assoc F G (H.comp I)
  let qP : @StrongTrans A instA D instD P P' :=
    @eqToHom (A ⥤ᵖ D) (@StrongTrans.categoryStruct A instA D instD) P P' eP
  let qK : @StrongTrans B instB E instE K K' :=
    @eqToHom (B ⥤ᵖ E) (@StrongTrans.categoryStruct B instB E instE) K K' eK
  let qR : M01 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T0 T1 eR
  let qA : @StrongTrans A instA E instE T1 T2 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T1 T2 eA
  let qL : M23 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T2 T3 eL
  let qAL : M13 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE)
      T1 T3 (eA.trans eL)
  let qTotalS : M03 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE)
      T0 T3 (eR.trans (eA.trans eL))
  let qTotalT : M03 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE)
      T0 T3 (eT0.trans eT1)
  let qT0 : @StrongTrans A instA E instE T0 Tm :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) T0 Tm eT0
  let qT1 : @StrongTrans A instA E instE Tm T3 :=
    @eqToHom (A ⥤ᵖ E) (@StrongTrans.categoryStruct A instA E instE) Tm T3 eT1
  -- Original constructor pieces are named locally, not redeclared as a new family.
  let R : M01 := hcomp qP (@StrongTrans.id D instD E instE I)
  let L : M23 := hcomp (@StrongTrans.id A instA B instB F) qK
  let id1 := @StrongTrans.id A instA E instE T1
  let id2 := @StrongTrans.id A instA E instE T2
  let r0 : M01 := pfWhiskerRight qP I
  let l0 : M23 := pfWhiskerLeft F qK
  let wrId : M22 := pfWhiskerRight (@StrongTrans.id A instA B instB F) K
  let rq : M01 := @StrongTrans.vcomp A instA E instE T0 T1 T1 qR id1
  let lm : M23 := @StrongTrans.vcomp A instA E instE T2 T2 T3 id2 l0
  let WR : @Iso M01 HC01 r0 qR := pfWhiskerRightEqToHom eP I
  let liftR : @Iso M01 HC01 R rq :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ E) nativeAE T0 T1 T1 r0 qR WR id1
  let unitR : @Iso M01 HC01 rq qR := @StrongTrans.rightUnitor A instA E instE T0 T1 qR
  let KRmod : @Iso M01 HC01 R qR := liftR ≪≫ unitR
  let one : @Iso M22 HC22 wrId id2 := pfWhiskerRightOne F K
  let liftL : @Iso M23 HC23 L lm :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ E) nativeAE T2 T2 T3 wrId id2 one l0
  let unitL : @Iso M23 HC23 lm l0 := @StrongTrans.leftUnitor A instA E instE T2 T3 l0
  let KL0mod : @Iso M23 HC23 L l0 := liftL ≪≫ unitL
  let leftEq : @Iso M23 HC23 l0 qL := pfWhiskerLeftEqToHom F eK
  let KLmod : @Iso M23 HC23 L qL := KL0mod ≪≫ leftEq
  let aL : M13 := @StrongTrans.vcomp A instA E instE T1 T2 T3 qA L
  let qaql : M13 := @StrongTrans.vcomp A instA E instE T1 T2 T3 qA qL
  let S : M03 := source F G H I
  let s1 : M03 := @StrongTrans.vcomp A instA E instE T0 T1 T3 qR aL
  let path : M03 := @StrongTrans.vcomp A instA E instE T0 T1 T3 qR qaql
  let T : M03 := target F G H I
  let ALiso : @Iso M13 HC13 aL qaql :=
    @Bicategory.whiskerLeftIso (A ⥤ᵖ E) nativeAE T1 T2 T3 qA L qL KLmod
  let firstIso : @Iso M03 HC03 S s1 :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ E) nativeAE T0 T1 T3 R qR KRmod aL
  let secondIso : @Iso M03 HC03 s1 path :=
    @Bicategory.whiskerLeftIso (A ⥤ᵖ E) nativeAE T0 T1 T3 qR aL qaql ALiso
  let paste : @Iso M03 HC03 S path := firstIso ≪≫ secondIso
  let splitA : @Iso M13 HC13 qAL qaql :=
    @Bicategory.eqToHomTransIso (A ⥤ᵖ E) nativeAE T1 T2 T3 eA eL
  let shortPath : M03 := @StrongTrans.vcomp A instA E instE T0 T1 T3 qR qAL
  let liftReduce : @Iso M03 HC03 path shortPath :=
    @Bicategory.whiskerLeftIso (A ⥤ᵖ E) nativeAE T0 T1 T3 qR qaql qAL splitA.symm
  let splitR : @Iso M03 HC03 qTotalS shortPath :=
    @Bicategory.eqToHomTransIso (A ⥤ᵖ E) nativeAE T0 T1 T3 eR (eA.trans eL)
  let compress : @Iso M03 HC03 path qTotalS := liftReduce ≪≫ splitR.symm
  let compareTotals : @Iso M03 HC03 qTotalS qTotalT :=
    @eqToIso M03 HC03 qTotalS qTotalT (by rfl)
  let splitT : @Iso M03 HC03 qTotalT T :=
    @Bicategory.eqToHomTransIso (A ⥤ᵖ E) nativeAE T0 Tm T3 eT0 eT1
  let sourceReduce : @Iso M03 HC03 S qTotalS := paste ≪≫ compress
  let atTarget : @Iso M03 HC03 S qTotalT := sourceReduce ≪≫ compareTotals
  let complete : @Iso M03 HC03 S T := atTarget ≪≫ splitT
  let pi : @Iso M03 HC03 S T := modIso F G H I
  let point : @Iso PC HC (S.app a) (T.app a) := modIsoApp pi a
  have hPiWhole : pi = complete := rfl
  -- The actual PF objects at all five vertices use only native comp_obj operations.
  have hObj0 : T0.obj a = x := rfl
  have hObj1 : T1.obj a = x := rfl
  have hObj2 : T2.obj a = x := rfl
  have hObj3 : T3.obj a = x := rfl
  have hObjm : Tm.obj a = x := rfl
  -- Individual q-point frames precede every scalar hom composition.
  have hqP : qP.app a = 𝟙 d :=
    eq_of_heq (@Pseudofunctor.eqToHom_pf_app_heq A instA D instD P P' eP a)
  have hqK : qK.app b = j :=
    eq_of_heq (@Pseudofunctor.eqToHom_pf_app_heq B instB E instE K K' eK b)
  have hqR : qR.app a = j :=
    eq_of_heq ((@Pseudofunctor.eqToHom_pf_app_heq A instA E instE T0 T1 eR a).trans
      (congr_arg_heq (fun o : E => 𝟙 o) hObj0))
  have hqA : qA.app a = j :=
    eq_of_heq ((@Pseudofunctor.eqToHom_pf_app_heq A instA E instE T1 T2 eA a).trans
      (congr_arg_heq (fun o : E => 𝟙 o) hObj1))
  have hLObj : T2.obj a = T3.obj a :=
    congrArg (fun Q : A ⥤ᵖ E => Q.obj a) eL
  have hqL : qL.app a = j :=
    eq_of_heq ((@Pseudofunctor.eqToHom_pf_app_heq A instA E instE T2 T3 eL a).trans
      (congr_arg_heq (fun o : E => 𝟙 o) (hLObj.trans hObj3)))
  have hqAL : qAL.app a = j :=
    eq_of_heq (@Pseudofunctor.eqToHom_pf_app_heq A instA E instE T1 T3 (eA.trans eL) a)
  have hqS : qTotalS.app a = j :=
    eq_of_heq (@Pseudofunctor.eqToHom_pf_app_heq A instA E instE T0 T3
      (eR.trans (eA.trans eL)) a)
  have hqT : qTotalT.app a = j :=
    eq_of_heq (@Pseudofunctor.eqToHom_pf_app_heq A instA E instE T0 T3 (eT0.trans eT1) a)
  have hqT0 : qT0.app a = j :=
    eq_of_heq (@Pseudofunctor.eqToHom_pf_app_heq A instA E instE T0 Tm eT0 a)
  have hqT1 : qT1.app a = j :=
    eq_of_heq ((@Pseudofunctor.eqToHom_pf_app_heq A instA E instE Tm T3 eT1 a).trans
      (congr_arg_heq (fun o : E => 𝟙 o) hObjm))
  have hr0 : r0.app a = m := congrArg I.map hqP
  have hl0 : l0.app a = j := hqK
  have hwrId : wrId.app a = n := rfl
  have hid1 : id1.app a = j := rfl
  have hid2 : id2.app a = j :=
    eq_of_heq (congr_arg_heq (fun o : E => 𝟙 o) hObj2)
  have hR : R.app a = r :=
    congrArg (fun q : d ⟶ d => I.map q ≫ j) hqP
  have hL : L.app a = l :=
    congrArg (fun q : PC => n ≫ q) hqK
  have hrq : rq.app a = j ≫ j :=
    congrArg₂ (fun (q q' : PC) => q ≫ q') hqR hid1
  have hlm : lm.app a = j ≫ j :=
    congrArg₂ (fun (q q' : PC) => q ≫ q') hid2 hl0
  have haL : aL.app a = aCell :=
    congrArg₂ (fun (q q' : PC) => q ≫ q') hqA hL
  have hqaql : qaql.app a = j ≫ j :=
    congrArg₂ (fun (q q' : PC) => q ≫ q') hqA hqL
  have hs1 : s1.app a = j ≫ aCell :=
    congrArg₂ (fun (q q' : PC) => q ≫ q') hqR haL
  have hPath : path.app a = j ≫ (j ≫ j) :=
    congrArg₂ (fun (q q' : PC) => q ≫ q') hqR hqaql
  have hShort : shortPath.app a = j ≫ j :=
    congrArg₂ (fun (q q' : PC) => q ≫ q') hqR hqAL
  have hSource : S.app a = W := source_app F G H I a
  have hTarget : T.app a = j ≫ j := target_app F G H I a
  have hTargetPath : T.app a = j ≫ j :=
    congrArg₂ (fun (q q' : PC) => q ≫ q') hqT0 hqT1
  -- Right whole comparison and true cap/unitor point.
  have hWR : HEq (WR.hom.as.app a) (I.mapId d).hom :=
    pfWhiskerRightEqToHom_hom_app eP I a
  have hLiftR : HEq (liftR.hom.as.app a) ((I.mapId d).hom ▷ j) :=
    HEq.trans (by rfl) (Bicategory.heq_whiskerRight hr0 hqR hid1 hWR)
  have hUnitR : HEq (unitR.hom.as.app a) (ρ_ j).hom :=
    HEq.trans (by rfl) (congr_arg_heq (fun q : PC => (ρ_ q).hom) hqR)
  have hKRapp : KRmod.hom.as.app a = liftR.hom.as.app a ≫ unitR.hom.as.app a :=
    @StrongTrans.homCategory_comp_as_app A instA E instE T0 T1 R rq qR
      liftR.hom unitR.hom a
  have hKRword : KR.hom = (I.mapId d).hom ▷ j ≫ (ρ_ j).hom :=
    (rightUnitor_naturality (I.mapId d).hom).symm
  have hKR : HEq (KRmod.hom.as.app a) KR.hom :=
    (heq_of_eq hKRapp).trans
      ((CategoryTheory.heq_comp hR hrq hqR hLiftR hUnitR).trans
        (heq_of_eq hKRword.symm))
  -- Left whole comparison, including its real K cap and identity TWO-CELL.
  have hOne : one.hom.as.app a = (K.mapId b).hom :=
    pfWhiskerRightOne_hom_app F K a
  have hLiftL : HEq (liftL.hom.as.app a) ((K.mapId b).hom ▷ j) :=
    HEq.trans (by rfl)
      (Bicategory.heq_whiskerRight hwrId hid2 hl0 (heq_of_eq hOne))
  have hUnitL : HEq (unitL.hom.as.app a) (λ_ j).hom :=
    HEq.trans (by rfl) (congr_arg_heq (fun q : PC => (λ_ q).hom) hl0)
  have hKL0app : KL0mod.hom.as.app a = liftL.hom.as.app a ≫ unitL.hom.as.app a :=
    @StrongTrans.homCategory_comp_as_app A instA E instE T2 T3 L lm l0
      liftL.hom unitL.hom a
  have hKL0 : HEq (KL0mod.hom.as.app a)
      ((K.mapId b).hom ▷ j ≫ (λ_ j).hom) :=
    (heq_of_eq hKL0app).trans (CategoryTheory.heq_comp hL hlm hl0 hLiftL hUnitL)
  have hLeftEq : HEq (leftEq.hom.as.app a) (𝟙 j) :=
    pfWhiskerLeftEqToHom_hom_app F eK a
  have hKLapp : KLmod.hom.as.app a = KL0mod.hom.as.app a ≫ leftEq.hom.as.app a :=
    @StrongTrans.homCategory_comp_as_app A instA E instE T2 T3 L l0 qL
      KL0mod.hom leftEq.hom a
  have hIdentityUnit : (ρ_ j).hom = (λ_ j).hom := (unitors_equal (a := x)).symm
  have hKLword : KL.hom = (K.mapId b).hom ▷ j ≫ (λ_ j).hom := by
    have hNat : KL.hom = (K.mapId b).hom ▷ j ≫ (ρ_ j).hom :=
      (rightUnitor_naturality (K.mapId b).hom).symm
    exact hNat.trans (congrArg
      (fun c : j ≫ j ⟶ j => (K.mapId b).hom ▷ j ≫ c) hIdentityUnit)
  have hKL : HEq (KLmod.hom.as.app a) KL.hom :=
    (heq_of_eq hKLapp).trans
      ((CategoryTheory.heq_comp hL hl0 hqL hKL0 hLeftEq).trans
        (heq_of_eq ((Category.comp_id _).trans hKLword.symm)))
  -- Evaluate only the original full source-paste factors after their point frames.
  have hAL : HEq (ALiso.hom.as.app a) (j ◁ KL.hom) :=
    HEq.trans (by rfl) (Bicategory.heq_whiskerLeft hqA hL hqL hKL)
  have hFirst : HEq (firstIso.hom.as.app a) (KR.hom ▷ aCell) :=
    HEq.trans (by rfl) (Bicategory.heq_whiskerRight hR hqR haL hKR)
  have hSecond : HEq (secondIso.hom.as.app a) (j ◁ (j ◁ KL.hom)) :=
    HEq.trans (by rfl) (Bicategory.heq_whiskerLeft hqR haL hqaql hAL)
  have hPasteApp : paste.hom.as.app a = firstIso.hom.as.app a ≫ secondIso.hom.as.app a :=
    @StrongTrans.homCategory_comp_as_app A instA E instE T0 T3 S s1 path
      firstIso.hom secondIso.hom a
  let headWord : W ⟶ (j ≫ (j ≫ j)) :=
    (KR.hom ▷ aCell) ≫ j ◁ (j ◁ KL.hom)
  have hPaste : HEq (paste.hom.as.app a) headWord :=
    (heq_of_eq hPasteApp).trans
      (CategoryTheory.heq_comp hSource hs1 hPath hFirst hSecond)
  -- Identify the WHOLE original split point BEFORE its inverse is projected.
  let pSplitA : @Iso PC HC (qAL.app a) (qaql.app a) := modIsoApp splitA a
  have hSplitAData := @Pseudofunctor.eqToHomTransIso_point_data
    A instA E instE T1 T2 T3 eA eL a
  have hSplitAHom : HEq pSplitA.hom (λ_ j).inv := hSplitAData.2.2
  have hSplitAWhole : HEq pSplitA (λ_ j).symm :=
    heq_iso_of_hom hqAL hqaql hSplitAHom
  have hSplitAInv : HEq pSplitA.inv (λ_ j).hom :=
    heq_iso_inv hqAL hqaql hSplitAWhole
  let pSplitR : @Iso PC HC (qTotalS.app a) (shortPath.app a) := modIsoApp splitR a
  have hSplitRData := @Pseudofunctor.eqToHomTransIso_point_data
    A instA E instE T0 T1 T3 eR (eA.trans eL) a
  have hSplitRHom : HEq pSplitR.hom (λ_ j).inv := hSplitRData.2.2
  have hSplitRWhole : HEq pSplitR (λ_ j).symm :=
    heq_iso_of_hom hqS hShort hSplitRHom
  have hSplitRInv : HEq pSplitR.inv (λ_ j).hom :=
    heq_iso_inv hqS hShort hSplitRWhole
  have hLiftReduce : HEq (liftReduce.hom.as.app a) (j ◁ (λ_ j).hom) :=
    HEq.trans (by rfl) (Bicategory.heq_whiskerLeft hqR hqaql hqAL hSplitAInv)
  have hCompressApp : compress.hom.as.app a =
      liftReduce.hom.as.app a ≫ splitR.inv.as.app a :=
    @StrongTrans.homCategory_comp_as_app A instA E instE T0 T3 path shortPath qTotalS
      liftReduce.hom splitR.inv a
  let compressWord : (j ≫ (j ≫ j)) ⟶ j := j ◁ (λ_ j).hom ≫ (λ_ j).hom
  have hCompress : HEq (compress.hom.as.app a) compressWord :=
    (heq_of_eq hCompressApp).trans
      (CategoryTheory.heq_comp hPath hShort hqS hLiftReduce hSplitRInv)
  -- The exact constructor's compare-total value is an identity modification.
  have hCompareRaw : compareTotals.hom.as.app a = 𝟙 (qTotalS.app a) := rfl
  have hCompare : HEq (compareTotals.hom.as.app a) (𝟙 j) :=
    (heq_of_eq hCompareRaw).trans (congr_arg_heq (fun q : PC => 𝟙 q) hqS)
  let pSplitT : @Iso PC HC (qTotalT.app a) (T.app a) := modIsoApp splitT a
  have hSplitTData := @Pseudofunctor.eqToHomTransIso_point_data
    A instA E instE T0 Tm T3 eT0 eT1 a
  have hSplitTHom : HEq pSplitT.hom (λ_ j).inv := hSplitTData.2.2
  have hSplitTWhole : HEq pSplitT (λ_ j).symm :=
    heq_iso_of_hom hqT hTargetPath hSplitTHom
  have hTargetDecomp : HEq (splitT.hom.as.app a) (λ_ j).inv :=
    heq_iso_hom hqT hTargetPath hSplitTWhole
  -- Assemble the original full value, not a fresh point family or new ModIso.
  have hSourceReduceApp : sourceReduce.hom.as.app a =
      paste.hom.as.app a ≫ compress.hom.as.app a :=
    @StrongTrans.homCategory_comp_as_app A instA E instE T0 T3 S path qTotalS
      paste.hom compress.hom a
  have hSourceReduce : HEq (sourceReduce.hom.as.app a) (headWord ≫ compressWord) :=
    (heq_of_eq hSourceReduceApp).trans
      (CategoryTheory.heq_comp hSource hPath hqS hPaste hCompress)
  have hAtTargetApp : atTarget.hom.as.app a =
      sourceReduce.hom.as.app a ≫ compareTotals.hom.as.app a :=
    @StrongTrans.homCategory_comp_as_app A instA E instE T0 T3 S qTotalS qTotalT
      sourceReduce.hom compareTotals.hom a
  have hAtTarget : HEq (atTarget.hom.as.app a) ((headWord ≫ compressWord) ≫ 𝟙 j) :=
    (heq_of_eq hAtTargetApp).trans
      (CategoryTheory.heq_comp hSource hqS hqT hSourceReduce hCompare)
  have hCompleteApp : complete.hom.as.app a = atTarget.hom.as.app a ≫ splitT.hom.as.app a :=
    @StrongTrans.homCategory_comp_as_app A instA E instE T0 T3 S qTotalT T
      atTarget.hom splitT.hom a
  let forwardWord : W ⟶ (j ≫ j) := ((headWord ≫ compressWord) ≫ 𝟙 j) ≫ (λ_ j).inv
  have hComplete : HEq (complete.hom.as.app a) forwardWord :=
    (heq_of_eq hCompleteApp).trans
      (CategoryTheory.heq_comp hSource hqT hTarget hAtTarget hTargetDecomp)
  have hPiHom : HEq point.hom forwardWord := by
    have hp := congrArg (fun Q : @Iso M03 HC03 S T => Q.hom.as.app a) hPiWhole
    exact (heq_of_eq hp).trans hComplete
  -- Cancel only the SAME final lambda_j pair; j;j is still the endpoint.
  have hForward : forwardWord = J.hom := by
    dsimp only [forwardWord, headWord, compressWord, J]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc, Category.comp_id, Iso.hom_inv_id]
  change HEq point J
  exact heq_iso_of_hom hSource hTarget (hPiHom.trans (heq_of_eq hForward))

end CategoryTheory.Pseudofunctor.BicatPentagon

namespace CategoryTheory.Pseudofunctor

open _root_.CategoryTheory.Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wD wE vD vE uD uE

public theorem piCompositor_pentagon
    {D : Type uD} [instD : Bicategory.{wD, vD} D]
    {E : Type uE} [instE : Bicategory.{wE, vE} E]
    (I : @Pseudofunctor D instD E instE) {d0 d1 d2 d3 : D}
    (u : d0 ⟶ d1) (v : d1 ⟶ d2) (r : d2 ⟶ d3) (w : d0 ⟶ d2)
    (tau : w ⟶ (u ≫ v)) {z : E} (s : I.obj d3 ⟶ z) :
    let gamma : (w ≫ r) ⟶ (u ≫ (v ≫ r)) := (tau ▷ r) ≫ (α_ u v r).hom
    let delta : I.map w ⟶ (I.map u ≫ I.map v) :=
      I.map₂ tau ≫ (I.mapComp u v).hom
    let PC := I.obj d0 ⟶ z
    let HC : Category PC := @Bicategory.homCategory E instE (I.obj d0) z
    let source : PC := I.map (w ≫ r) ≫ s
    let target : PC := I.map u ≫ (I.map v ≫ (I.map r ≫ s))
    let L : @Quiver.Hom PC HC.toCategoryStruct.toQuiver source target :=
      (I.map₂ gamma ▷ s) ≫
        ((I.mapComp u (v ≫ r)).hom ▷ s) ≫
        (α_ (I.map u) (I.map (v ≫ r)) s).hom ≫
        I.map u ◁
          (((I.mapComp v r).hom ▷ s) ≫ (α_ (I.map v) (I.map r) s).hom)
    let R : @Quiver.Hom PC HC.toCategoryStruct.toQuiver source target :=
      ((I.mapComp w r).hom ▷ s) ≫
        (α_ (I.map w) (I.map r) s).hom ≫
        (delta ▷ (I.map r ≫ s)) ≫
        (α_ (I.map u) (I.map v) (I.map r ≫ s)).hom
    L = R := by
  intro gamma delta PC HC source target L R
  let : Category PC := HC
  let C03 := I.obj d0 ⟶ I.obj d3
  let HC03 : Category C03 :=
    @Bicategory.homCategory E instE (I.obj d0) (I.obj d3)
  let : Category C03 := HC03
  let iu : I.obj d0 ⟶ I.obj d1 := I.map u
  let iv : I.obj d1 ⟶ I.obj d2 := I.map v
  let ir : I.obj d2 ⟶ I.obj d3 := I.map r
  let iw : I.obj d0 ⟶ I.obj d2 := I.map w
  let cUV := I.mapComp u v
  let cVR := I.mapComp v r
  let cUvr := I.mapComp u (v ≫ r)
  let cUVr := I.mapComp (u ≫ v) r
  let cWr := I.mapComp w r
  let gmap : I.map (w ≫ r) ⟶ I.map (u ≫ (v ≫ r)) := I.map₂ gamma
  let trmap : I.map (w ≫ r) ⟶ I.map ((u ≫ v) ≫ r) := I.map₂ (tau ▷ r)
  let amap : I.map ((u ≫ v) ≫ r) ⟶ I.map (u ≫ (v ≫ r)) :=
    I.map₂ (α_ u v r).hom
  have hGamma : gmap = trmap ≫ amap :=
    I.toPrelaxFunctor.map₂_comp (tau ▷ r) (α_ u v r).hom
  -- These are the actual I.toOplax fields, not supplied compatibility premises.
  have hAssoc :
      amap ≫ cUvr.hom ≫ (iu ◁ cVR.hom) =
        cUVr.hom ≫ (cUV.hom ▷ ir) ≫ (α_ iu iv ir).hom :=
    I.toOplax.map₂_associator u v r
  have hNatural :
      trmap ≫ cUVr.hom = cWr.hom ≫ (I.map₂ tau ▷ ir) :=
    I.toOplax.mapComp_naturality_left tau r
  have hFuse :
      (I.map₂ tau ▷ ir) ≫ (cUV.hom ▷ ir) = delta ▷ ir :=
    (comp_whiskerRight (I.map₂ tau) cUV.hom ir).symm
  let inner : I.map (w ≫ r) ⟶ (iu ≫ (iv ≫ ir)) :=
    gmap ≫ cUvr.hom ≫ (iu ◁ cVR.hom)
  have hInner :
      inner = cWr.hom ≫ (delta ▷ ir) ≫ (α_ iu iv ir).hom := by
    calc
      inner = trmap ≫ (amap ≫ cUvr.hom ≫ (iu ◁ cVR.hom)) := by
        have h := congrArg
          (fun q : I.map (w ≫ r) ⟶ I.map (u ≫ (v ≫ r)) =>
            q ≫ cUvr.hom ≫ (iu ◁ cVR.hom)) hGamma
        simpa only [inner, Category.assoc] using h
      _ = trmap ≫ (cUVr.hom ≫ (cUV.hom ▷ ir) ≫ (α_ iu iv ir).hom) :=
        congrArg
          (fun q : I.map ((u ≫ v) ≫ r) ⟶ (iu ≫ (iv ≫ ir)) => trmap ≫ q) hAssoc
      _ = (trmap ≫ cUVr.hom) ≫ (cUV.hom ▷ ir) ≫ (α_ iu iv ir).hom := by
        simp only [Category.assoc]
      _ = (cWr.hom ≫ (I.map₂ tau ▷ ir)) ≫
          (cUV.hom ▷ ir) ≫ (α_ iu iv ir).hom :=
        congrArg
          (fun q : I.map (w ≫ r) ⟶ (I.map (u ≫ v) ≫ ir) =>
            q ≫ (cUV.hom ▷ ir) ≫ (α_ iu iv ir).hom) hNatural
      _ = cWr.hom ≫ ((I.map₂ tau ▷ ir) ≫ (cUV.hom ▷ ir)) ≫
          (α_ iu iv ir).hom := by
        simp only [Category.assoc]
      _ = cWr.hom ≫ (delta ▷ ir) ≫ (α_ iu iv ir).hom :=
        congrArg
          (fun q : (iw ≫ ir) ⟶ ((iu ≫ iv) ≫ ir) =>
            cWr.hom ≫ q ≫ (α_ iu iv ir).hom) hFuse
  -- Move cVR across precisely the displayed associator, then fold right whiskering.
  have hMiddle :
      (α_ iu (I.map (v ≫ r)) s).hom ≫ (iu ◁ (cVR.hom ▷ s)) =
        ((iu ◁ cVR.hom) ▷ s) ≫ (α_ iu (iv ≫ ir) s).hom :=
    (associator_naturality_middle iu cVR.hom s).symm
  have hMoved :
      L = (inner ▷ s) ≫ (α_ iu (iv ≫ ir) s).hom ≫
        (iu ◁ (α_ iv ir s).hom) := by
    calc
      L = (gmap ▷ s) ≫ (cUvr.hom ▷ s) ≫
          (α_ iu (I.map (v ≫ r)) s).hom ≫
          (iu ◁ (cVR.hom ▷ s)) ≫ (iu ◁ (α_ iv ir s).hom) := by
        change (gmap ▷ s) ≫ (cUvr.hom ▷ s) ≫
          (α_ iu (I.map (v ≫ r)) s).hom ≫
          iu ◁ ((cVR.hom ▷ s) ≫ (α_ iv ir s).hom) = _
        rw [whiskerLeft_comp]
      _ = (gmap ▷ s) ≫ (cUvr.hom ▷ s) ≫
          ((iu ◁ cVR.hom) ▷ s) ≫ (α_ iu (iv ≫ ir) s).hom ≫
          (iu ◁ (α_ iv ir s).hom) := by
        have h := congrArg
          (fun q : ((iu ≫ I.map (v ≫ r)) ≫ s) ⟶ (iu ≫ ((iv ≫ ir) ≫ s)) =>
            (gmap ▷ s) ≫ (cUvr.hom ▷ s) ≫ q ≫
              (iu ◁ (α_ iv ir s).hom)) hMiddle
        simpa only [Category.assoc] using h
      _ = (inner ▷ s) ≫ (α_ iu (iv ≫ ir) s).hom ≫
          (iu ◁ (α_ iv ir s).hom) := by
        simp only [inner, comp_whiskerRight, Category.assoc]
  -- The target bicategory's genuine three-associator pentagon.
  have hPentagon :
      ((α_ iu iv ir).hom ▷ s) ≫ (α_ iu (iv ≫ ir) s).hom ≫
        (iu ◁ (α_ iv ir s).hom) =
      (α_ (iu ≫ iv) ir s).hom ≫ (α_ iu iv (ir ≫ s)).hom :=
    pentagon iu iv ir s
  -- Naturality in the arbitrary delta, with no invertibility assumption.
  have hLeft :
      ((delta ▷ ir) ▷ s) ≫ (α_ (iu ≫ iv) ir s).hom =
        (α_ iw ir s).hom ≫ (delta ▷ (ir ≫ s)) :=
    associator_naturality_left delta ir s
  calc
    L = (inner ▷ s) ≫ (α_ iu (iv ≫ ir) s).hom ≫
        (iu ◁ (α_ iv ir s).hom) := hMoved
    _ = (cWr.hom ▷ s) ≫ ((delta ▷ ir) ▷ s) ≫
        ((α_ iu iv ir).hom ▷ s) ≫ (α_ iu (iv ≫ ir) s).hom ≫
        (iu ◁ (α_ iv ir s).hom) := by
      have h := congrArg
        (fun q : I.map (w ≫ r) ⟶ (iu ≫ (iv ≫ ir)) =>
          (q ▷ s) ≫ (α_ iu (iv ≫ ir) s).hom ≫
            (iu ◁ (α_ iv ir s).hom)) hInner
      simpa only [comp_whiskerRight, Category.assoc] using h
    _ = (cWr.hom ▷ s) ≫ ((delta ▷ ir) ▷ s) ≫
        (α_ (iu ≫ iv) ir s).hom ≫ (α_ iu iv (ir ≫ s)).hom := by
      have h := congrArg
        (fun q : (((iu ≫ iv) ≫ ir) ≫ s) ⟶ (iu ≫ (iv ≫ (ir ≫ s))) =>
          (cWr.hom ▷ s) ≫ ((delta ▷ ir) ▷ s) ≫ q) hPentagon
      simpa only [Category.assoc] using h
    _ = (cWr.hom ▷ s) ≫ (α_ iw ir s).hom ≫
        (delta ▷ (ir ≫ s)) ≫ (α_ iu iv (ir ≫ s)).hom := by
      have h := congrArg
        (fun q : ((iw ≫ ir) ≫ s) ⟶ ((iu ≫ iv) ≫ (ir ≫ s)) =>
          (cWr.hom ▷ s) ≫ q ≫ (α_ iu iv (ir ≫ s)).hom) hLeft
      simpa only [Category.assoc] using h
    _ = R := rfl

end CategoryTheory.Pseudofunctor
