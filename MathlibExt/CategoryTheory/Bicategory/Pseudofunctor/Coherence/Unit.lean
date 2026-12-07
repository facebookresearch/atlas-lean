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
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.WhiskeringEq
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Composition
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransExt
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso

/-!
# The right-first unit coherence of pseudofunctor composition

For pseudofunctors F and G, the source is the right-associated composite of
the inverse right-unit comparison, the equality-induced associator, and the
forward left-unit comparison, using right-first horizontal composition.
The full modification isomorphism contracts that source to the identity
strong transformation.

The point isomorphism retains both G.mapId and H.mapId, where
H = (Pseudofunctor.id B).comp G. Its forward and inverse words are stated
explicitly, and its equality with the evaluated modification uses the
proved source-component equality. The inverse is the chosen inverse of
the full modification, identified using its actual isomorphism laws.

The construction has nine independent source/intermediate/target universe
parameters. It uses the original target hom-category for all two-cell
pasting and keeps the weak unitors. It does not assert a chosen Bicat Data
source bridge, outer naturality in F and G, or a TricategoryCells instance.

Mathematical convention: Gurski Proposition 6.3.5, right-first Bicat*
as in Remark 6.3.2.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB vA vB uA uB

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]

/-- The actual inverse right-unit transformation is induced by the proved
equality from a pseudofunctor to its composition with identity. -/
theorem compCompIdInv_eqToHom (F : A ⥤ᵖ B) :
    compCompIdInv F =
      @eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
        F (F.comp (@Pseudofunctor.id B instB)) (comp_id' F).symm := by
  let P : A ⥤ᵖ B := F
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let h : P = Q := (comp_id' F).symm
  have hNative : HEq (compCompIdInv F) (@StrongTrans.id A instA B instB P) :=
    @StrongTrans.st_hext A instA B instB P Q P P rfl h.symm
      (compCompIdInv F) (@StrongTrans.id A instA B instB P)
      (by rfl) (by rfl)
  have hTransport : HEq
      (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) P Q h)
      (@StrongTrans.id A instA B instB P) :=
    h.rec
      (motive := fun Q h =>
        HEq (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) P Q h)
          (@StrongTrans.id A instA B instB P)) HEq.rfl
  exact eq_of_heq (hNative.trans hTransport.symm)

/--
The existing forward right-unit comparison is induced by the native
pseudofunctor equality. This is the necessary forward counterpart to the
public inverse comparison in Coherence.Unit; no new comparison is chosen.
-/
theorem compCompIdHom_eqToHom (F : A ⥤ᵖ B) :
    compCompIdHom F =
      @eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
        (F.comp (@Pseudofunctor.id B instB)) F (comp_id' F) := by
  let P : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let Q : A ⥤ᵖ B := F
  let h : P = Q := comp_id' F
  have hNative : HEq (compCompIdHom F) (@StrongTrans.id A instA B instB P) :=
    @StrongTrans.st_hext A instA B instB P Q P P rfl h.symm
      (compCompIdHom F) (@StrongTrans.id A instA B instB P)
      (by rfl) (by rfl)
  have hTransport : HEq
      (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) P Q h)
      (@StrongTrans.id A instA B instB P) :=
    h.rec
      (motive := fun Q h =>
        HEq (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) P Q h)
          (@StrongTrans.id A instA B instB P)) HEq.rfl
  exact eq_of_heq (hNative.trans hTransport.symm)

/-- The actual forward left-unit transformation is induced by the proved
equality from identity followed by a pseudofunctor to that pseudofunctor. -/
theorem compIdCompHom_eqToHom (F : A ⥤ᵖ B) :
    compIdCompHom F =
      @eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
        ((@Pseudofunctor.id A instA).comp F) F (id_comp' F) := by
  let P : A ⥤ᵖ B := (@Pseudofunctor.id A instA).comp F
  let Q : A ⥤ᵖ B := F
  let h : P = Q := id_comp' F
  have hNative : HEq (compIdCompHom F) (@StrongTrans.id A instA B instB P) :=
    @StrongTrans.st_hext A instA B instB P Q P P rfl h.symm
      (compIdCompHom F) (@StrongTrans.id A instA B instB P)
      (by rfl) (by rfl)
  have hTransport : HEq
      (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) P Q h)
      (@StrongTrans.id A instA B instB P) :=
    h.rec
      (motive := fun Q h =>
        HEq (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) P Q h)
          (@StrongTrans.id A instA B instB P)) HEq.rfl
  exact eq_of_heq (hNative.trans hTransport.symm)

end CategoryTheory.Pseudofunctor

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB vA vB uA uB

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]

/-- The full modification isomorphism contracting a three-step equality loop
of pseudofunctors with the native weak left-unitors. -/
def eqToHomLoopIso {T T1 T2 : A ⥤ᵖ B}
    (eR : T = T1) (eA : T1 = T2) (eL : T2 = T) :
    @Iso
      (@StrongTrans A instA B instB T T)
      (@StrongTrans.homCategory A instA B instB T T)
      (@StrongTrans.vcomp A instA B instB T T1 T
        (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) T T1 eR)
        (@StrongTrans.vcomp A instA B instB T1 T2 T
          (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) T1 T2 eA)
          (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) T2 T eL)))
      (@StrongTrans.id A instA B instB T) := by
  cases eR
  cases eA
  cases eL
  let nativePF : Bicategory (A ⥤ᵖ B) := inferInstance
  let HC : Category (@StrongTrans A instA B instB T T) :=
    @StrongTrans.homCategory A instA B instB T T
  let s : @StrongTrans A instA B instB T T := @StrongTrans.id A instA B instB T
  let ss : @StrongTrans A instA B instB T T :=
    @StrongTrans.vcomp A instA B instB T T T s s
  let sss : @StrongTrans A instA B instB T T :=
    @StrongTrans.vcomp A instA B instB T T T s ss
  let l : @Iso (@StrongTrans A instA B instB T T) HC ss s :=
    @StrongTrans.leftUnitor A instA B instB T T s
  let w : @Iso (@StrongTrans A instA B instB T T) HC sss ss :=
    @Bicategory.whiskerLeftIso (A ⥤ᵖ B) nativePF T T T s ss s l
  exact @Iso.trans (@StrongTrans A instA B instB T T) HC sss ss s w l

/-- The forward component is precisely the two-left-unitor word in the
original target bicategory, with endpoint transports accounted for by HEq. -/
theorem eqToHomLoopIso_hom_app {T T1 T2 : A ⥤ᵖ B}
    (eR : T = T1) (eA : T1 = T2) (eL : T2 = T) (a : A) :
    HEq
      (let HC : Category (@StrongTrans A instA B instB T T) :=
         @StrongTrans.homCategory A instA B instB T T
       let qR : @StrongTrans A instA B instB T T1 :=
         @eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) T T1 eR
       let qA : @StrongTrans A instA B instB T1 T2 :=
         @eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) T1 T2 eA
       let qL : @StrongTrans A instA B instB T2 T :=
         @eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) T2 T eL
       let eta : @StrongTrans A instA B instB T T :=
         @StrongTrans.vcomp A instA B instB T T1 T qR
           (@StrongTrans.vcomp A instA B instB T1 T2 T qA qL)
       let theta := @StrongTrans.id A instA B instB T
       @StrongTrans.Modification.app A instA B instB T T eta theta
         (@StrongTrans.Hom.as A instA B instB T T eta theta
           (@Iso.hom (@StrongTrans A instA B instB T T) HC eta theta
             (@eqToHomLoopIso A instA B instB T T1 T2 eR eA eL))) a)
      (let i := @CategoryStruct.id B instB.toCategoryStruct (T.obj a)
       (i ◁ (λ_ i).hom) ≫ (λ_ i).hom) := by
  cases eR
  cases eA
  cases eL
  exact HEq.rfl

/-- The inverse component reverses those exact two stages; it is not an
identity two-cell obtained by imposing strict unit laws on the target. -/
theorem eqToHomLoopIso_inv_app {T T1 T2 : A ⥤ᵖ B}
    (eR : T = T1) (eA : T1 = T2) (eL : T2 = T) (a : A) :
    HEq
      (let HC : Category (@StrongTrans A instA B instB T T) :=
         @StrongTrans.homCategory A instA B instB T T
       let qR : @StrongTrans A instA B instB T T1 :=
         @eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) T T1 eR
       let qA : @StrongTrans A instA B instB T1 T2 :=
         @eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) T1 T2 eA
       let qL : @StrongTrans A instA B instB T2 T :=
         @eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) T2 T eL
       let eta : @StrongTrans A instA B instB T T :=
         @StrongTrans.vcomp A instA B instB T T1 T qR
           (@StrongTrans.vcomp A instA B instB T1 T2 T qA qL)
       let theta := @StrongTrans.id A instA B instB T
       @StrongTrans.Modification.app A instA B instB T T theta eta
         (@StrongTrans.Hom.as A instA B instB T T theta eta
           (@Iso.inv (@StrongTrans A instA B instB T T) HC eta theta
             (@eqToHomLoopIso A instA B instB T T1 T2 eR eA eL))) a)
      (let i := @CategoryStruct.id B instB.toCategoryStruct (T.obj a)
       (λ_ i).inv ≫ (i ◁ (λ_ i).inv)) := by
  cases eR
  cases eA
  cases eL
  exact HEq.rfl

end CategoryTheory.Pseudofunctor

@[expose] public section

namespace CategoryTheory.Pseudofunctor.BicatUnit

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC vA vB vC uA uB uC

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]

/-- The actual three-factor right-first unit source, with the native
equality-induced associator between the intermediate composite pseudofunctors. -/
def source (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    @StrongTrans A instA C instC (F.comp G) (F.comp G) := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let R : @StrongTrans A instA C instC T T1 :=
    hcomp (compCompIdInv F) (StrongTrans.id G)
  let alpha : @StrongTrans A instA C instC T1 T2 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T1 T2
      (comp_assoc F (@Pseudofunctor.id B instB) G)
  let L : @StrongTrans A instA C instC T2 T :=
    hcomp (StrongTrans.id F) (compIdCompHom G)
  exact @StrongTrans.vcomp A instA C instC T T1 T R
    (@StrongTrans.vcomp A instA C instC T1 T2 T alpha L)

/-- The complete modification isomorphism contracting the standalone source
to the identity. Its naturality is inherited from full native ModIsos. -/
def modIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    @Iso
      (@StrongTrans A instA C instC (F.comp G) (F.comp G))
      (@StrongTrans.homCategory A instA C instC (F.comp G) (F.comp G))
      (source F G) (@StrongTrans.id A instA C instC (F.comp G)) := by
  let nativeAC : Bicategory (A ⥤ᵖ C) := inferInstance
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let eR : T = T1 :=
    congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
  let eA : T1 = T2 := comp_assoc F (@Pseudofunctor.id B instB) G
  let eL : T2 = T :=
    congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
  let qR : @StrongTrans A instA C instC T T1 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
  let qA : @StrongTrans A instA C instC T1 T2 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T1 T2 eA
  let qL : @StrongTrans A instA C instC T2 T :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
  let R : @StrongTrans A instA C instC T T1 :=
    hcomp (compCompIdInv F) (StrongTrans.id G)
  let alpha : @StrongTrans A instA C instC T1 T2 := qA
  let L : @StrongTrans A instA C instC T2 T :=
    hcomp (StrongTrans.id F) (compIdCompHom G)
  let HCR : Category (@StrongTrans A instA C instC T T1) :=
    @StrongTrans.homCategory A instA C instC T T1
  let HCL : Category (@StrongTrans A instA C instC T2 T) :=
    @StrongTrans.homCategory A instA C instC T2 T
  let HCA : Category (@StrongTrans A instA C instC T1 T2) :=
    @StrongTrans.homCategory A instA C instC T1 T2
  let HC22 : Category (@StrongTrans A instA C instC T2 T2) :=
    @StrongTrans.homCategory A instA C instC T2 T2
  let HC1T : Category (@StrongTrans A instA C instC T1 T) :=
    @StrongTrans.homCategory A instA C instC T1 T
  let HCT : Category (@StrongTrans A instA C instC T T) :=
    @StrongTrans.homCategory A instA C instC T T
  -- Compare the genuine right-whiskered inverse right-unitor with qR.
  let r0 : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight (compCompIdInv F) G
  let rEq : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight
      (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
        F Q (comp_id' F).symm) G
  have hr : r0 = rEq :=
    congrArg
      (fun eta : @StrongTrans A instA B instB F Q => pfWhiskerRight eta G)
      (compCompIdInv_eqToHom F)
  let rEqIso : @Iso (@StrongTrans A instA C instC T T1) HCR r0 rEq :=
    @eqToIso (@StrongTrans A instA C instC T T1) HCR r0 rEq hr
  let rTransport : @Iso (@StrongTrans A instA C instC T T1) HCR rEq qR :=
    @pfWhiskerRightEqToHom A instA B instB C instC F Q (comp_id' F).symm G
  let WR : @Iso (@StrongTrans A instA C instC T T1) HCR r0 qR :=
    @Iso.trans (@StrongTrans A instA C instC T T1) HCR r0 rEq qR rEqIso rTransport
  let id1 : @StrongTrans A instA C instC T1 T1 :=
    @StrongTrans.id A instA C instC T1
  let rq : @StrongTrans A instA C instC T T1 :=
    @StrongTrans.vcomp A instA C instC T T1 T1 qR id1
  let liftR : @Iso (@StrongTrans A instA C instC T T1) HCR R rq :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ C) nativeAC T T1 T1 r0 qR WR id1
  let unitR : @Iso (@StrongTrans A instA C instC T T1) HCR rq qR :=
    @StrongTrans.rightUnitor A instA C instC T T1 qR
  let KR : @Iso (@StrongTrans A instA C instC T T1) HCR R qR :=
    @Iso.trans (@StrongTrans A instA C instC T T1) HCR R rq qR liftR unitR
  -- Compare the genuine left-unit factor with qL, retaining H.mapId.
  let l0 : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F (compIdCompHom G)
  let lEq : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F
      (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC)
        H G (id_comp' G))
  have hl : l0 = lEq :=
    congrArg
      (fun eta : @StrongTrans B instB C instC H G => pfWhiskerLeft F eta)
      (compIdCompHom_eqToHom G)
  let lEqIso : @Iso (@StrongTrans A instA C instC T2 T) HCL l0 lEq :=
    @eqToIso (@StrongTrans A instA C instC T2 T) HCL l0 lEq hl
  let lTransport : @Iso (@StrongTrans A instA C instC T2 T) HCL lEq qL :=
    @pfWhiskerLeftEqToHom A instA B instB C instC F H G (id_comp' G)
  let WL : @Iso (@StrongTrans A instA C instC T2 T) HCL l0 qL :=
    @Iso.trans (@StrongTrans A instA C instC T2 T) HCL l0 lEq qL lEqIso lTransport
  let wrId : @StrongTrans A instA C instC T2 T2 :=
    pfWhiskerRight (StrongTrans.id F) H
  let id2 : @StrongTrans A instA C instC T2 T2 :=
    @StrongTrans.id A instA C instC T2
  let one : @Iso (@StrongTrans A instA C instC T2 T2) HC22 wrId id2 :=
    pfWhiskerRightOne F H
  let lm : @StrongTrans A instA C instC T2 T :=
    @StrongTrans.vcomp A instA C instC T2 T2 T id2 l0
  let liftL : @Iso (@StrongTrans A instA C instC T2 T) HCL L lm :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ C) nativeAC T2 T2 T wrId id2 one l0
  let unitL : @Iso (@StrongTrans A instA C instC T2 T) HCL lm l0 :=
    @StrongTrans.leftUnitor A instA C instC T2 T l0
  let KL0 : @Iso (@StrongTrans A instA C instC T2 T) HCL L l0 :=
    @Iso.trans (@StrongTrans A instA C instC T2 T) HCL L lm l0 liftL unitL
  let KL : @Iso (@StrongTrans A instA C instC T2 T) HCL L qL :=
    @Iso.trans (@StrongTrans A instA C instC T2 T) HCL L l0 qL KL0 WL
  -- Whisker the equality associator and the full left-unit comparison.
  let KA : @Iso (@StrongTrans A instA C instC T1 T2) HCA alpha qA :=
    @Iso.refl (@StrongTrans A instA C instC T1 T2) HCA qA
  let aL : @StrongTrans A instA C instC T1 T :=
    @StrongTrans.vcomp A instA C instC T1 T2 T alpha L
  let qaL : @StrongTrans A instA C instC T1 T :=
    @StrongTrans.vcomp A instA C instC T1 T2 T qA L
  let qaqL : @StrongTrans A instA C instC T1 T :=
    @StrongTrans.vcomp A instA C instC T1 T2 T qA qL
  let liftA : @Iso (@StrongTrans A instA C instC T1 T) HC1T aL qaL :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ C) nativeAC T1 T2 T alpha qA KA L
  let liftKL : @Iso (@StrongTrans A instA C instC T1 T) HC1T qaL qaqL :=
    @Bicategory.whiskerLeftIso (A ⥤ᵖ C) nativeAC T1 T2 T qA L qL KL
  let ALiso : @Iso (@StrongTrans A instA C instC T1 T) HC1T aL qaqL :=
    @Iso.trans (@StrongTrans A instA C instC T1 T) HC1T aL qaL qaqL liftA liftKL
  -- Paste to the actual equality loop before its weak-unitor contraction.
  let s0 : @StrongTrans A instA C instC T T :=
    @StrongTrans.vcomp A instA C instC T T1 T R aL
  let s1 : @StrongTrans A instA C instC T T :=
    @StrongTrans.vcomp A instA C instC T T1 T qR aL
  let loop : @StrongTrans A instA C instC T T :=
    @StrongTrans.vcomp A instA C instC T T1 T qR qaqL
  let idT := @StrongTrans.id A instA C instC T
  let first : @Iso (@StrongTrans A instA C instC T T) HCT s0 s1 :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ C) nativeAC T T1 T R qR KR aL
  let second : @Iso (@StrongTrans A instA C instC T T) HCT s1 loop :=
    @Bicategory.whiskerLeftIso (A ⥤ᵖ C) nativeAC T T1 T qR aL qaqL ALiso
  let paste : @Iso (@StrongTrans A instA C instC T T) HCT s0 loop :=
    @Iso.trans (@StrongTrans A instA C instC T T) HCT s0 s1 loop first second
  let close : @Iso (@StrongTrans A instA C instC T T) HCT loop idT :=
    @eqToHomLoopIso A instA C instC T T1 T2 eR eA eL
  change @Iso (@StrongTrans A instA C instC T T) HCT s0 idT
  exact @Iso.trans (@StrongTrans A instA C instC T T) HCT s0 loop idT paste close

end CategoryTheory.Pseudofunctor.BicatUnit

@[expose] public section

namespace CategoryTheory.Pseudofunctor.BicatUnit

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC vA vB vC uA uB uC

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]

/-- The actual standalone source has the literal right-associated point word.
The middle component follows from the proven pseudofunctor associativity equality. -/
theorem source_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    @StrongTrans.app A instA C instC (F.comp G) (F.comp G)
        (@source A instA B instB C instC F G) a =
      (G.map (𝟙 (F.obj a)) ≫ 𝟙 (G.obj (F.obj a))) ≫
        (𝟙 (G.obj (F.obj a)) ≫
          (((@Pseudofunctor.id B instB).comp G).map (𝟙 (F.obj a)) ≫
            𝟙 (G.obj (F.obj a)))) := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T1 : A ⥤ᵖ C := (F.comp (@Pseudofunctor.id B instB)).comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let eA : T1 = T2 := comp_assoc F (@Pseudofunctor.id B instB) G
  let alpha : @StrongTrans A instA C instC T1 T2 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T1 T2 eA
  let x : C := G.obj (F.obj a)
  let i := @CategoryStruct.id C instC.toCategoryStruct x
  have hAlpha : HEq (@StrongTrans.app A instA C instC T1 T2 alpha a) i :=
    eqToHom_pf_app_heq eA a
  have hAlphaEq : @StrongTrans.app A instA C instC T1 T2 alpha a = i :=
    eq_of_heq hAlpha
  change
    (G.map (𝟙 (F.obj a)) ≫ i) ≫
        ((@StrongTrans.app A instA C instC T1 T2 alpha a) ≫
          (H.map (𝟙 (F.obj a)) ≫ i)) =
      (G.map (𝟙 (F.obj a)) ≫ i) ≫
        (i ≫ (H.map (𝟙 (F.obj a)) ≫ i))
  exact congrArg
    (fun t : @Quiver.Hom C instC.toCategoryStruct.toQuiver x x =>
      (G.map (𝟙 (F.obj a)) ≫ i) ≫ (t ≫ (H.map (𝟙 (F.obj a)) ≫ i)))
    hAlphaEq

end CategoryTheory.Pseudofunctor.BicatUnit

namespace CategoryTheory.Pseudofunctor.BicatUnit

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC vA vB vC uA uB uC

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]

/-- The forward equality-Mod component is the identity on its original
source component; the needed app equality is derived, not supplied. -/
private theorem eqMod_hom_app_heq_id {P Q : A ⥤ᵖ C}
    {eta theta : @StrongTrans A instA C instC P Q} (p : eta = theta) (a : A) :
    HEq
      (let HC : Category (@StrongTrans A instA C instC P Q) :=
         @StrongTrans.homCategory A instA C instC P Q
       @StrongTrans.Modification.app A instA C instC P Q eta theta
         (@StrongTrans.Hom.as A instA C instC P Q eta theta
           (@Iso.hom (@StrongTrans A instA C instC P Q) HC eta theta
             (@eqToIso (@StrongTrans A instA C instC P Q) HC eta theta p))) a)
      (@CategoryStruct.id
        (@Quiver.Hom C instC.toCategoryStruct.toQuiver (P.obj a) (Q.obj a))
        (instC.homCategory (P.obj a) (Q.obj a)).toCategoryStruct
        (@StrongTrans.app A instA C instC P Q eta a)) := by
  have hp :
      @StrongTrans.app A instA C instC P Q eta a =
        @StrongTrans.app A instA C instC P Q theta a :=
    congrArg
      (fun z : @StrongTrans A instA C instC P Q =>
        @StrongTrans.app A instA C instC P Q z a) p
  have hComponent :=
    @StrongTrans.eqToIso_hom_as_app' A instA C instC P Q eta theta p a hp
  have hIdentity :=
    @eqToHom_heq_id_dom
      (@Quiver.Hom C instC.toCategoryStruct.toQuiver (P.obj a) (Q.obj a))
      (instC.homCategory (P.obj a) (Q.obj a))
      (@StrongTrans.app A instA C instC P Q eta a)
      (@StrongTrans.app A instA C instC P Q theta a) hp
  exact (heq_of_eq hComponent).trans hIdentity

/-- The inverse equality-Mod component is the identity on the same original
component, using the codomain form of native equality transport. -/
private theorem eqMod_inv_app_heq_id {P Q : A ⥤ᵖ C}
    {eta theta : @StrongTrans A instA C instC P Q} (p : eta = theta) (a : A) :
    HEq
      (let HC : Category (@StrongTrans A instA C instC P Q) :=
         @StrongTrans.homCategory A instA C instC P Q
       @StrongTrans.Modification.app A instA C instC P Q theta eta
         (@StrongTrans.Hom.as A instA C instC P Q theta eta
           (@Iso.inv (@StrongTrans A instA C instC P Q) HC eta theta
             (@eqToIso (@StrongTrans A instA C instC P Q) HC eta theta p))) a)
      (@CategoryStruct.id
        (@Quiver.Hom C instC.toCategoryStruct.toQuiver (P.obj a) (Q.obj a))
        (instC.homCategory (P.obj a) (Q.obj a)).toCategoryStruct
        (@StrongTrans.app A instA C instC P Q eta a)) := by
  have hp :
      @StrongTrans.app A instA C instC P Q theta a =
        @StrongTrans.app A instA C instC P Q eta a :=
    congrArg
      (fun z : @StrongTrans A instA C instC P Q =>
        @StrongTrans.app A instA C instC P Q z a) p.symm
  have hComponent :=
    @StrongTrans.eqToIso_inv_as_app' A instA C instC P Q eta theta p a hp
  have hIdentity :=
    @eqToHom_heq_id_cod
      (@Quiver.Hom C instC.toCategoryStruct.toQuiver (P.obj a) (Q.obj a))
      (instC.homCategory (P.obj a) (Q.obj a))
      (@StrongTrans.app A instA C instC P Q theta a)
      (@StrongTrans.app A instA C instC P Q eta a) hp
  exact (heq_of_eq hComponent).trans hIdentity

/-- Exactly the equality-Mod used before the right-whiskering mapId comparison
in KR, with its equality derived from the actual inverse right-unit comparison. -/
private def rightUnitEqMod (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    @Iso
      (@StrongTrans A instA C instC
        (F.comp G) ((F.comp (@Pseudofunctor.id B instB)).comp G))
      (@StrongTrans.homCategory A instA C instC
        (F.comp G) ((F.comp (@Pseudofunctor.id B instB)).comp G))
      (pfWhiskerRight (compCompIdInv F) G)
      (pfWhiskerRight
        (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
          F (F.comp (@Pseudofunctor.id B instB)) (comp_id' F).symm) G) := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let eta : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight (compCompIdInv F) G
  let theta : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight
      (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
        F Q (comp_id' F).symm) G
  have h : eta = theta :=
    congrArg
      (fun z : @StrongTrans A instA B instB F Q => pfWhiskerRight z G)
      (compCompIdInv_eqToHom F)
  exact @eqToIso (@StrongTrans A instA C instC T T1)
    (@StrongTrans.homCategory A instA C instC T T1) eta theta h

/-- The forward rEq component is the original identity on G.map(id_Fa). -/
private theorem rightUnitEqMod_hom_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
       let T : A ⥤ᵖ C := F.comp G
       let T1 : A ⥤ᵖ C := Q.comp G
       let HC : Category (@StrongTrans A instA C instC T T1) :=
         @StrongTrans.homCategory A instA C instC T T1
       let eta : @StrongTrans A instA C instC T T1 :=
         pfWhiskerRight (compCompIdInv F) G
       let theta : @StrongTrans A instA C instC T T1 :=
         pfWhiskerRight
           (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
             F Q (comp_id' F).symm) G
       @StrongTrans.Modification.app A instA C instC T T1 eta theta
         (@StrongTrans.Hom.as A instA C instC T T1 eta theta
           (@Iso.hom (@StrongTrans A instA C instC T T1) HC eta theta
             (@rightUnitEqMod A instA B instB C instC F G))) a)
      (let x : C := G.obj (F.obj a)
       let m : @Quiver.Hom C instC.toCategoryStruct.toQuiver x x :=
         G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
       @CategoryStruct.id (@Quiver.Hom C instC.toCategoryStruct.toQuiver x x)
         (instC.homCategory x x).toCategoryStruct m) := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let eta : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight (compCompIdInv F) G
  let theta : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight
      (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
        F Q (comp_id' F).symm) G
  have h : eta = theta :=
    congrArg
      (fun z : @StrongTrans A instA B instB F Q => pfWhiskerRight z G)
      (compCompIdInv_eqToHom F)
  exact @eqMod_hom_app_heq_id A instA C instC T T1 eta theta h a

/-- The inverse rEq component is the same original identity two-cell. -/
private theorem rightUnitEqMod_inv_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
       let T : A ⥤ᵖ C := F.comp G
       let T1 : A ⥤ᵖ C := Q.comp G
       let HC : Category (@StrongTrans A instA C instC T T1) :=
         @StrongTrans.homCategory A instA C instC T T1
       let eta : @StrongTrans A instA C instC T T1 :=
         pfWhiskerRight (compCompIdInv F) G
       let theta : @StrongTrans A instA C instC T T1 :=
         pfWhiskerRight
           (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
             F Q (comp_id' F).symm) G
       @StrongTrans.Modification.app A instA C instC T T1 theta eta
         (@StrongTrans.Hom.as A instA C instC T T1 theta eta
           (@Iso.inv (@StrongTrans A instA C instC T T1) HC eta theta
             (@rightUnitEqMod A instA B instB C instC F G))) a)
      (let x : C := G.obj (F.obj a)
       let m : @Quiver.Hom C instC.toCategoryStruct.toQuiver x x :=
         G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
       @CategoryStruct.id (@Quiver.Hom C instC.toCategoryStruct.toQuiver x x)
         (instC.homCategory x x).toCategoryStruct m) := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let eta : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight (compCompIdInv F) G
  let theta : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight
      (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
        F Q (comp_id' F).symm) G
  have h : eta = theta :=
    congrArg
      (fun z : @StrongTrans A instA B instB F Q => pfWhiskerRight z G)
      (compCompIdInv_eqToHom F)
  exact @eqMod_inv_app_heq_id A instA C instC T T1 eta theta h a

/-- Exactly the equality-Mod used in KL, before its left-whiskering equality
comparison; its whole equality is derived from the native left-unit comparison. -/
private def leftUnitEqMod (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    @Iso
      (@StrongTrans A instA C instC
        (F.comp ((@Pseudofunctor.id B instB).comp G)) (F.comp G))
      (@StrongTrans.homCategory A instA C instC
        (F.comp ((@Pseudofunctor.id B instB).comp G)) (F.comp G))
      (pfWhiskerLeft F (compIdCompHom G))
      (pfWhiskerLeft F
        (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC)
          ((@Pseudofunctor.id B instB).comp G) G (id_comp' G))) := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let T : A ⥤ᵖ C := F.comp G
  let eta : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F (compIdCompHom G)
  let theta : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F
      (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC)
        H G (id_comp' G))
  have h : eta = theta :=
    congrArg
      (fun z : @StrongTrans B instB C instC H G => pfWhiskerLeft F z)
      (compIdCompHom_eqToHom G)
  exact @eqToIso (@StrongTrans A instA C instC T2 T)
    (@StrongTrans.homCategory A instA C instC T2 T) eta theta h

/-- The forward lEq component is the original identity on the identity one-cell. -/
private theorem leftUnitEqMod_hom_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let T2 : A ⥤ᵖ C := F.comp H
       let T : A ⥤ᵖ C := F.comp G
       let HC : Category (@StrongTrans A instA C instC T2 T) :=
         @StrongTrans.homCategory A instA C instC T2 T
       let eta : @StrongTrans A instA C instC T2 T :=
         pfWhiskerLeft F (compIdCompHom G)
       let theta : @StrongTrans A instA C instC T2 T :=
         pfWhiskerLeft F
           (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC)
             H G (id_comp' G))
       @StrongTrans.Modification.app A instA C instC T2 T eta theta
         (@StrongTrans.Hom.as A instA C instC T2 T eta theta
           (@Iso.hom (@StrongTrans A instA C instC T2 T) HC eta theta
             (@leftUnitEqMod A instA B instB C instC F G))) a)
      (let x : C := G.obj (F.obj a)
       let i := @CategoryStruct.id C instC.toCategoryStruct x
       @CategoryStruct.id (@Quiver.Hom C instC.toCategoryStruct.toQuiver x x)
         (instC.homCategory x x).toCategoryStruct i) := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let T : A ⥤ᵖ C := F.comp G
  let eta : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F (compIdCompHom G)
  let theta : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F
      (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC)
        H G (id_comp' G))
  have h : eta = theta :=
    congrArg
      (fun z : @StrongTrans B instB C instC H G => pfWhiskerLeft F z)
      (compIdCompHom_eqToHom G)
  exact @eqMod_hom_app_heq_id A instA C instC T2 T eta theta h a

/-- The inverse lEq component is the same original identity two-cell. -/
private theorem leftUnitEqMod_inv_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let T2 : A ⥤ᵖ C := F.comp H
       let T : A ⥤ᵖ C := F.comp G
       let HC : Category (@StrongTrans A instA C instC T2 T) :=
         @StrongTrans.homCategory A instA C instC T2 T
       let eta : @StrongTrans A instA C instC T2 T :=
         pfWhiskerLeft F (compIdCompHom G)
       let theta : @StrongTrans A instA C instC T2 T :=
         pfWhiskerLeft F
           (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC)
             H G (id_comp' G))
       @StrongTrans.Modification.app A instA C instC T2 T theta eta
         (@StrongTrans.Hom.as A instA C instC T2 T theta eta
           (@Iso.inv (@StrongTrans A instA C instC T2 T) HC eta theta
             (@leftUnitEqMod A instA B instB C instC F G))) a)
      (let x : C := G.obj (F.obj a)
       let i := @CategoryStruct.id C instC.toCategoryStruct x
       @CategoryStruct.id (@Quiver.Hom C instC.toCategoryStruct.toQuiver x x)
         (instC.homCategory x x).toCategoryStruct i) := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let T : A ⥤ᵖ C := F.comp G
  let eta : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F (compIdCompHom G)
  let theta : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F
      (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC)
        H G (id_comp' G))
  have h : eta = theta :=
    congrArg
      (fun z : @StrongTrans B instB C instC H G => pfWhiskerLeft F z)
      (compIdCompHom_eqToHom G)
  exact @eqMod_inv_app_heq_id A instA C instC T2 T eta theta h a

end CategoryTheory.Pseudofunctor.BicatUnit

namespace CategoryTheory.Pseudofunctor.BicatUnit

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC vA vB vC uA uB uC

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]

/-- Endpoint-safe right whiskering of original two-cell HEqs. -/
private theorem cellWhiskerRight_heq {x y z : C}
    {f g f' g' : x ⟶ y} {k k' : y ⟶ z}
    {delta : f ⟶ g} {delta' : f' ⟶ g'}
    (hf : f = f') (hg : g = g') (hk : k = k') (hdelta : HEq delta delta') :
    HEq (delta ▷ k) (delta' ▷ k') := by
  cases hf
  cases hg
  cases hk
  exact heq_of_eq
    (congrArg (fun t : f ⟶ g => t ▷ k) (eq_of_heq hdelta))

/-- Endpoint-safe left whiskering of original two-cell HEqs. -/
private theorem cellWhiskerLeft_heq {x y z : C}
    {f f' : x ⟶ y} {g h g' h' : y ⟶ z}
    {delta : g ⟶ h} {delta' : g' ⟶ h'}
    (hf : f = f') (hg : g = g') (hh : h = h') (hdelta : HEq delta delta') :
    HEq (f ◁ delta) (f' ◁ delta') := by
  cases hf
  cases hg
  cases hh
  exact heq_of_eq
    (congrArg (fun t : g ⟶ h => f ◁ t) (eq_of_heq hdelta))

/-- Identity two-cells vary by native transport of their original one-cells. -/
private theorem idCell_heq {x y : C} {f g : x ⟶ y} (h : f = g) :
    HEq
      (@CategoryStruct.id (@Quiver.Hom C instC.toCategoryStruct.toQuiver x y)
        (instC.homCategory x y).toCategoryStruct f)
      (@CategoryStruct.id (@Quiver.Hom C instC.toCategoryStruct.toQuiver x y)
        (instC.homCategory x y).toCategoryStruct g) := by
  cases h
  exact HEq.rfl

/-- Transport the hom of the actual original right unitor. -/
private theorem rightUnitor_hom_heq {x y : C} {f g : x ⟶ y} (h : f = g) :
    HEq (ρ_ f).hom (ρ_ g).hom := by
  cases h
  exact HEq.rfl

/-- Transport the inverse of that same actual right unitor. -/
private theorem rightUnitor_inv_heq {x y : C} {f g : x ⟶ y} (h : f = g) :
    HEq (ρ_ f).inv (ρ_ g).inv := by
  cases h
  exact HEq.rfl

/-- The actual WR sub-Iso, including the genuine G.mapId comparison. -/
private def rightCapIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
    let T : A ⥤ᵖ C := F.comp G
    let T1 : A ⥤ᵖ C := Q.comp G
    let r0 : @StrongTrans A instA C instC T T1 :=
      pfWhiskerRight (compCompIdInv F) G
    let eR : T = T1 :=
      congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
    let qR : @StrongTrans A instA C instC T T1 :=
      @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
    @Iso (@StrongTrans A instA C instC T T1)
      (@StrongTrans.homCategory A instA C instC T T1) r0 qR := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let r0 : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight (compCompIdInv F) G
  let rEq : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight
      (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
        F Q (comp_id' F).symm) G
  let eR : T = T1 :=
    congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
  let qR : @StrongTrans A instA C instC T T1 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
  let HC : Category (@StrongTrans A instA C instC T T1) :=
    @StrongTrans.homCategory A instA C instC T T1
  let E : @Iso (@StrongTrans A instA C instC T T1) HC r0 rEq :=
    @rightUnitEqMod A instA B instB C instC F G
  let K : @Iso (@StrongTrans A instA C instC T T1) HC rEq qR :=
    @pfWhiskerRightEqToHom A instA B instB C instC F Q (comp_id' F).symm G
  exact @Iso.trans (@StrongTrans A instA C instC T T1) HC r0 rEq qR E K

/-- WR's hom component is exactly the genuine hom identity cap of G. -/
private theorem rightCapIso_hom_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
       let T : A ⥤ᵖ C := F.comp G
       let T1 : A ⥤ᵖ C := Q.comp G
       let r0 : @StrongTrans A instA C instC T T1 :=
         pfWhiskerRight (compCompIdInv F) G
       let eR : T = T1 :=
         congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
       let qR : @StrongTrans A instA C instC T T1 :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
       (@modIsoApp A instA C instC T T1 r0 qR
         (@rightCapIso A instA B instB C instC F G) a).hom)
      (G.mapId (F.obj a)).hom := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let r0 : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight (compCompIdInv F) G
  let rEq : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight
      (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
        F Q (comp_id' F).symm) G
  let eR : T = T1 :=
    congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
  let qR : @StrongTrans A instA C instC T T1 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let cG : @Iso D HC m i := G.mapId (F.obj a)
  let oneM := @CategoryStruct.id D HC.toCategoryStruct m
  let E := @rightUnitEqMod A instA B instB C instC F G
  let K := @pfWhiskerRightEqToHom A instA B instB C instC F Q (comp_id' F).symm G
  let e := (@modIsoApp A instA C instC T T1 r0 rEq E a).hom
  let k := (@modIsoApp A instA C instC T T1 rEq qR K a).hom
  have hr : r0 = rEq :=
    congrArg
      (fun z : @StrongTrans A instA B instB F Q => pfWhiskerRight z G)
      (compCompIdInv_eqToHom F)
  have hp :
      @StrongTrans.app A instA C instC T T1 r0 a =
        @StrongTrans.app A instA C instC T T1 rEq a :=
    congrArg (fun z => @StrongTrans.app A instA C instC T T1 z a) hr
  have hy : @StrongTrans.app A instA C instC T T1 rEq a = m := hp.symm
  have hq : @StrongTrans.app A instA C instC T T1 qR a = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA C instC T T1 eR a)
  have hE : HEq e oneM := @rightUnitEqMod_hom_app A instA B instB C instC F G a
  have hK : HEq k cG.hom :=
    @pfWhiskerRightEqToHom_hom_app A instA B instB C instC
      F Q (comp_id' F).symm G a
  have hPaste := @heq_comp D HC
    (@StrongTrans.app A instA C instC T T1 r0 a)
    (@StrongTrans.app A instA C instC T T1 rEq a)
    (@StrongTrans.app A instA C instC T T1 qR a)
    m m i e k oneM cG.hom
    rfl hy hq hE hK
  have hReduce : oneM ≫ cG.hom = cG.hom :=
    @Category.id_comp D HC m i cG.hom
  change HEq (e ≫ k) cG.hom
  exact hPaste.trans (heq_of_eq hReduce)

/-- WR's inv component is exactly the genuine inv identity cap of G. -/
private theorem rightCapIso_inv_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
       let T : A ⥤ᵖ C := F.comp G
       let T1 : A ⥤ᵖ C := Q.comp G
       let r0 : @StrongTrans A instA C instC T T1 :=
         pfWhiskerRight (compCompIdInv F) G
       let eR : T = T1 :=
         congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
       let qR : @StrongTrans A instA C instC T T1 :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
       (@modIsoApp A instA C instC T T1 r0 qR
         (@rightCapIso A instA B instB C instC F G) a).inv)
      (G.mapId (F.obj a)).inv := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let r0 : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight (compCompIdInv F) G
  let rEq : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight
      (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB)
        F Q (comp_id' F).symm) G
  let eR : T = T1 :=
    congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
  let qR : @StrongTrans A instA C instC T T1 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let cG : @Iso D HC m i := G.mapId (F.obj a)
  let oneM := @CategoryStruct.id D HC.toCategoryStruct m
  let E := @rightUnitEqMod A instA B instB C instC F G
  let K := @pfWhiskerRightEqToHom A instA B instB C instC F Q (comp_id' F).symm G
  let e := (@modIsoApp A instA C instC T T1 r0 rEq E a).inv
  let k := (@modIsoApp A instA C instC T T1 rEq qR K a).inv
  have hr : r0 = rEq :=
    congrArg
      (fun z : @StrongTrans A instA B instB F Q => pfWhiskerRight z G)
      (compCompIdInv_eqToHom F)
  have hp :
      @StrongTrans.app A instA C instC T T1 r0 a =
        @StrongTrans.app A instA C instC T T1 rEq a :=
    congrArg (fun z => @StrongTrans.app A instA C instC T T1 z a) hr
  have hy : @StrongTrans.app A instA C instC T T1 rEq a = m := hp.symm
  have hq : @StrongTrans.app A instA C instC T T1 qR a = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA C instC T T1 eR a)
  have hE : HEq e oneM := @rightUnitEqMod_inv_app A instA B instB C instC F G a
  have hK : HEq k cG.inv :=
    @pfWhiskerRightEqToHom_inv_app A instA B instB C instC
      F Q (comp_id' F).symm G a
  have hPaste := @heq_comp D HC
    (@StrongTrans.app A instA C instC T T1 qR a)
    (@StrongTrans.app A instA C instC T T1 rEq a)
    (@StrongTrans.app A instA C instC T T1 r0 a)
    i m m k e cG.inv oneM
    hq hy rfl hK hE
  have hReduce : cG.inv ≫ oneM = cG.inv :=
    @Category.comp_id D HC i m cG.inv
  change HEq (k ≫ e) cG.inv
  exact hPaste.trans (heq_of_eq hReduce)

/-- The actual WL sub-Iso; its left-whiskering comparison contributes an
identity two-cell, rather than an additional mapId cap. -/
private def leftCapIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
    let T2 : A ⥤ᵖ C := F.comp H
    let T : A ⥤ᵖ C := F.comp G
    let l0 : @StrongTrans A instA C instC T2 T :=
      pfWhiskerLeft F (compIdCompHom G)
    let eL : T2 = T :=
      congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
    let qL : @StrongTrans A instA C instC T2 T :=
      @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
    @Iso (@StrongTrans A instA C instC T2 T)
      (@StrongTrans.homCategory A instA C instC T2 T) l0 qL := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let T : A ⥤ᵖ C := F.comp G
  let l0 : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F (compIdCompHom G)
  let lEq : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F
      (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC)
        H G (id_comp' G))
  let eL : T2 = T :=
    congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
  let qL : @StrongTrans A instA C instC T2 T :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
  let HC : Category (@StrongTrans A instA C instC T2 T) :=
    @StrongTrans.homCategory A instA C instC T2 T
  let E : @Iso (@StrongTrans A instA C instC T2 T) HC l0 lEq :=
    @leftUnitEqMod A instA B instB C instC F G
  let K : @Iso (@StrongTrans A instA C instC T2 T) HC lEq qL :=
    @pfWhiskerLeftEqToHom A instA B instB C instC F H G (id_comp' G)
  exact @Iso.trans (@StrongTrans A instA C instC T2 T) HC l0 lEq qL E K

/-- WL's hom component is the actual original identity on id_(GFa). -/
private theorem leftCapIso_hom_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let T2 : A ⥤ᵖ C := F.comp H
       let T : A ⥤ᵖ C := F.comp G
       let l0 : @StrongTrans A instA C instC T2 T :=
         pfWhiskerLeft F (compIdCompHom G)
       let eL : T2 = T :=
         congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
       let qL : @StrongTrans A instA C instC T2 T :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
       (@modIsoApp A instA C instC T2 T l0 qL
         (@leftCapIso A instA B instB C instC F G) a).hom)
      (let x : C := G.obj (F.obj a)
       let i := @CategoryStruct.id C instC.toCategoryStruct x
       @CategoryStruct.id (@Quiver.Hom C instC.toCategoryStruct.toQuiver x x)
         (instC.homCategory x x).toCategoryStruct i) := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let T : A ⥤ᵖ C := F.comp G
  let l0 : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F (compIdCompHom G)
  let lEq : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F
      (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC)
        H G (id_comp' G))
  let eL : T2 = T :=
    congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
  let qL : @StrongTrans A instA C instC T2 T :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let oneI := @CategoryStruct.id D HC.toCategoryStruct i
  let E := @leftUnitEqMod A instA B instB C instC F G
  let K := @pfWhiskerLeftEqToHom A instA B instB C instC F H G (id_comp' G)
  let e := (@modIsoApp A instA C instC T2 T l0 lEq E a).hom
  let k := (@modIsoApp A instA C instC T2 T lEq qL K a).hom
  have hl : l0 = lEq :=
    congrArg
      (fun z : @StrongTrans B instB C instC H G => pfWhiskerLeft F z)
      (compIdCompHom_eqToHom G)
  have hp :
      @StrongTrans.app A instA C instC T2 T l0 a =
        @StrongTrans.app A instA C instC T2 T lEq a :=
    congrArg (fun z => @StrongTrans.app A instA C instC T2 T z a) hl
  have hy : @StrongTrans.app A instA C instC T2 T lEq a = i := hp.symm
  have hq : @StrongTrans.app A instA C instC T2 T qL a = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA C instC T2 T eL a)
  have hE : HEq e oneI := @leftUnitEqMod_hom_app A instA B instB C instC F G a
  have hK : HEq k oneI :=
    @pfWhiskerLeftEqToHom_hom_app A instA B instB C instC
      F H G (id_comp' G) a
  have hPaste := @heq_comp D HC
    (@StrongTrans.app A instA C instC T2 T l0 a)
    (@StrongTrans.app A instA C instC T2 T lEq a)
    (@StrongTrans.app A instA C instC T2 T qL a)
    i i i e k oneI oneI rfl hy hq hE hK
  have hReduce : oneI ≫ oneI = oneI := @Category.id_comp D HC i i oneI
  change HEq (e ≫ k) oneI
  exact hPaste.trans (heq_of_eq hReduce)

/-- WL's inv component is the actual original identity on id_(GFa). -/
private theorem leftCapIso_inv_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let T2 : A ⥤ᵖ C := F.comp H
       let T : A ⥤ᵖ C := F.comp G
       let l0 : @StrongTrans A instA C instC T2 T :=
         pfWhiskerLeft F (compIdCompHom G)
       let eL : T2 = T :=
         congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
       let qL : @StrongTrans A instA C instC T2 T :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
       (@modIsoApp A instA C instC T2 T l0 qL
         (@leftCapIso A instA B instB C instC F G) a).inv)
      (let x : C := G.obj (F.obj a)
       let i := @CategoryStruct.id C instC.toCategoryStruct x
       @CategoryStruct.id (@Quiver.Hom C instC.toCategoryStruct.toQuiver x x)
         (instC.homCategory x x).toCategoryStruct i) := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let T : A ⥤ᵖ C := F.comp G
  let l0 : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F (compIdCompHom G)
  let lEq : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F
      (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC)
        H G (id_comp' G))
  let eL : T2 = T :=
    congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
  let qL : @StrongTrans A instA C instC T2 T :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let oneI := @CategoryStruct.id D HC.toCategoryStruct i
  let E := @leftUnitEqMod A instA B instB C instC F G
  let K := @pfWhiskerLeftEqToHom A instA B instB C instC F H G (id_comp' G)
  let e := (@modIsoApp A instA C instC T2 T l0 lEq E a).inv
  let k := (@modIsoApp A instA C instC T2 T lEq qL K a).inv
  have hl : l0 = lEq :=
    congrArg
      (fun z : @StrongTrans B instB C instC H G => pfWhiskerLeft F z)
      (compIdCompHom_eqToHom G)
  have hp :
      @StrongTrans.app A instA C instC T2 T l0 a =
        @StrongTrans.app A instA C instC T2 T lEq a :=
    congrArg (fun z => @StrongTrans.app A instA C instC T2 T z a) hl
  have hy : @StrongTrans.app A instA C instC T2 T lEq a = i := hp.symm
  have hq : @StrongTrans.app A instA C instC T2 T qL a = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA C instC T2 T eL a)
  have hE : HEq e oneI := @leftUnitEqMod_inv_app A instA B instB C instC F G a
  have hK : HEq k oneI :=
    @pfWhiskerLeftEqToHom_inv_app A instA B instB C instC
      F H G (id_comp' G) a
  have hPaste := @heq_comp D HC
    (@StrongTrans.app A instA C instC T2 T qL a)
    (@StrongTrans.app A instA C instC T2 T lEq a)
    (@StrongTrans.app A instA C instC T2 T l0 a)
    i i i k e oneI oneI hq hy rfl hK hE
  have hReduce : oneI ≫ oneI = oneI := @Category.id_comp D HC i i oneI
  change HEq (k ≫ e) oneI
  exact hPaste.trans (heq_of_eq hReduce)

/-- The actual KR factor, using WR and the native strong-transformation
right unitor rather than a pointwise proxy. -/
private def rightFactorIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
    let T : A ⥤ᵖ C := F.comp G
    let T1 : A ⥤ᵖ C := Q.comp G
    let eR : T = T1 :=
      congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
    let qR : @StrongTrans A instA C instC T T1 :=
      @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
    let R : @StrongTrans A instA C instC T T1 :=
      hcomp (compCompIdInv F) (StrongTrans.id G)
    @Iso (@StrongTrans A instA C instC T T1)
      (@StrongTrans.homCategory A instA C instC T T1) R qR := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let r0 : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight (compCompIdInv F) G
  let eR : T = T1 :=
    congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
  let qR : @StrongTrans A instA C instC T T1 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
  let R : @StrongTrans A instA C instC T T1 :=
    hcomp (compCompIdInv F) (StrongTrans.id G)
  let nativeAC : Bicategory (A ⥤ᵖ C) := inferInstance
  let HC : Category (@StrongTrans A instA C instC T T1) :=
    @StrongTrans.homCategory A instA C instC T T1
  let id1 := @StrongTrans.id A instA C instC T1
  let rq := @StrongTrans.vcomp A instA C instC T T1 T1 qR id1
  let WR : @Iso (@StrongTrans A instA C instC T T1) HC r0 qR :=
    @rightCapIso A instA B instB C instC F G
  let liftR : @Iso (@StrongTrans A instA C instC T T1) HC R rq :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ C) nativeAC T T1 T1 r0 qR WR id1
  let unitR : @Iso (@StrongTrans A instA C instC T T1) HC rq qR :=
    @StrongTrans.rightUnitor A instA C instC T T1 qR
  exact @Iso.trans (@StrongTrans A instA C instC T T1) HC R rq qR liftR unitR

/-- KR's hom component is the selected kG.hom cap word. Only the genuine
right unitor at the identity is replaced by the native equal left unitor. -/
private theorem rightFactorIso_hom_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
       let T : A ⥤ᵖ C := F.comp G
       let T1 : A ⥤ᵖ C := Q.comp G
       let eR : T = T1 :=
         congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
       let qR : @StrongTrans A instA C instC T T1 :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
       let R : @StrongTrans A instA C instC T T1 :=
         hcomp (compCompIdInv F) (StrongTrans.id G)
       (@modIsoApp A instA C instC T T1 R qR
         (@rightFactorIso A instA B instB C instC F G) a).hom)
      (let x : C := G.obj (F.obj a)
       let i : x ⟶ x := @CategoryStruct.id C instC.toCategoryStruct x
       (G.mapId (F.obj a)).hom ▷ i ≫ (λ_ i).hom) := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let r0 : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight (compCompIdInv F) G
  let eR : T = T1 :=
    congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
  let qR : @StrongTrans A instA C instC T T1 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
  let R : @StrongTrans A instA C instC T T1 :=
    hcomp (compCompIdInv F) (StrongTrans.id G)
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let cG : @Iso D HC m i := G.mapId (F.obj a)
  let W := @rightCapIso A instA B instB C instC F G
  let w := (@modIsoApp A instA C instC T T1 r0 qR W a).hom
  let z : D := @StrongTrans.app A instA C instC T T1 qR a
  have hq : z = i := eq_of_heq
    (@eqToHom_pf_app_heq A instA C instC T T1 eR a)
  have hW : HEq w cG.hom :=
    @rightCapIso_hom_app A instA B instB C instC F G a
  have hWhisker : HEq (w ▷ i) (cG.hom ▷ i) :=
    @cellWhiskerRight_heq C instC x x x
      (@StrongTrans.app A instA C instC T T1 r0 a) z m i
      i i w cG.hom rfl hq rfl hW
  have hUnitor : HEq (ρ_ z).hom (ρ_ i).hom :=
    @rightUnitor_hom_heq C instC x x z i hq
  have hMiddle : z ≫ i = i ≫ i :=
    congrArg (fun t : D => t ≫ i) hq
  have hPaste := @heq_comp D HC
    (@StrongTrans.app A instA C instC T T1 R a) (z ≫ i) z
    (m ≫ i) (i ≫ i) i
    (w ▷ i) (ρ_ z).hom (cG.hom ▷ i) (ρ_ i).hom
    rfl hMiddle hq hWhisker hUnitor
  have hUnit : (ρ_ i).hom = (λ_ i).hom :=
    (@Bicategory.unitors_equal C instC x).symm
  have hWord : cG.hom ▷ i ≫ (ρ_ i).hom = cG.hom ▷ i ≫ (λ_ i).hom :=
    congrArg
      (fun t : @Quiver.Hom D HC.toCategoryStruct.toQuiver
        (i ≫ i) i =>
        cG.hom ▷ i ≫ t) hUnit
  change HEq (w ▷ i ≫ (ρ_ z).hom) (cG.hom ▷ i ≫ (λ_ i).hom)
  exact hPaste.trans (heq_of_eq hWord)

/-- KR's inv component is the selected kG.inv cap word. Only the genuine
right unitor at the identity is replaced by the native equal left unitor. -/
private theorem rightFactorIso_inv_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
       let T : A ⥤ᵖ C := F.comp G
       let T1 : A ⥤ᵖ C := Q.comp G
       let eR : T = T1 :=
         congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
       let qR : @StrongTrans A instA C instC T T1 :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
       let R : @StrongTrans A instA C instC T T1 :=
         hcomp (compCompIdInv F) (StrongTrans.id G)
       (@modIsoApp A instA C instC T T1 R qR
         (@rightFactorIso A instA B instB C instC F G) a).inv)
      (let x : C := G.obj (F.obj a)
       let i : x ⟶ x := @CategoryStruct.id C instC.toCategoryStruct x
       (λ_ i).inv ≫ (G.mapId (F.obj a)).inv ▷ i) := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let r0 : @StrongTrans A instA C instC T T1 :=
    pfWhiskerRight (compCompIdInv F) G
  let eR : T = T1 :=
    congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
  let qR : @StrongTrans A instA C instC T T1 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
  let R : @StrongTrans A instA C instC T T1 :=
    hcomp (compCompIdInv F) (StrongTrans.id G)
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let cG : @Iso D HC m i := G.mapId (F.obj a)
  let W := @rightCapIso A instA B instB C instC F G
  let w := (@modIsoApp A instA C instC T T1 r0 qR W a).inv
  let z : D := @StrongTrans.app A instA C instC T T1 qR a
  have hq : z = i := eq_of_heq
    (@eqToHom_pf_app_heq A instA C instC T T1 eR a)
  have hW : HEq w cG.inv :=
    @rightCapIso_inv_app A instA B instB C instC F G a
  have hWhisker : HEq (w ▷ i) (cG.inv ▷ i) :=
    @cellWhiskerRight_heq C instC x x x
      z (@StrongTrans.app A instA C instC T T1 r0 a) i m
      i i w cG.inv hq rfl rfl hW
  have hUnitor : HEq (ρ_ z).inv (ρ_ i).inv :=
    @rightUnitor_inv_heq C instC x x z i hq
  have hMiddle : z ≫ i = i ≫ i :=
    congrArg (fun t : D => t ≫ i) hq
  have hPaste := @heq_comp D HC
    z (z ≫ i) (@StrongTrans.app A instA C instC T T1 R a)
    i (i ≫ i) (m ≫ i)
    (ρ_ z).inv (w ▷ i) (ρ_ i).inv (cG.inv ▷ i)
    hq hMiddle rfl hUnitor hWhisker
  have hUnit : (ρ_ i).inv = (λ_ i).inv :=
    (@Bicategory.unitors_inv_equal C instC x).symm
  have hWord : (ρ_ i).inv ≫ cG.inv ▷ i = (λ_ i).inv ≫ cG.inv ▷ i :=
    congrArg
      (fun t : @Quiver.Hom D HC.toCategoryStruct.toQuiver
        i (i ≫ i) =>
        t ≫ cG.inv ▷ i) hUnit
  change HEq ((ρ_ z).inv ≫ w ▷ i) ((λ_ i).inv ≫ cG.inv ▷ i)
  exact hPaste.trans (heq_of_eq hWord)

/-- The actual KL factor. Its first native ModIso is pfWhiskerRightOne F H,
so the chosen H.mapId cap is retained before the left unitor and WL. -/
private def leftFactorIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
    let T2 : A ⥤ᵖ C := F.comp H
    let T : A ⥤ᵖ C := F.comp G
    let eL : T2 = T :=
      congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
    let qL : @StrongTrans A instA C instC T2 T :=
      @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
    let L : @StrongTrans A instA C instC T2 T :=
      hcomp (StrongTrans.id F) (compIdCompHom G)
    @Iso (@StrongTrans A instA C instC T2 T)
      (@StrongTrans.homCategory A instA C instC T2 T) L qL := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let T : A ⥤ᵖ C := F.comp G
  let l0 : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F (compIdCompHom G)
  let eL : T2 = T :=
    congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
  let qL : @StrongTrans A instA C instC T2 T :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
  let L : @StrongTrans A instA C instC T2 T :=
    hcomp (StrongTrans.id F) (compIdCompHom G)
  let nativeAC : Bicategory (A ⥤ᵖ C) := inferInstance
  let HC : Category (@StrongTrans A instA C instC T2 T) :=
    @StrongTrans.homCategory A instA C instC T2 T
  let HC22 : Category (@StrongTrans A instA C instC T2 T2) :=
    @StrongTrans.homCategory A instA C instC T2 T2
  let wrId : @StrongTrans A instA C instC T2 T2 :=
    pfWhiskerRight (StrongTrans.id F) H
  let id2 := @StrongTrans.id A instA C instC T2
  let lm := @StrongTrans.vcomp A instA C instC T2 T2 T id2 l0
  let one : @Iso (@StrongTrans A instA C instC T2 T2) HC22 wrId id2 :=
    pfWhiskerRightOne F H
  let liftL : @Iso (@StrongTrans A instA C instC T2 T) HC L lm :=
    @Bicategory.whiskerRightIso (A ⥤ᵖ C) nativeAC T2 T2 T wrId id2 one l0
  let unitL : @Iso (@StrongTrans A instA C instC T2 T) HC lm l0 :=
    @StrongTrans.leftUnitor A instA C instC T2 T l0
  let KL0 : @Iso (@StrongTrans A instA C instC T2 T) HC L l0 :=
    @Iso.trans (@StrongTrans A instA C instC T2 T) HC L lm l0 liftL unitL
  let WL : @Iso (@StrongTrans A instA C instC T2 T) HC l0 qL :=
    @leftCapIso A instA B instB C instC F G
  exact @Iso.trans (@StrongTrans A instA C instC T2 T) HC L l0 qL KL0 WL

/-- KL's hom component is the selected kH.hom word, including the actual
identity cap of H = (id B).comp G. -/
private theorem leftFactorIso_hom_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let T2 : A ⥤ᵖ C := F.comp H
       let T : A ⥤ᵖ C := F.comp G
       let eL : T2 = T :=
         congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
       let qL : @StrongTrans A instA C instC T2 T :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
       let L : @StrongTrans A instA C instC T2 T :=
         hcomp (StrongTrans.id F) (compIdCompHom G)
       (@modIsoApp A instA C instC T2 T L qL
         (@leftFactorIso A instA B instB C instC F G) a).hom)
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let x : C := G.obj (F.obj a)
       let i : x ⟶ x := @CategoryStruct.id C instC.toCategoryStruct x
       (H.mapId (F.obj a)).hom ▷ i ≫ (λ_ i).hom) := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let T : A ⥤ᵖ C := F.comp G
  let l0 : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F (compIdCompHom G)
  let eL : T2 = T :=
    congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
  let qL : @StrongTrans A instA C instC T2 T :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
  let L : @StrongTrans A instA C instC T2 T :=
    hcomp (StrongTrans.id F) (compIdCompHom G)
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let cH : @Iso D HC n i := H.mapId (F.obj a)
  let oneI := @CategoryStruct.id D HC.toCategoryStruct i
  let wrId : @StrongTrans A instA C instC T2 T2 :=
    pfWhiskerRight (StrongTrans.id F) H
  let id2 := @StrongTrans.id A instA C instC T2
  let one := pfWhiskerRightOne F H
  let w := (@modIsoApp A instA C instC T2 T2 wrId id2 one a).hom
  let WL := @leftCapIso A instA B instB C instC F G
  let e := (@modIsoApp A instA C instC T2 T l0 qL WL a).hom
  have hOne : HEq w cH.hom :=
    @pfWhiskerRightEqToHom_hom_app A instA B instB C instC
      F F (rfl : F = F) H a
  have hWhisker : HEq (w ▷ i) (cH.hom ▷ i) :=
    @cellWhiskerRight_heq C instC x x x
      n i n i i i w cH.hom rfl rfl rfl hOne
  have hBase := @heq_comp D HC
    (n ≫ i) (i ≫ i) i (n ≫ i) (i ≫ i) i
    (w ▷ i) (λ_ i).hom (cH.hom ▷ i) (λ_ i).hom
    rfl rfl rfl hWhisker HEq.rfl
  have hWL : HEq e oneI :=
    @leftCapIso_hom_app A instA B instB C instC F G a
  have hq : @StrongTrans.app A instA C instC T2 T qL a = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA C instC T2 T eL a)
  have hPaste := @heq_comp D HC
    (n ≫ i) i (@StrongTrans.app A instA C instC T2 T qL a)
    (n ≫ i) i i
    (w ▷ i ≫ (λ_ i).hom) e (cH.hom ▷ i ≫ (λ_ i).hom) oneI
    rfl rfl hq hBase hWL
  have hReduce : (cH.hom ▷ i ≫ (λ_ i).hom) ≫ oneI = cH.hom ▷ i ≫ (λ_ i).hom :=
    @Category.comp_id D HC (n ≫ i) i
      (cH.hom ▷ i ≫ (λ_ i).hom)
  change HEq ((w ▷ i ≫ (λ_ i).hom) ≫ e) (cH.hom ▷ i ≫ (λ_ i).hom)
  exact hPaste.trans (heq_of_eq hReduce)

/-- KL's inv component is the selected kH.inv word, including the actual
identity cap of H = (id B).comp G. -/
private theorem leftFactorIso_inv_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let T2 : A ⥤ᵖ C := F.comp H
       let T : A ⥤ᵖ C := F.comp G
       let eL : T2 = T :=
         congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
       let qL : @StrongTrans A instA C instC T2 T :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
       let L : @StrongTrans A instA C instC T2 T :=
         hcomp (StrongTrans.id F) (compIdCompHom G)
       (@modIsoApp A instA C instC T2 T L qL
         (@leftFactorIso A instA B instB C instC F G) a).inv)
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let x : C := G.obj (F.obj a)
       let i : x ⟶ x := @CategoryStruct.id C instC.toCategoryStruct x
       (λ_ i).inv ≫ (H.mapId (F.obj a)).inv ▷ i) := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let T : A ⥤ᵖ C := F.comp G
  let l0 : @StrongTrans A instA C instC T2 T :=
    pfWhiskerLeft F (compIdCompHom G)
  let eL : T2 = T :=
    congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
  let qL : @StrongTrans A instA C instC T2 T :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
  let L : @StrongTrans A instA C instC T2 T :=
    hcomp (StrongTrans.id F) (compIdCompHom G)
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let cH : @Iso D HC n i := H.mapId (F.obj a)
  let oneI := @CategoryStruct.id D HC.toCategoryStruct i
  let wrId : @StrongTrans A instA C instC T2 T2 :=
    pfWhiskerRight (StrongTrans.id F) H
  let id2 := @StrongTrans.id A instA C instC T2
  let one := pfWhiskerRightOne F H
  let w := (@modIsoApp A instA C instC T2 T2 wrId id2 one a).inv
  let WL := @leftCapIso A instA B instB C instC F G
  let e := (@modIsoApp A instA C instC T2 T l0 qL WL a).inv
  have hOne : HEq w cH.inv :=
    @pfWhiskerRightEqToHom_inv_app A instA B instB C instC
      F F (rfl : F = F) H a
  have hWhisker : HEq (w ▷ i) (cH.inv ▷ i) :=
    @cellWhiskerRight_heq C instC x x x
      i n i n i i w cH.inv rfl rfl rfl hOne
  have hBase := @heq_comp D HC
    i (i ≫ i) (n ≫ i) i (i ≫ i) (n ≫ i)
    (λ_ i).inv (w ▷ i) (λ_ i).inv (cH.inv ▷ i)
    rfl rfl rfl HEq.rfl hWhisker
  have hWL : HEq e oneI :=
    @leftCapIso_inv_app A instA B instB C instC F G a
  have hq : @StrongTrans.app A instA C instC T2 T qL a = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA C instC T2 T eL a)
  have hPaste := @heq_comp D HC
    (@StrongTrans.app A instA C instC T2 T qL a) i
    (n ≫ i) i i (n ≫ i)
    e ((λ_ i).inv ≫ w ▷ i) oneI ((λ_ i).inv ≫ cH.inv ▷ i)
    hq rfl rfl hWL hBase
  have hReduce : oneI ≫ ((λ_ i).inv ≫ cH.inv ▷ i) = (λ_ i).inv ≫ cH.inv ▷ i :=
    @Category.id_comp D HC i (n ≫ i)
      ((λ_ i).inv ≫ cH.inv ▷ i)
  change HEq (e ≫ ((λ_ i).inv ≫ w ▷ i)) ((λ_ i).inv ≫ cH.inv ▷ i)
  exact hPaste.trans (heq_of_eq hReduce)

/-- The four-stage point isomorphism used to identify the chosen inverse
component. Its construction retains both mapped identity caps and the weak unitors. -/
private def pointCapIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
    let x : C := G.obj (F.obj a)
    let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
    let HC : Category.{wC} D := instC.homCategory x x
    let i : D := @CategoryStruct.id C instC.toCategoryStruct x
    let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    @Iso D HC ((m ≫ i) ≫ (i ≫ (n ≫ i))) i := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let cG : @Iso D HC m i := G.mapId (F.obj a)
  let cH : @Iso D HC n i := H.mapId (F.obj a)
  let kG : @Iso D HC (m ≫ i) i := whiskerRightIso cG i ≪≫ λ_ i
  let kH : @Iso D HC (n ≫ i) i := whiskerRightIso cH i ≪≫ λ_ i
  exact whiskerRightIso kG (i ≫ (n ≫ i)) ≪≫
    whiskerLeftIso i
      (whiskerRightIso (@Iso.refl D HC i) (n ≫ i) ≪≫ whiskerLeftIso i kH) ≪≫
    whiskerLeftIso i (λ_ i) ≪≫ λ_ i

/-- The full native ModIso hom has the literal right-associated four-stage
point word, not merely the same endpoints. The equality-induced transports
are discharged using actual derived endpoint equalities. -/
private theorem modIso_hom_app_word (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let T : A ⥤ᵖ C := F.comp G
       let S := @source A instA B instB C instC F G
       let idT := @StrongTrans.id A instA C instC T
       (@modIsoApp A instA C instC T T S idT
         (@modIso A instA B instB C instC F G) a).hom)
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let x : C := G.obj (F.obj a)
       let i : x ⟶ x := @CategoryStruct.id C instC.toCategoryStruct x
       let n : x ⟶ x := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
       (((G.mapId (F.obj a)).hom ▷ i ≫ (λ_ i).hom) ▷ (i ≫ (n ≫ i))) ≫
         (i ◁ ((𝟙 i ▷ (n ≫ i)) ≫
           (i ◁ ((H.mapId (F.obj a)).hom ▷ i ≫ (λ_ i).hom)))) ≫
         (i ◁ (λ_ i).hom) ≫ (λ_ i).hom) := by
  let Q : A ⥤ᵖ B := F.comp (@Pseudofunctor.id B instB)
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let T : A ⥤ᵖ C := F.comp G
  let T1 : A ⥤ᵖ C := Q.comp G
  let T2 : A ⥤ᵖ C := F.comp H
  let eR : T = T1 :=
    congrArg (fun K : A ⥤ᵖ B => K.comp G) (comp_id' F).symm
  let eA : T1 = T2 := comp_assoc F (@Pseudofunctor.id B instB) G
  let eL : T2 = T :=
    congrArg (fun K : B ⥤ᵖ C => F.comp K) (id_comp' G)
  let qR : @StrongTrans A instA C instC T T1 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T T1 eR
  let qA : @StrongTrans A instA C instC T1 T2 :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T1 T2 eA
  let qL : @StrongTrans A instA C instC T2 T :=
    @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC) T2 T eL
  let R : @StrongTrans A instA C instC T T1 :=
    hcomp (compCompIdInv F) (StrongTrans.id G)
  let L : @StrongTrans A instA C instC T2 T :=
    hcomp (StrongTrans.id F) (compIdCompHom G)
  let S : @StrongTrans A instA C instC T T :=
    @source A instA B instB C instC F G
  let idT := @StrongTrans.id A instA C instC T
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let cG : @Iso D HC m i := G.mapId (F.obj a)
  let cH : @Iso D HC n i := H.mapId (F.obj a)
  let kG : @Iso D HC (m ≫ i) i := whiskerRightIso cG i ≪≫ λ_ i
  let kH : @Iso D HC (n ≫ i) i := whiskerRightIso cH i ≪≫ λ_ i
  let oneI := @CategoryStruct.id D HC.toCategoryStruct i
  let KR := @rightFactorIso A instA B instB C instC F G
  let KL := @leftFactorIso A instA B instB C instC F G
  let KA := @Iso.refl (@StrongTrans A instA C instC T1 T2)
    (@StrongTrans.homCategory A instA C instC T1 T2) qA
  let loop : @StrongTrans A instA C instC T T :=
    @StrongTrans.vcomp A instA C instC T T1 T qR
      (@StrongTrans.vcomp A instA C instC T1 T2 T qA qL)
  let Close := @eqToHomLoopIso A instA C instC T T1 T2 eR eA eL
  let r := (@modIsoApp A instA C instC T T1 R qR KR a).hom
  let k := (@modIsoApp A instA C instC T2 T L qL KL a).hom
  let ah := (@modIsoApp A instA C instC T1 T2 qA qA KA a).hom
  let ch := (@modIsoApp A instA C instC T T loop idT Close a).hom
  let zR : D := @StrongTrans.app A instA C instC T T1 qR a
  let zA : D := @StrongTrans.app A instA C instC T1 T2 qA a
  let zL : D := @StrongTrans.app A instA C instC T2 T qL a
  let lapp : D := @StrongTrans.app A instA C instC T2 T L a
  let al := (ah ▷ lapp) ≫ (zA ◁ k)
  let alWord := (oneI ▷ (n ≫ i)) ≫ (i ◁ kH.hom)
  let u := kG.hom ▷ (i ≫ (n ≫ i))
  let v := i ◁ alWord
  let l := i ◁ (λ_ i).hom
  let t := (λ_ i).hom
  let X := @modIsoApp A instA C instC T T S idT
    (@modIso A instA B instB C instC F G) a
  have hqR : zR = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA C instC T T1 eR a)
  have hqA : zA = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA C instC T1 T2 eA a)
  have hqL : zL = i :=
    eq_of_heq (@eqToHom_pf_app_heq A instA C instC T2 T eL a)
  have hKR : HEq r kG.hom :=
    @rightFactorIso_hom_app A instA B instB C instC F G a
  have hKL : HEq k kH.hom :=
    @leftFactorIso_hom_app A instA B instB C instC F G a
  have hKA : HEq ah oneI := @idCell_heq C instC x x zA i hqA
  have hAS : zA ≫ lapp = i ≫ (n ≫ i) :=
    congrArg (fun z : D => z ≫ (n ≫ i)) hqA
  have hAT : zA ≫ zL = i ≫ i :=
    (congrArg (fun z : D => z ≫ zL) hqA).trans
      (congrArg (fun z : D => i ≫ z) hqL)
  have hWA : HEq (ah ▷ lapp) (oneI ▷ (n ≫ i)) :=
    @cellWhiskerRight_heq C instC x x x
      zA zA i i lapp (n ≫ i) ah oneI hqA hqA rfl hKA
  have hWL : HEq (zA ◁ k) (i ◁ kH.hom) :=
    @cellWhiskerLeft_heq C instC x x x
      zA i lapp zL (n ≫ i) i k kH.hom hqA rfl hqL hKL
  have hAL := @heq_comp D HC
    (zA ≫ lapp) (zA ≫ lapp) (zA ≫ zL)
    (i ≫ (n ≫ i)) (i ≫ (n ≫ i)) (i ≫ i)
    (ah ▷ lapp) (zA ◁ k) (oneI ▷ (n ≫ i)) (i ◁ kH.hom)
    hAS hAS hAT hWA hWL
  have hFirst : HEq (r ▷ (zA ≫ lapp)) u :=
    @cellWhiskerRight_heq C instC x x x
      (@StrongTrans.app A instA C instC T T1 R a) zR (m ≫ i) i
      (zA ≫ lapp) (i ≫ (n ≫ i)) r kG.hom rfl hqR hAS hKR
  have hSecond : HEq (zR ◁ al) v :=
    @cellWhiskerLeft_heq C instC x x x
      zR i (zA ≫ lapp) (zA ≫ zL) (i ≫ (n ≫ i)) (i ≫ i)
      al alWord hqR hAS hAT hAL
  have hSource :
      @StrongTrans.app A instA C instC T T S a =
        (m ≫ i) ≫ (i ≫ (n ≫ i)) :=
    @source_app A instA B instB C instC F G a
  have hMiddle : zR ≫ (zA ≫ lapp) = i ≫ (i ≫ (n ≫ i)) :=
    (congrArg (fun z : D => z ≫ (zA ≫ lapp)) hqR).trans
      (congrArg (fun z : D => i ≫ z) hAS)
  have hLoop :
      @StrongTrans.app A instA C instC T T loop a = i ≫ (i ≫ i) := by
    change zR ≫ (zA ≫ zL) = i ≫ (i ≫ i)
    exact (congrArg (fun z : D => z ≫ (zA ≫ zL)) hqR).trans
      (congrArg (fun z : D => i ≫ z) hAT)
  have hPaste := @heq_comp D HC
    (@StrongTrans.app A instA C instC T T S a)
    (zR ≫ (zA ≫ lapp)) (@StrongTrans.app A instA C instC T T loop a)
    ((m ≫ i) ≫ (i ≫ (n ≫ i))) (i ≫ (i ≫ (n ≫ i))) (i ≫ (i ≫ i))
    (r ▷ (zA ≫ lapp)) (zR ◁ al) u v
    hSource hMiddle hLoop hFirst hSecond
  have hClose : HEq ch (l ≫ t) :=
    @eqToHomLoopIso_hom_app A instA C instC T T1 T2 eR eA eL a
  have hTotal := @heq_comp D HC
    (@StrongTrans.app A instA C instC T T S a)
    (@StrongTrans.app A instA C instC T T loop a) i
    ((m ≫ i) ≫ (i ≫ (n ≫ i))) (i ≫ (i ≫ i)) i
    ((r ▷ (zA ≫ lapp)) ≫ (zR ◁ al)) ch (u ≫ v) (l ≫ t)
    hSource hLoop rfl hPaste hClose
  have hProjection :
      X.hom = ((r ▷ (zA ≫ lapp)) ≫ (zR ◁ al)) ≫ ch :=
    rfl
  have hAssoc := @Category.assoc D HC
    ((m ≫ i) ≫ (i ≫ (n ≫ i))) (i ≫ (i ≫ (n ≫ i))) (i ≫ (i ≫ i)) i
    u v (l ≫ t)
  change HEq X.hom (u ≫ v ≫ l ≫ t)
  exact (heq_of_eq hProjection).trans (hTotal.trans (heq_of_eq hAssoc))

/-- The actual inverse component has the literal left-associated reverse
word. It follows from the completed forward comparison and the inverse
laws of the existing full ModIso, without replacing that inverse value. -/
private theorem modIso_inv_app_word (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let T : A ⥤ᵖ C := F.comp G
       let S := @source A instA B instB C instC F G
       let idT := @StrongTrans.id A instA C instC T
       (@modIsoApp A instA C instC T T S idT
         (@modIso A instA B instB C instC F G) a).inv)
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let x : C := G.obj (F.obj a)
       let i : x ⟶ x := @CategoryStruct.id C instC.toCategoryStruct x
       let n : x ⟶ x := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
       (((λ_ i).inv ≫ (i ◁ (λ_ i).inv)) ≫
         (i ◁ ((i ◁ ((λ_ i).inv ≫ (H.mapId (F.obj a)).inv ▷ i)) ≫
           (𝟙 i ▷ (n ≫ i))))) ≫
         (((λ_ i).inv ≫ (G.mapId (F.obj a)).inv ▷ i) ▷ (i ≫ (n ≫ i)))) := by
  let T : A ⥤ᵖ C := F.comp G
  let S := @source A instA B instB C instC F G
  let idT := @StrongTrans.id A instA C instC T
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let W : D := (m ≫ i) ≫ (i ≫ (n ≫ i))
  let s : D := @StrongTrans.app A instA C instC T T S a
  let X : @Iso D HC s i :=
    @modIsoApp A instA C instC T T S idT
      (@modIso A instA B instB C instC F G) a
  let P : @Iso D HC W i := @pointCapIso A instA B instB C instC F G a
  have hs : s = W := @source_app A instA B instB C instC F G a
  let XT : @Iso D HC W i :=
    @Iso.trans D HC W s i (@eqToIso D HC W s hs.symm) X
  have hForward : HEq X.hom P.hom :=
    @modIso_hom_app_word A instA B instB C instC F G a
  have hXT : HEq XT.hom X.hom :=
    @eqToHom_comp_heq D HC W i s X.hom hs.symm
  have hIso : XT = P :=
    @Iso.ext D HC W i XT P (eq_of_heq (hXT.trans hForward))
  have hInvEq : XT.inv = P.inv :=
    congrArg (fun K : @Iso D HC W i => @Iso.inv D HC W i K) hIso
  have hInvTransport : HEq XT.inv X.inv :=
    @comp_eqToHom_heq D HC i s W X.inv hs
  change HEq X.inv P.inv
  exact hInvTransport.symm.trans (heq_of_eq hInvEq)

end CategoryTheory.Pseudofunctor.BicatUnit

@[expose] public section

namespace CategoryTheory.Pseudofunctor.BicatUnit

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC vA vB vC uA uB uC

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]

/-- The four-stage point isomorphism for the right-first unit source, with
independent bicategory universes and the original target hom-category receiver. -/
def pointIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
    let x : C := G.obj (F.obj a)
    let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
    let HC : Category.{wC} D := instC.homCategory x x
    let i : D := @CategoryStruct.id C instC.toCategoryStruct x
    let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    @Iso D HC ((m ≫ i) ≫ (i ≫ (n ≫ i))) i := by
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let cG : @Iso D HC m i := G.mapId (F.obj a)
  let cH : @Iso D HC n i := H.mapId (F.obj a)
  let kG : @Iso D HC (m ≫ i) i := whiskerRightIso cG i ≪≫ λ_ i
  let kH : @Iso D HC (n ≫ i) i := whiskerRightIso cH i ≪≫ λ_ i
  exact whiskerRightIso kG (i ≫ (n ≫ i)) ≪≫
    whiskerLeftIso i
      (whiskerRightIso (@Iso.refl D HC i) (n ≫ i) ≪≫ whiskerLeftIso i kH) ≪≫
    whiskerLeftIso i (λ_ i) ≪≫ λ_ i

/-- The point Iso hom is the literal right-associated four-stage word,
with both actual identity caps and the native identity whiskering visible. -/
theorem pointIso_hom (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
     let x : C := G.obj (F.obj a)
     let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
     let HC : Category.{wC} D := instC.homCategory x x
     let i : D := @CategoryStruct.id C instC.toCategoryStruct x
     let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
     let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
     @Iso.hom D HC ((m ≫ i) ≫ (i ≫ (n ≫ i))) i
       (@pointIso A instA B instB C instC F G a)) =
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let x : C := G.obj (F.obj a)
       let i : x ⟶ x := @CategoryStruct.id C instC.toCategoryStruct x
       let n : x ⟶ x := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
       (((G.mapId (F.obj a)).hom ▷ i ≫ (λ_ i).hom) ▷ (i ≫ (n ≫ i))) ≫
         (i ◁ ((𝟙 i ▷ (n ≫ i)) ≫
           (i ◁ ((H.mapId (F.obj a)).hom ▷ i ≫ (λ_ i).hom)))) ≫
         (i ◁ (λ_ i).hom) ≫ (λ_ i).hom) :=
  rfl

/-- The point Iso inverse is the literal left-associated reverse word;
the two inverse identity caps are part of the chosen data. -/
theorem pointIso_inv (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
     let x : C := G.obj (F.obj a)
     let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
     let HC : Category.{wC} D := instC.homCategory x x
     let i : D := @CategoryStruct.id C instC.toCategoryStruct x
     let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
     let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
     @Iso.inv D HC ((m ≫ i) ≫ (i ≫ (n ≫ i))) i
       (@pointIso A instA B instB C instC F G a)) =
      (let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
       let x : C := G.obj (F.obj a)
       let i : x ⟶ x := @CategoryStruct.id C instC.toCategoryStruct x
       let n : x ⟶ x := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
       (((λ_ i).inv ≫ (i ◁ (λ_ i).inv)) ≫
         (i ◁ ((i ◁ ((λ_ i).inv ≫ (H.mapId (F.obj a)).inv ▷ i)) ≫
           (𝟙 i ▷ (n ≫ i))))) ≫
         (((λ_ i).inv ≫ (G.mapId (F.obj a)).inv ▷ i) ▷ (i ≫ (n ≫ i)))) :=
  rfl

/-- The actual full ModIso evaluates to the chosen point Iso after the
explicit source_app transport, in the original target hom-category. -/
theorem modIsoApp_eq_pointIso (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    let T : A ⥤ᵖ C := F.comp G
    let S := @source A instA B instB C instC F G
    let idT := @StrongTrans.id A instA C instC T
    let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
    let x : C := G.obj (F.obj a)
    let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
    let HC : Category.{wC} D := instC.homCategory x x
    let i : D := @CategoryStruct.id C instC.toCategoryStruct x
    let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
    let s : D := @StrongTrans.app A instA C instC T T S a
    let W : D := (m ≫ i) ≫ (i ≫ (n ≫ i))
    @modIsoApp A instA C instC T T S idT
        (@modIso A instA B instB C instC F G) a =
      @Iso.trans D HC s W i
        (@eqToIso D HC s W (@source_app A instA B instB C instC F G a))
        (@pointIso A instA B instB C instC F G a) := by
  let T : A ⥤ᵖ C := F.comp G
  let S := @source A instA B instB C instC F G
  let idT := @StrongTrans.id A instA C instC T
  let H : B ⥤ᵖ C := (@Pseudofunctor.id B instB).comp G
  let x : C := G.obj (F.obj a)
  let D := @Quiver.Hom C instC.toCategoryStruct.toQuiver x x
  let HC : Category.{wC} D := instC.homCategory x x
  let i : D := @CategoryStruct.id C instC.toCategoryStruct x
  let m : D := G.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let n : D := H.map (@CategoryStruct.id B instB.toCategoryStruct (F.obj a))
  let s : D := @StrongTrans.app A instA C instC T T S a
  let W : D := (m ≫ i) ≫ (i ≫ (n ≫ i))
  let X : @Iso D HC s i :=
    @modIsoApp A instA C instC T T S idT
      (@modIso A instA B instB C instC F G) a
  let P : @Iso D HC W i := @pointIso A instA B instB C instC F G a
  have hs : s = W := @source_app A instA B instB C instC F G a
  let Y : @Iso D HC s i :=
    @Iso.trans D HC s W i (@eqToIso D HC s W hs) P
  have hForward : HEq X.hom P.hom :=
    @modIso_hom_app_word A instA B instB C instC F G a
  have hTransport : HEq Y.hom P.hom :=
    @eqToHom_comp_heq D HC s i W P.hom hs
  change X = Y
  exact @Iso.ext D HC s i X Y
    (eq_of_heq (hForward.trans hTransport.symm))

end CategoryTheory.Pseudofunctor.BicatUnit

/-! ## Unit padding for arbitrary precomposition points -/

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe wB wC vB vC uB uC

/-- The full native E8 removes only its actual weak unit padding. -/
theorem preComp_unitPadding
    (B : Type uB) [Bicategory.{wB, vB} B]
    (C : Type uC) [Bicategory.{wC, vC} C]
    (G0 G1 G2 : B ⥤ᵖ C)
    (eta : StrongTrans G0 G1) (theta : StrongTrans G1 G2) (b : B) :
    let i : b ⟶ b := 𝟙 b
    let x0 := G0.obj b
    let x1 := G1.obj b
    let x2 := G2.obj b
    let PC00 := x0 ⟶ x0
    let HC00 : Category PC00 := @Bicategory.homCategory C inferInstance x0 x0
    let PC11 := x1 ⟶ x1
    let HC11 : Category PC11 := @Bicategory.homCategory C inferInstance x1 x1
    let PC01 := x0 ⟶ x1
    let HC01 : Category PC01 := @Bicategory.homCategory C inferInstance x0 x1
    let PC12 := x1 ⟶ x2
    let HC12 : Category PC12 := @Bicategory.homCategory C inferInstance x1 x2
    let PC02 := x0 ⟶ x2
    let HC02 : Category PC02 := @Bicategory.homCategory C inferInstance x0 x2
    let j0 : PC00 := 𝟙 x0
    let j1 : PC11 := 𝟙 x1
    let n0 : PC00 := G0.map i
    let n1 : PC11 := G1.map i
    let u : PC01 := eta.app b
    let v : PC12 := theta.app b
    let g : PC02 := u ≫ v
    let d0 : PC00 := G0.map (i ≫ i)
    let epsilon0 : @Iso PC00 HC00 n0 j0 := G0.mapId b
    let epsilon1 : @Iso PC11 HC11 n1 j1 := G1.mapId b
    let l0 : @Iso PC00 HC00 n0 d0 :=
      G0.map₂Iso (a := b) (b := b) (f := i) (g := i ≫ i) (λ_ i).symm
    let c0 : @Iso PC00 HC00 d0 (n0 ≫ n0) := G0.mapComp i i
    let sigma : @Iso PC01 HC01 (n0 ≫ u) (u ≫ n1) := eta.naturality i
    let tauU : @Iso PC01 HC01 (n0 ≫ u) u :=
      whiskerRightIso epsilon0 u ≪≫ λ_ u
    let tauV : @Iso PC12 HC12 (n1 ≫ v) v :=
      whiskerRightIso epsilon1 v ≪≫ λ_ v
    let tauG : @Iso PC02 HC02 (n0 ≫ g) g :=
      whiskerRightIso epsilon0 g ≪≫ λ_ g
    let E8 : @Iso PC02 HC02 (n0 ≫ g) ((n0 ≫ u) ≫ (n1 ≫ v)) :=
      whiskerRightIso l0 g ≪≫ whiskerRightIso c0 g ≪≫
        (α_ n0 n0 g) ≪≫ whiskerLeftIso n0 (α_ n0 u v).symm ≪≫
        whiskerLeftIso n0 (whiskerRightIso sigma v) ≪≫
        (α_ n0 (u ≫ n1) v).symm ≪≫
        whiskerRightIso (α_ n0 u n1).symm v ≪≫ (α_ (n0 ≫ u) n1 v)
    (E8 ≪≫ whiskerRightIso tauU (n1 ≫ v) ≪≫ whiskerLeftIso u tauV) = tauG ∧
      E8.hom ≫ (tauU.hom ▷ (n1 ≫ v)) ≫ (u ◁ tauV.hom) = tauG.hom ∧
      (u ◁ tauV.inv) ≫ (tauU.inv ▷ (n1 ≫ v)) ≫ E8.inv = tauG.inv := by
  intro i x0 x1 x2 PC00 HC00 PC11 HC11 PC01 HC01 PC12 HC12 PC02 HC02
    j0 j1 n0 n1 u v g d0 epsilon0 epsilon1 l0 c0 sigma tauU tauV tauG E8
  let : Category PC00 := HC00
  let : Category PC11 := HC11
  let : Category PC01 := HC01
  let : Category PC12 := HC12
  let : Category PC02 := HC02
  -- These proof-local expressions keep the actual epsilon0 and right endpoint.
  let tau0 (Y : C) (f : x0 ⟶ Y) : n0 ≫ f ≅ f :=
    whiskerRightIso epsilon0 f ≪≫ λ_ f
  have hTauNatural :
      ∀ (Y : C) (s t : x0 ⟶ Y) (delta : s ⟶ t),
        n0 ◁ delta ≫ (tau0 Y t).hom = (tau0 Y s).hom ≫ delta := by
    intro Y s t delta
    change n0 ◁ delta ≫ ((epsilon0.hom ▷ t) ≫ (λ_ t).hom) =
      ((epsilon0.hom ▷ s) ≫ (λ_ s).hom) ≫ delta
    rw [reassoc_of% (whisker_exchange epsilon0.hom delta),
      leftUnitor_naturality delta]
    exact (Category.assoc _ _ _).symm
  have hTauComp :
      ∀ (Y Z : C) (f : x0 ⟶ Y) (h : Y ⟶ Z),
        (α_ n0 f h).inv ≫ ((tau0 Y f).hom ▷ h) =
          (tau0 Z (f ≫ h)).hom := by
    intro Y Z f h
    change (α_ n0 f h).inv ≫ (((epsilon0.hom ▷ f) ≫ (λ_ f).hom) ▷ h) =
      (epsilon0.hom ▷ (f ≫ h)) ≫ (λ_ (f ≫ h)).hom
    rw [comp_whiskerRight,
      ← reassoc_of% (associator_inv_naturality_left epsilon0.hom f h),
      ← leftUnitor_comp f h]
  -- Bank the COMPLETE original sigma value before using its hom.
  have hSigmaValue : sigma =
      whiskerRightIso epsilon0 u ≪≫ (λ_ u) ≪≫ (ρ_ u).symm ≪≫
        whiskerLeftIso u epsilon1.symm :=
    StrongTrans.naturality_id_iso eta b
  let sigmaTail : @Iso PC01 HC01 (u ≫ n1) (u ≫ j1) :=
    whiskerLeftIso u epsilon1
  have hTailSymm : whiskerLeftIso u epsilon1.symm = sigmaTail.symm := rfl
  have hSigmaPacked : sigma = tauU ≪≫ (ρ_ u).symm ≪≫ sigmaTail.symm := by
    rw [hSigmaValue, hTailSymm]
    exact (Iso.trans_assoc (whiskerRightIso epsilon0 u) (λ_ u)
      ((ρ_ u).symm ≪≫ sigmaTail.symm)).symm
  have hSigmaWhole :
      sigma ≪≫ sigmaTail = tauU ≪≫ (ρ_ u).symm := by
    rw [hSigmaPacked]
    have hAssoc1 := @_root_.CategoryTheory.Iso.trans_assoc PC01 HC01
      (n0 ≫ u) u (u ≫ n1) (u ≫ j1)
      tauU ((ρ_ u).symm ≪≫ sigmaTail.symm) sigmaTail
    have hAssoc2 := @_root_.CategoryTheory.Iso.trans_assoc PC01 HC01
      u (u ≫ j1) (u ≫ n1) (u ≫ j1)
      (ρ_ u).symm sigmaTail.symm sigmaTail
    have hTailCancel := @_root_.CategoryTheory.Iso.symm_self_id PC01 HC01
      (u ≫ n1) (u ≫ j1) sigmaTail
    have hTailJoin :=
      hAssoc2.trans
        ((congrArg (fun I : @Iso PC01 HC01 (u ≫ j1) (u ≫ j1) =>
          (ρ_ u).symm ≪≫ I) hTailCancel).trans
          (@_root_.CategoryTheory.Iso.trans_refl PC01 HC01
            u (u ≫ j1) (ρ_ u).symm))
    exact hAssoc1.trans
      (congrArg (fun I : @Iso PC01 HC01 u (u ≫ j1) => tauU ≪≫ I) hTailJoin)
  have hSigmaBalance : sigma.hom ≫ (u ◁ epsilon1.hom) =
      tauU.hom ≫ (ρ_ u).inv :=
    congrArg (fun I : @Iso PC01 HC01 (n0 ≫ u) (u ≫ j1) => I.hom) hSigmaWhole
  -- Preserve both weak unit fields: sigma's epsilon1 pair cancels, epsilon0 remains.
  have hInner :
      (sigma.hom ▷ v) ≫ (α_ u n1 v).hom ≫ (u ◁ tauV.hom) =
        tauU.hom ▷ v := by
    change (sigma.hom ▷ v) ≫ (α_ u n1 v).hom ≫
      u ◁ ((epsilon1.hom ▷ v) ≫ (λ_ v).hom) = _
    rw [whiskerLeft_comp,
      ← reassoc_of% (associator_naturality_middle u epsilon1.hom v),
      triangle_assoc_comp_left u v, ← comp_whiskerRight_assoc, hSigmaBalance]
    rw [← _root_.CategoryTheory.Bicategory.comp_whiskerRight]
    have hRhoCancel : (tauU.hom ≫ (ρ_ u).inv) ≫ (ρ_ u).hom = tauU.hom := by
      rw [_root_.CategoryTheory.Category.assoc,
        _root_.CategoryTheory.Iso.inv_hom_id, _root_.CategoryTheory.Category.comp_id]
    exact congrArg (fun cell : n0 ≫ u ⟶ u => cell ▷ v) hRhoCancel
  have hLiftInner :
      n0 ◁ (sigma.hom ▷ v) ≫ n0 ◁ (α_ u n1 v).hom ≫
        n0 ◁ (u ◁ tauV.hom) = n0 ◁ (tauU.hom ▷ v) := by
    simpa only [whiskerLeft_comp] using
      congrArg (fun cell : (n0 ≫ u) ≫ v ⟶ u ≫ v => n0 ◁ cell) hInner
  have hLiftComp :
      n0 ◁ (α_ n0 u v).inv ≫ n0 ◁ (tauU.hom ▷ v) =
        n0 ◁ tauG.hom := by
    simpa only [whiskerLeft_comp] using
      congrArg (fun cell : n0 ≫ g ⟶ g => n0 ◁ cell) (hTauComp x1 x2 u v)
  -- The original last three alpha factors move the actual tauU, not a strict proxy.
  have hLast :
      (α_ n0 (u ≫ n1) v).inv ≫ ((α_ n0 u n1).inv ▷ v) ≫
        (α_ (n0 ≫ u) n1 v).hom ≫ (tauU.hom ▷ (n1 ≫ v)) ≫
        (u ◁ tauV.hom) =
      n0 ◁ (α_ u n1 v).hom ≫ n0 ◁ (u ◁ tauV.hom) ≫ tauG.hom := by
    rw [← reassoc_of% (associator_naturality_left tauU.hom n1 v),
      ← comp_whiskerRight_assoc, hTauComp x1 x1 u n1,
      reassoc_of% (hTauComp x1 x2 (u ≫ n1) v),
      ← reassoc_of% (hTauNatural x2 ((u ≫ n1) ≫ v) (u ≫ (n1 ≫ v))
        (α_ u n1 v).hom),
      ← hTauNatural x2 (u ≫ (n1 ≫ v)) (u ≫ v) (u ◁ tauV.hom)]
  have hSuffix :
      (α_ n0 n0 g).hom ≫ n0 ◁ (α_ n0 u v).inv ≫
        n0 ◁ (sigma.hom ▷ v) ≫ (α_ n0 (u ≫ n1) v).inv ≫
        ((α_ n0 u n1).inv ▷ v) ≫ (α_ (n0 ≫ u) n1 v).hom ≫
        (tauU.hom ▷ (n1 ≫ v)) ≫ (u ◁ tauV.hom) =
      (((n0 ◁ epsilon0.hom) ≫ (ρ_ n0).hom) ▷ g) ≫ tauG.hom := by
    rw [hLast, reassoc_of% hLiftInner, reassoc_of% hLiftComp]
    change (α_ n0 n0 g).hom ≫
      n0 ◁ ((epsilon0.hom ▷ g) ≫ (λ_ g).hom) ≫ tauG.hom = _
    rw [whiskerLeft_comp]
    simp only [_root_.CategoryTheory.Category.assoc]
    rw [
      ← reassoc_of% (associator_naturality_middle n0 epsilon0.hom g),
      reassoc_of% (triangle_assoc_comp_left n0 g), ← comp_whiskerRight_assoc]
  -- Bank the actual SOURCE unitors and whole mapped-right-unitor constraint.
  have hSourceUnit : (λ_ i) = ρ_ i := Iso.ext (unitors_equal (a := b))
  have hMappedUnit : l0 = G0.map₂Iso (ρ_ i).symm :=
    congrArg (fun I : i ≫ i ≅ i => G0.map₂Iso I.symm) hSourceUnit
  let foldN : @Iso PC00 HC00 (n0 ≫ n0) n0 :=
    whiskerLeftIso n0 epsilon0 ≪≫ ρ_ n0
  have hRightImage : G0.map₂Iso (ρ_ i) = c0 ≪≫ foldN :=
    G0.map₂Iso_rightUnitor i
  have hImageInverse : l0 = (c0 ≪≫ foldN).symm :=
    hMappedUnit.trans
      ((show G0.map₂Iso (ρ_ i).symm = (G0.map₂Iso (ρ_ i)).symm from rfl).trans
        (congrArg (fun I : @Iso PC00 HC00 d0 n0 => I.symm) hRightImage))
  have hPrefix : l0 ≪≫ c0 ≪≫ foldN = Iso.refl n0 :=
    (congrArg (fun I : @Iso PC00 HC00 n0 d0 => I ≪≫ c0 ≪≫ foldN)
      hImageInverse).trans (Iso.symm_self_id (c0 ≪≫ foldN))
  have hPrefixHom : l0.hom ≫ c0.hom ≫ foldN.hom = 𝟙 n0 :=
    congrArg (fun I : @Iso PC00 HC00 n0 n0 => I.hom) hPrefix
  have hThreeWhiskers :
      (l0.hom ▷ g) ≫ (c0.hom ▷ g) ≫ (foldN.hom ▷ g) =
        (l0.hom ≫ c0.hom ≫ foldN.hom) ▷ g := by
    simp only [comp_whiskerRight]
  have hHom :
      E8.hom ≫ (tauU.hom ▷ (n1 ≫ v)) ≫ (u ◁ tauV.hom) = tauG.hom := by
    dsimp only [E8]
    simp only [_root_.CategoryTheory.Iso.trans_hom,
      _root_.CategoryTheory.Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      _root_.CategoryTheory.Category.assoc]
    change (l0.hom ▷ g) ≫ (c0.hom ▷ g) ≫ (α_ n0 n0 g).hom ≫
      n0 ◁ (α_ n0 u v).inv ≫ n0 ◁ (sigma.hom ▷ v) ≫
      (α_ n0 (u ≫ n1) v).inv ≫ ((α_ n0 u n1).inv ▷ v) ≫
      (α_ (n0 ≫ u) n1 v).hom ≫ (tauU.hom ▷ (n1 ≫ v)) ≫
      (u ◁ tauV.hom) = _
    rw [hSuffix]
    change (l0.hom ▷ g) ≫ (c0.hom ▷ g) ≫ (foldN.hom ▷ g) ≫ tauG.hom = _
    rw [reassoc_of% hThreeWhiskers, hPrefixHom, id_whiskerRight, Category.id_comp]
  have hWhole :
      (E8 ≪≫ whiskerRightIso tauU (n1 ≫ v) ≪≫ whiskerLeftIso u tauV) = tauG :=
    Iso.ext hHom
  have hProjectedInv := congrArg
    (fun I : @Iso PC02 HC02 (n0 ≫ g) g => I.inv) hWhole
  have hInv : (u ◁ tauV.inv) ≫ (tauU.inv ▷ (n1 ≫ v)) ≫ E8.inv = tauG.inv := by
    simpa only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
      using hProjectedInv
  exact ⟨hWhole, hHom, hInv⟩

end CategoryTheory.Pseudofunctor
