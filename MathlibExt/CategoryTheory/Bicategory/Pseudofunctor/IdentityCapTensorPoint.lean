/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IdentityCapPasting

/-!
# Cap calculations for the complete original tensor point values

The point values below are the complete component formulas of the actual
left-first composition pseudofunctor and its two fixed sections. The cap
calculations use the original middle and target weak identity comparisons.
The general readbacks retain arbitrary weak pseudofunctors and all object,
one-cell and two-cell universes independently.
-/

namespace CategoryTheory.Bicategory.IdentityCaps

universe w v u

variable {E : Type u} [Bicategory.{w, v} E]

noncomputable section

/-- The entire four-stage precomposition point value retains its middle weak cap. -/
def precompositionPoint {x y z : E} (p : x ⟶ y) (q : y ⟶ z)
    (g : y ⟶ y) (h : z ⟶ z) (k : g ≅ 𝟙 y) :
    (p ≫ q) ≫ h ≅ (p ≫ g) ≫ (q ≫ h) :=
  α_ p q h ≪≫ whiskerLeftIso p (λ_ (q ≫ h)).symm ≪≫
    whiskerLeftIso p (whiskerRightIso k.symm (q ≫ h)) ≪≫
      (α_ p g (q ≫ h)).symm

/-- All four original precomposition stages preserve the independently selected caps. -/
theorem precompositionPoint_eq_comparison {x : E} {p q g h : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (k : g ≅ 𝟙 x) (l : h ≅ 𝟙 x) :
    precompositionPoint p q g h k =
      NormalizedIdentityTriangles.comparison (compIdentityCap (compIdentityCap c d) l)
        (compIdentityCap (compIdentityCap c k) (compIdentityCap d l)) := by
  let cq := compIdentityCap d l
  let c0 := compIdentityCap (compIdentityCap c d) l
  let c1 := compIdentityCap c cq
  let c2 := compIdentityCap c (compIdentityCap (Iso.refl (𝟙 x)) cq)
  let c3 := compIdentityCap c (compIdentityCap k cq)
  let c4 := compIdentityCap (compIdentityCap c k) cq
  let A := α_ p q h
  let B := whiskerLeftIso p (λ_ (q ≫ h)).symm
  let C := whiskerLeftIso p (whiskerRightIso k.symm (q ≫ h))
  let D := (α_ p g (q ≫ h)).symm
  have hA : A = NormalizedIdentityTriangles.comparison c0 c1 := associator_comparison c d l
  have hUnit : (λ_ (q ≫ h)).symm =
      NormalizedIdentityTriangles.comparison cq (compIdentityCap (Iso.refl (𝟙 x)) cq) :=
    symm_eq_comparison _ _ _ (leftUnitor_comparison cq)
  have hB : B = NormalizedIdentityTriangles.comparison c1 c2 :=
    whiskerLeft_eq_comparison c cq (compIdentityCap (Iso.refl (𝟙 x)) cq)
      (λ_ (q ≫ h)).symm hUnit
  have hK : whiskerRightIso k.symm (q ≫ h) =
      NormalizedIdentityTriangles.comparison (compIdentityCap (Iso.refl (𝟙 x)) cq) (compIdentityCap k cq) :=
    whiskerRight_eq_comparison (Iso.refl (𝟙 x)) k cq k.symm (cap_symm_comparison k)
  have hC : C = NormalizedIdentityTriangles.comparison c2 c3 :=
    whiskerLeft_eq_comparison c (compIdentityCap (Iso.refl (𝟙 x)) cq)
      (compIdentityCap k cq) (whiskerRightIso k.symm (q ≫ h)) hK
  have hD : D = NormalizedIdentityTriangles.comparison c3 c4 :=
    symm_eq_comparison _ _ _ (associator_comparison c k cq)
  have hAB : A ≪≫ B = NormalizedIdentityTriangles.comparison c0 c2 :=
    trans_eq_comparison c0 c1 c2 A B hA hB
  have hCD : C ≪≫ D = NormalizedIdentityTriangles.comparison c2 c4 :=
    trans_eq_comparison c2 c3 c4 C D hC hD
  change A ≪≫ B ≪≫ C ≪≫ D = NormalizedIdentityTriangles.comparison c0 c4
  simpa only [Iso.trans_assoc] using
    trans_eq_comparison c0 c2 c4 (A ≪≫ B) (C ≪≫ D) hAB hCD

/-- Both directions of the complete precomposition point retain all four input caps. -/
theorem precompositionPoint_symm_eq_comparison {x : E} {p q g h : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (k : g ≅ 𝟙 x) (l : h ≅ 𝟙 x) :
    (precompositionPoint p q g h k).symm =
      NormalizedIdentityTriangles.comparison (compIdentityCap (compIdentityCap c k) (compIdentityCap d l))
        (compIdentityCap (compIdentityCap c d) l) := by
  rw [precompositionPoint_eq_comparison c d k l, comparison_symm]

end
end CategoryTheory.Bicategory.IdentityCaps

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC wD vD uD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

noncomputable section

/-- The whole four-stage postcomposition value retains its actual weak compositor. -/
def postcompositionIdentityCapPoint (Q : B ⥤ᵖ C) {x y z : B}
    (p : x ⟶ y) (q : y ⟶ z) :
    𝟙 (Q.obj x) ≫ Q.map (p ≫ q) ≅
      (𝟙 (Q.obj x) ≫ Q.map p) ≫ (𝟙 (Q.obj y) ≫ Q.map q) :=
  λ_ (Q.map (p ≫ q)) ≪≫ Q.mapComp p q ≪≫
    whiskerRightIso (λ_ (Q.map p)).symm (Q.map q) ≪≫
      whiskerLeftIso (𝟙 (Q.obj x) ≫ Q.map p) (λ_ (Q.map q)).symm

/-- Each original postcomposition stage preserves the full mapped input cap. -/
theorem postcompositionIdentityCapPoint_eq_comparison (Q : B ⥤ᵖ C)
    {x : B} {p q : x ⟶ x} (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    postcompositionIdentityCapPoint Q p q = NormalizedIdentityTriangles.comparison
      (compIdentityCap (Iso.refl (𝟙 (Q.obj x))) (mapIdentityCap Q (compIdentityCap c d)))
      (compIdentityCap (compIdentityCap (Iso.refl (𝟙 (Q.obj x))) (mapIdentityCap Q c))
        (compIdentityCap (Iso.refl (𝟙 (Q.obj x))) (mapIdentityCap Q d))) := by
  let i := 𝟙 (Q.obj x)
  let cp := mapIdentityCap Q c
  let cq := mapIdentityCap Q d
  let cw := mapIdentityCap Q (compIdentityCap c d)
  let c0 := compIdentityCap (Iso.refl i) cw
  let c1 := cw
  let c2 := compIdentityCap cp cq
  let c3 := compIdentityCap (compIdentityCap (Iso.refl i) cp) cq
  let c4 := compIdentityCap (compIdentityCap (Iso.refl i) cp)
    (compIdentityCap (Iso.refl i) cq)
  let A := λ_ (Q.map (p ≫ q))
  let B := Q.mapComp p q
  let C := whiskerRightIso (λ_ (Q.map p)).symm (Q.map q)
  let D := whiskerLeftIso (i ≫ Q.map p) (λ_ (Q.map q)).symm
  have hA : A = NormalizedIdentityTriangles.comparison c0 c1 := IdentityCaps.leftUnitor_comparison cw
  have hB : B = NormalizedIdentityTriangles.comparison c1 c2 := mapComp_identityCap_comparison Q c d
  have hUnitP : (λ_ (Q.map p)).symm =
      NormalizedIdentityTriangles.comparison cp (compIdentityCap (Iso.refl i) cp) :=
    IdentityCaps.symm_eq_comparison _ _ _ (IdentityCaps.leftUnitor_comparison cp)
  have hC : C = NormalizedIdentityTriangles.comparison c2 c3 :=
    IdentityCaps.whiskerRight_eq_comparison cp (compIdentityCap (Iso.refl i) cp)
      cq (λ_ (Q.map p)).symm hUnitP
  have hUnitQ : (λ_ (Q.map q)).symm =
      NormalizedIdentityTriangles.comparison cq (compIdentityCap (Iso.refl i) cq) :=
    IdentityCaps.symm_eq_comparison _ _ _ (IdentityCaps.leftUnitor_comparison cq)
  have hD : D = NormalizedIdentityTriangles.comparison c3 c4 :=
    IdentityCaps.whiskerLeft_eq_comparison (compIdentityCap (Iso.refl i) cp)
      cq (compIdentityCap (Iso.refl i) cq) (λ_ (Q.map q)).symm hUnitQ
  have hAB : A ≪≫ B = NormalizedIdentityTriangles.comparison c0 c2 :=
    IdentityCaps.trans_eq_comparison c0 c1 c2 A B hA hB
  have hCD : C ≪≫ D = NormalizedIdentityTriangles.comparison c2 c4 :=
    IdentityCaps.trans_eq_comparison c2 c3 c4 C D hC hD
  change A ≪≫ B ≪≫ C ≪≫ D = NormalizedIdentityTriangles.comparison c0 c4
  simpa only [Iso.trans_assoc] using
    IdentityCaps.trans_eq_comparison c0 c2 c4 (A ≪≫ B) (C ≪≫ D) hAB hCD

/-- The inverse original postcomposition point retains the target and input caps separately. -/
theorem postcompositionIdentityCapPoint_symm_eq_comparison (Q : B ⥤ᵖ C)
    {x : B} {p q : x ⟶ x} (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    (postcompositionIdentityCapPoint Q p q).symm = NormalizedIdentityTriangles.comparison
      (compIdentityCap (compIdentityCap (Iso.refl (𝟙 (Q.obj x))) (mapIdentityCap Q c))
        (compIdentityCap (Iso.refl (𝟙 (Q.obj x))) (mapIdentityCap Q d)))
      (compIdentityCap (Iso.refl (𝟙 (Q.obj x))) (mapIdentityCap Q (compIdentityCap c d))) := by
  rw [postcompositionIdentityCapPoint_eq_comparison Q c d, IdentityCaps.comparison_symm]

/-- The entire original associator point core keeps its actual mapped compositor. -/
def compositionAssociatorIdentityCapPoint (H : C ⥤ᵖ D)
    {x : D} {a b c : C} (r : x ⟶ H.obj a) (q : a ⟶ b) (p : b ⟶ c) :
    r ≫ H.map (q ≫ p) ≅ (r ≫ H.map q) ≫ H.map p :=
  whiskerLeftIso r (H.mapComp q p) ≪≫ (α_ r (H.map q) (H.map p)).symm

/-- The entire associator core retains the three independently mapped identity caps. -/
theorem compositionAssociatorIdentityCapPoint_eq_comparison (H : C ⥤ᵖ D)
    {a : C} {q p : a ⟶ a} {r : H.obj a ⟶ H.obj a}
    (c : r ≅ 𝟙 (H.obj a)) (d : q ≅ 𝟙 a) (e : p ≅ 𝟙 a) :
    compositionAssociatorIdentityCapPoint H r q p = NormalizedIdentityTriangles.comparison
      (compIdentityCap c (mapIdentityCap H (compIdentityCap d e)))
      (compIdentityCap (compIdentityCap c (mapIdentityCap H d)) (mapIdentityCap H e)) := by
  let cd := mapIdentityCap H d
  let ce := mapIdentityCap H e
  let c0 := compIdentityCap c (mapIdentityCap H (compIdentityCap d e))
  let c1 := compIdentityCap c (compIdentityCap cd ce)
  let c2 := compIdentityCap (compIdentityCap c cd) ce
  let A := whiskerLeftIso r (H.mapComp q p)
  let B := (α_ r (H.map q) (H.map p)).symm
  have hA : A = NormalizedIdentityTriangles.comparison c0 c1 :=
    IdentityCaps.whiskerLeft_eq_comparison c (mapIdentityCap H (compIdentityCap d e))
      (compIdentityCap cd ce) (H.mapComp q p) (mapComp_identityCap_comparison H d e)
  have hB : B = NormalizedIdentityTriangles.comparison c1 c2 :=
    IdentityCaps.symm_eq_comparison _ _ _ (IdentityCaps.associator_comparison c cd ce)
  exact IdentityCaps.trans_eq_comparison c0 c1 c2 A B hA hB

/-- Both source associator directions preserve their entire original cap choices. -/
theorem compositionAssociatorIdentityCapPoint_symm_eq_comparison (H : C ⥤ᵖ D)
    {a : C} {q p : a ⟶ a} {r : H.obj a ⟶ H.obj a}
    (c : r ≅ 𝟙 (H.obj a)) (d : q ≅ 𝟙 a) (e : p ≅ 𝟙 a) :
    (compositionAssociatorIdentityCapPoint H r q p).symm = NormalizedIdentityTriangles.comparison
      (compIdentityCap (compIdentityCap c (mapIdentityCap H d)) (mapIdentityCap H e))
      (compIdentityCap c (mapIdentityCap H (compIdentityCap d e))) := by
  rw [compositionAssociatorIdentityCapPoint_eq_comparison H c d e,
    IdentityCaps.comparison_symm]

end
end CategoryTheory.Pseudofunctor
