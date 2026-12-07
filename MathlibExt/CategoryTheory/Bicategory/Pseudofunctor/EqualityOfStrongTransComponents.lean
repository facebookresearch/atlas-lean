/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransExt
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.Isos

/-!
# Equality of full weak pseudofunctors and their equality strong transformations

Equality components and actual equality naturality identify both complete cell
maps. The original identity and composition coherence recover the full comparison
Isos. The same components and naturalities identify the entire transformation.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] [Bicategory.Strict B]

private theorem whiskerRight_id_HEq {a b : B} {f g : a ⟶ b} (gamma : f ⟶ g) :
    HEq (gamma ▷ 𝟙 b) gamma := by
  rw [whiskerRight_id]
  simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem id_whiskerLeft_HEq {a b : B} {f g : a ⟶ b} (gamma : f ⟶ g) :
    HEq (𝟙 a ◁ gamma) gamma := by
  rw [id_whiskerLeft]
  simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

private theorem map_HEq_of_equality_square {a a' b b' : B}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
    {i : a ⟶ a'} {j : b ⟶ b'}
    (hi : HEq i (𝟙 a)) (hj : HEq j (𝟙 b))
    {N : f ≫ j ≅ i ≫ g} (hN : IsEqualityTransport N) : HEq f g := by
  cases ha
  cases hb
  have hi' : i = 𝟙 a := eq_of_heq hi
  have hj' : j = 𝟙 b := eq_of_heq hj
  rcases hN with ⟨p, _⟩
  exact heq_of_eq (by
    simpa only [hi', hj', Bicategory.Strict.comp_id, Bicategory.Strict.id_comp] using p)

private theorem map₂_HEq_of_equality_square {a a' b b' : B}
    (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {i : a ⟶ a'} {j : b ⟶ b'}
    (hi : HEq i (𝟙 a)) (hj : HEq j (𝟙 b))
    (hf : HEq f f') (hg : HEq g g')
    {gamma : f ⟶ g} {delta : f' ⟶ g'}
    {Nf : f ≫ j ≅ i ≫ f'} {Ng : g ≫ j ≅ i ≫ g'}
    (hNf : IsEqualityTransport Nf) (hNg : IsEqualityTransport Ng)
    (hSquare : gamma ▷ j ≫ Ng.hom = Nf.hom ≫ i ◁ delta) : HEq gamma delta := by
  cases ha
  cases hb
  have hi' : i = 𝟙 a := eq_of_heq hi
  have hj' : j = 𝟙 b := eq_of_heq hj
  subst i
  subst j
  cases hf
  cases hg
  rcases hNf with ⟨pf, rfl⟩
  rcases hNg with ⟨pg, rfl⟩
  have hLeft : HEq (gamma ▷ 𝟙 b ≫ eqToHom pg) gamma :=
    (comp_eqToHom_heq ..).trans (whiskerRight_id_HEq gamma)
  have hRight : HEq (eqToHom pf ≫ 𝟙 a ◁ delta) delta :=
    (eqToHom_comp_heq ..).trans (id_whiskerLeft_HEq delta)
  exact hLeft.symm.trans ((heq_of_eq hSquare).trans hRight)

/-- Equality components and actual equality naturality recover the entire weak PF records. -/
theorem eq_of_equality_strong_trans {F G : A ⥤ᵖ B} (eta : F ⟶ G)
    (hObj : F.obj = G.obj)
    (hApp : ∀ a, HEq (eta.app a) (𝟙 (F.obj a)))
    (hNat : ∀ {a b : A} (f : a ⟶ b), IsEqualityTransport (eta.naturality f)) : F = G := by
  have hMap : ∀ {a b : A} (f : a ⟶ b), HEq (F.map f) (G.map f) := by
    intro a b f
    exact map_HEq_of_equality_square (congrFun hObj a) (congrFun hObj b)
      (hApp a) (hApp b) (hNat f)
  have hMap₂ : ∀ {a b : A} {f g : a ⟶ b} (gamma : f ⟶ g),
      HEq (F.map₂ gamma) (G.map₂ gamma) := by
    intro a b f g gamma
    exact map₂_HEq_of_equality_square (congrFun hObj a) (congrFun hObj b)
      (hApp a) (hApp b) (hMap f) (hMap g) (hNat f) (hNat g)
      (eta.naturality_naturality gamma)
  have hPre : F.toPrelaxFunctor = G.toPrelaxFunctor :=
    PrelaxFunctor.ext' hObj hMap hMap₂
  obtain ⟨P, mapIdF, mapCompF, _, _, _, _, _⟩ := F
  obtain ⟨Q, mapIdG, mapCompG, _, _, _, _, _⟩ := G
  dsimp only at hPre
  cases hPre
  obtain ⟨app, nat, _, natId, natComp⟩ := eta
  have hAppFun : app = fun a => 𝟙 (P.obj a) := by
    funext a
    exact eq_of_heq (hApp a)
  cases hAppFun
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    have hId := natId a
    rcases hNat (𝟙 a) with ⟨p, hNatId⟩
    dsimp only at hNatId
    rw [hNatId] at hId
    let tail := (λ_ (𝟙 (P.obj a))) ≪≫ (ρ_ (𝟙 (P.obj a))).symm
    have hTail : IsEqualityTransport tail :=
      isEqualityTransport_trans (isEqualityTransport_leftUnitor _)
        (isEqualityTransport_symm (isEqualityTransport_rightUnitor _))
    rcases hTail with ⟨q, hTail⟩
    change eqToHom p ≫ 𝟙 (P.obj a) ◁ (mapIdG a).hom =
      (mapIdF a).hom ▷ 𝟙 (P.obj a) ≫ tail.hom at hId
    rw [hTail] at hId
    have hLeft : HEq (eqToHom p ≫ 𝟙 (P.obj a) ◁ (mapIdG a).hom) (mapIdG a).hom :=
      (eqToHom_comp_heq ..).trans (id_whiskerLeft_HEq _)
    have hRight : HEq ((mapIdF a).hom ▷ 𝟙 (P.obj a) ≫ eqToHom q) (mapIdF a).hom :=
      (comp_eqToHom_heq ..).trans (whiskerRight_id_HEq _)
    exact heq_of_eq (Iso.ext (eq_of_heq
      (hRight.symm.trans ((heq_of_eq hId.symm).trans hLeft))))
  · intro a b c f g
    have hComp := natComp f g
    rcases hNat (f ≫ g) with ⟨p, hNatComp⟩
    dsimp only at hNatComp
    rw [hNatComp] at hComp
    let tail :=
      (α_ (P.map f) (P.map g) (𝟙 (P.obj c))) ≪≫
        whiskerLeftIso (P.map f) (nat g) ≪≫
          (α_ (P.map f) (𝟙 (P.obj b)) (P.map g)).symm ≪≫
            whiskerRightIso (nat f) (P.map g) ≪≫
              (α_ (𝟙 (P.obj a)) (P.map f) (P.map g))
    have hTail : IsEqualityTransport tail := by
      dsimp only [tail]
      repeat first
        | apply isEqualityTransport_trans
        | apply isEqualityTransport_symm
        | apply isEqualityTransport_whiskerLeft
        | apply isEqualityTransport_whiskerRight
        | exact isEqualityTransport_associator _ _ _
        | exact hNat f
        | exact hNat g
    rcases hTail with ⟨q, hTail⟩
    change eqToHom p ≫ 𝟙 (P.obj a) ◁ (mapCompG f g).hom =
      (mapCompF f g).hom ▷ 𝟙 (P.obj c) ≫ tail.hom at hComp
    rw [hTail] at hComp
    have hLeft : HEq (eqToHom p ≫ 𝟙 (P.obj a) ◁ (mapCompG f g).hom)
        (mapCompG f g).hom :=
      (eqToHom_comp_heq ..).trans (id_whiskerLeft_HEq _)
    have hRight : HEq ((mapCompF f g).hom ▷ 𝟙 (P.obj c) ≫ eqToHom q)
        (mapCompF f g).hom :=
      (comp_eqToHom_heq ..).trans (whiskerRight_id_HEq _)
    exact heq_of_eq (Iso.ext (eq_of_heq
      (hRight.symm.trans ((heq_of_eq hComp.symm).trans hLeft))))

/-- The actual equality components and naturalities identify the entire identity transformation. -/
theorem StrongTrans.heq_id_of_equality_components {F G : A ⥤ᵖ B} (eta : F ⟶ G)
    (hFG : F = G)
    (hApp : ∀ a, HEq (eta.app a) (𝟙 (F.obj a)))
    (hNat : ∀ {a b : A} (f : a ⟶ b), IsEqualityTransport (eta.naturality f)) :
    HEq eta (StrongTrans.id F) := by
  cases hFG
  have hAppFun : eta.app = fun a => 𝟙 (F.obj a) := by
    funext a
    exact eq_of_heq (hApp a)
  obtain ⟨app, nat, _, _, _⟩ := eta
  dsimp only at hAppFun hNat ⊢
  cases hAppFun
  apply heq_of_eq
  apply StrongTrans.ext
  · intro a
    rfl
  · intro a b f
    rcases hNat f with ⟨p, hp⟩
    have hId : IsEqualityTransport ((StrongTrans.id F).naturality f) :=
      isEqualityTransport_trans (isEqualityTransport_rightUnitor (F.map f))
        (isEqualityTransport_symm (isEqualityTransport_leftUnitor (F.map f)))
    rcases hId with ⟨q, hq⟩
    exact heq_of_eq (hp.trans hq.symm)

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.eq_of_equality_strong_trans
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.heq_id_of_equality_components
