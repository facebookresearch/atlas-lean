/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author : @toskua, Avocado
-/

module

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Data
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Coherence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor

namespace Tricategory

open TricategoryStruct TricategoryData

/-!
# Trihomomorphism composition — data

Gurski *An algebraic theory of tricategories*, Section 4.1 Proposition 4.1.1.

Composite `TrihomData` for trihomomorphisms, following Gurski Proposition 4.1.1.

-/

namespace TrihomData

open Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

section Comp

variable {S : Type u₁} [TricategoryStruct.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryStruct.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryStruct.{x₃, w₃, v₃, u₃} U]

/-- Underlying graph composite, first `F` then `G`. -/
abbrev compGraphHom (F : TrihomData S T) (G : TrihomData T U) : GraphHom S U :=
  F.toGraphHom.comp G.toGraphHom

/-- Composite object map. -/
abbrev compObj (F : TrihomData S T) (G : TrihomData T U) (a : S) : U :=
  G.obj (F.obj a)

/-- Composite hom pseudofunctor. -/
abbrev compHomPf (F : TrihomData S T) (G : TrihomData T U) (a b : S) :
    (a ⟶ b) ⥤ᵖ (compObj F G a ⟶ compObj F G b) :=
  (F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))

/-- Action on 1-cells for the composite. -/
private abbrev compMap₁ (F : TrihomData S T) (G : TrihomData T U) {a b : S} (f : a ⟶ b) :
    compObj F G a ⟶ compObj F G b :=
  G.map₁ (F.map₁ f)

/-- Action on 2-cells for the composite. -/
private abbrev compMap₂ (F : TrihomData S T) (G : TrihomData T U) {a b : S} {f g : a ⟶ b}
    (η : f ⟶ g) : compMap₁ F G f ⟶ compMap₁ F G g :=
  G.map₂ (F.map₂ η)

/-- Action on 3-cells for the composite. -/
private abbrev compMap₃ (F : TrihomData S T) (G : TrihomData T U) {a b : S} {f g : a ⟶ b}
    {η θ : f ⟶ g} (Γ : η ⟶ θ) : compMap₂ F G η ⟶ compMap₂ F G θ :=
  G.map₃ (F.map₃ Γ)

/-- Component of composite `χ`: `G.chiApp (F f) (F g) ≫ G.map₂ (F.chiApp f g)`.
First `F` then `G`, matching `GraphHom.comp`. -/
private abbrev compChiApp (F : TrihomData S T) (G : TrihomData T U) {a b c : S}
    (f : a ⟶ b) (g : b ⟶ c) :
    compMap₁ F G f ≫ compMap₁ F G g ⟶ compMap₁ F G (f ≫ g) :=
  G.chiApp (F.map₁ f) (F.map₁ g) ≫ G.map₂ (F.chiApp f g)

private lemma compChiApp_eq (F : TrihomData S T) (G : TrihomData T U) {a b c : S}
    (f : a ⟶ b) (g : b ⟶ c) :
    compChiApp F G f g =
      G.chiApp (F.map₁ f) (F.map₁ g) ≫ G.map₂ (F.chiApp f g) := rfl

/-- Inverse component of composite `χ`. -/
private abbrev compChiInv (F : TrihomData S T) (G : TrihomData T U) {a b c : S}
    (f : a ⟶ b) (g : b ⟶ c) :
    compMap₁ F G (f ≫ g) ⟶ compMap₁ F G f ≫ compMap₁ F G g :=
  G.map₂ ((F.chi a b c).inv.app (f, g)) ≫
    (G.chi (F.obj a) (F.obj b) (F.obj c)).inv.app (F.map₁ f, F.map₁ g)

private lemma compChiInv_eq (F : TrihomData S T) (G : TrihomData T U) {a b c : S}
    (f : a ⟶ b) (g : b ⟶ c) :
    compChiInv F G f g =
      G.map₂ ((F.chi a b c).inv.app (f, g)) ≫
        (G.chi (F.obj a) (F.obj b) (F.obj c)).inv.app (F.map₁ f, F.map₁ g) := rfl

/-- Component of composite `ι`: `G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a)`. -/
private abbrev compIotaApp (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    𝟙 (compObj F G a) ⟶ compMap₁ F G (𝟙 a) :=
  G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a)

private lemma compIotaApp_eq (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    compIotaApp F G a = G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a) := rfl

/-- Inverse component of composite `ι`. -/
private abbrev compIotaInv (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    compMap₁ F G (𝟙 a) ⟶ 𝟙 (compObj F G a) :=
  G.map₂ ((F.iota a).inv) ≫ (G.iota (F.obj a)).inv

private lemma compIotaInv_eq (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    compIotaInv F G a = G.map₂ ((F.iota a).inv) ≫ (G.iota (F.obj a)).inv := rfl

/-- Auxiliary: source of `χ` for the composite as explicit pseudofunctor. -/
abbrev compChiSrc (F : TrihomData S T) (G : TrihomData T U) (a b c : S) :
    ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (compObj F G a ⟶ compObj F G c) :=
  chiSrc (compObj F G) (compHomPf F G) a b c

/-- Auxiliary: target of `χ` for the composite. -/
abbrev compChiTgt (F : TrihomData S T) (G : TrihomData T U) (a b c : S) :
    ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (compObj F G a ⟶ compObj F G c) :=
  chiTgt (compObj F G) (compHomPf F G) a b c

/-- Auxiliary equality rewriting `chiSrc` of composite to whiskered form
using `prodMap_comp`. -/
lemma compChiSrc_eq (F : TrihomData S T) (G : TrihomData T U) (a b c : S) :
    compChiSrc F G a b c =
      (Pseudofunctor.prodMap (F.homPf a b) (F.homPf b c)).comp
        ((Pseudofunctor.prodMap (G.homPf (F.obj a) (F.obj b))
            (G.homPf (F.obj b) (F.obj c))).comp
          (TricategoryStruct.comp' (a := G.obj (F.obj a))
            (b := G.obj (F.obj b)) (c := G.obj (F.obj c)))) := by
  dsimp [compChiSrc, chiSrc, compHomPf, compObj]
  exact Eq.trans
    (congrArg
        (fun X =>
          X.comp
            (TricategoryStruct.comp' (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
              (c := G.obj (F.obj c))))
      (Pseudofunctor.prodMap_comp (F.homPf a b) (G.homPf (F.obj a) (F.obj b))
        (F.homPf b c) (G.homPf (F.obj b) (F.obj c))).symm)
    (Pseudofunctor.comp_assoc (Pseudofunctor.prodMap (F.homPf a b) (F.homPf b c))
      (Pseudofunctor.prodMap (G.homPf (F.obj a) (F.obj b)) (G.homPf (F.obj b) (F.obj c)))
      (TricategoryStruct.comp' (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
        (c := G.obj (F.obj c))))

/-- Auxiliary equality rewriting `chiTgt` of composite. -/
lemma compChiTgt_eq (F : TrihomData S T) (G : TrihomData T U) (a b c : S) :
    compChiTgt F G a b c =
      (TricategoryStruct.comp' (a := a) (b := b) (c := c)).comp
        ((F.homPf a c).comp (G.homPf (F.obj a) (F.obj c))) := by
  dsimp [compChiTgt, chiTgt, compHomPf, compObj, Pseudofunctor.comp_assoc]

/-- Composite `χ` as adjoint equivalence, using prodMap coherence,
`equivPfWhiskerLeft`, `equivPfWhiskerRight`, and two-endpoint rebase. -/
def compChi (F : TrihomData S T) (G : TrihomData T U) (a b c : S) :
    Bicategory.Equivalence
      (chiSrc (fun a => G.obj (F.obj a))
        (fun a b => (F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))) a b c)
      (chiTgt (fun a => G.obj (F.obj a))
        (fun a b => (F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))) a b c) := by
  change Bicategory.Equivalence (compChiSrc F G a b c) (compChiTgt F G a b c)
  let P := Pseudofunctor.prodMap (F.homPf a b) (F.homPf b c)
  let Q := Pseudofunctor.prodMap (G.homPf (F.obj a) (F.obj b))
    (G.homPf (F.obj b) (F.obj c))
  let mU := TricategoryStruct.comp' (a := G.obj (F.obj a))
    (b := G.obj (F.obj b)) (c := G.obj (F.obj c))
  let mT := TricategoryStruct.comp' (a := F.obj a) (b := F.obj b) (c := F.obj c)
  let mS := TricategoryStruct.comp' (a := a) (b := b) (c := c)
  let Fac := F.homPf a c
  let Gac := G.homPf (F.obj a) (F.obj c)
  let eLeft : Bicategory.Equivalence (P.comp (Q.comp mU)) (P.comp (mT.comp Gac)) :=
    Pseudofunctor.equivPfWhiskerLeft P (G.chi (F.obj a) (F.obj b) (F.obj c))
  let eRight0 : Bicategory.Equivalence ((P.comp mT).comp Gac) ((mS.comp Fac).comp Gac) :=
    Pseudofunctor.equivPfWhiskerRight Gac (F.chi a b c)
  let eRight : Bicategory.Equivalence (P.comp (mT.comp Gac)) (mS.comp (Fac.comp Gac)) :=
    Bicategory.Equivalence.rebase (Pseudofunctor.comp_assoc P mT Gac).symm
      (Pseudofunctor.comp_assoc mS Fac Gac).symm eRight0
  exact Bicategory.Equivalence.rebase (compChiSrc_eq F G a b c) (compChiTgt_eq F G a b c)
    (eLeft.trans eRight)

private lemma compChi_hom_app (F : TrihomData S T) (G : TrihomData T U) {a b c : S}
    (f : a ⟶ b) (g : b ⟶ c) :
    (compChi F G a b c).hom.app (f, g) = compChiApp F G f g := by
  unfold compChi compChiApp
  let P := Pseudofunctor.prodMap (F.homPf a b) (F.homPf b c)
  let Q := Pseudofunctor.prodMap (G.homPf (F.obj a) (F.obj b))
    (G.homPf (F.obj b) (F.obj c))
  let mU := TricategoryStruct.comp' (a := G.obj (F.obj a))
    (b := G.obj (F.obj b)) (c := G.obj (F.obj c))
  let mT := TricategoryStruct.comp' (a := F.obj a) (b := F.obj b) (c := F.obj c)
  let mS := TricategoryStruct.comp' (a := a) (b := b) (c := c)
  let Fac := F.homPf a c
  let Gac := G.homPf (F.obj a) (F.obj c)
  let eLeft : Bicategory.Equivalence (P.comp (Q.comp mU)) (P.comp (mT.comp Gac)) :=
    Pseudofunctor.equivPfWhiskerLeft P (G.chi (F.obj a) (F.obj b) (F.obj c))
  let eRight0 : Bicategory.Equivalence ((P.comp mT).comp Gac) ((mS.comp Fac).comp Gac) :=
    Pseudofunctor.equivPfWhiskerRight Gac (F.chi a b c)
  let eRight : Bicategory.Equivalence (P.comp (mT.comp Gac)) (mS.comp (Fac.comp Gac)) :=
    Bicategory.Equivalence.rebase (Pseudofunctor.comp_assoc P mT Gac).symm
      (Pseudofunctor.comp_assoc mS Fac Gac).symm eRight0
  let inner := eLeft.trans eRight
  change (Bicategory.Equivalence.rebase (compChiSrc_eq F G a b c)
    (compChiTgt_eq F G a b c) inner).hom.app (f, g) = _
  have hLeft : eLeft.hom.app (f, g) =
      G.chiApp (F.map₁ f) (F.map₁ g) := rfl
  have hRight : eRight.hom.app (f, g) = G.map₂ (F.chiApp f g) := by
    apply Pseudofunctor.rebase_hom_app
    exact HEq.rfl
  apply Pseudofunctor.rebase_hom_app
  dsimp only [inner]
  rw [Bicategory.Equivalence.trans_hom, StrongTrans.comp_app, hLeft, hRight]
  exact HEq.rfl

private lemma compChi_inv_app (F : TrihomData S T) (G : TrihomData T U) {a b c : S}
    (f : a ⟶ b) (g : b ⟶ c) :
    (compChi F G a b c).inv.app (f, g) = compChiInv F G f g := by
  unfold compChi compChiInv
  let P := Pseudofunctor.prodMap (F.homPf a b) (F.homPf b c)
  let Q := Pseudofunctor.prodMap (G.homPf (F.obj a) (F.obj b))
    (G.homPf (F.obj b) (F.obj c))
  let mU := TricategoryStruct.comp' (a := G.obj (F.obj a))
    (b := G.obj (F.obj b)) (c := G.obj (F.obj c))
  let mT := TricategoryStruct.comp' (a := F.obj a) (b := F.obj b) (c := F.obj c)
  let mS := TricategoryStruct.comp' (a := a) (b := b) (c := c)
  let Fac := F.homPf a c
  let Gac := G.homPf (F.obj a) (F.obj c)
  let eLeft : Bicategory.Equivalence (P.comp (Q.comp mU)) (P.comp (mT.comp Gac)) :=
    Pseudofunctor.equivPfWhiskerLeft P (G.chi (F.obj a) (F.obj b) (F.obj c))
  let eRight0 : Bicategory.Equivalence ((P.comp mT).comp Gac) ((mS.comp Fac).comp Gac) :=
    Pseudofunctor.equivPfWhiskerRight Gac (F.chi a b c)
  let eRight : Bicategory.Equivalence (P.comp (mT.comp Gac)) (mS.comp (Fac.comp Gac)) :=
    Bicategory.Equivalence.rebase (Pseudofunctor.comp_assoc P mT Gac).symm
      (Pseudofunctor.comp_assoc mS Fac Gac).symm eRight0
  let inner := eLeft.trans eRight
  change (Bicategory.Equivalence.rebase (compChiSrc_eq F G a b c)
    (compChiTgt_eq F G a b c) inner).inv.app (f, g) = _
  have hLeft : eLeft.inv.app (f, g) =
      (G.chi (F.obj a) (F.obj b) (F.obj c)).inv.app (F.map₁ f, F.map₁ g) := rfl
  have hRight : eRight.inv.app (f, g) = G.map₂ ((F.chi a b c).inv.app (f, g)) := by
    apply Pseudofunctor.rebase_inv_app
    exact HEq.rfl
  apply Pseudofunctor.rebase_inv_app
  dsimp only [inner]
  rw [Bicategory.Equivalence.trans_inv, StrongTrans.comp_app, hRight, hLeft]
  exact HEq.rfl

/-- Composite `ι` as adjoint equivalence. -/
def compIota (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    Bicategory.Equivalence (𝟙 (G.obj (F.obj a)))
      (((F.homPf a a).comp (G.homPf (F.obj a) (F.obj a))).obj (𝟙 a)) :=
  (G.iota (F.obj a)).trans
    (Pseudofunctor.mapEquivalence (G.homPf (F.obj a) (F.obj a)) (F.iota a))

private lemma compIota_hom (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    (compIota F G a).hom = compIotaApp F G a := by
  simp [compIota, compIotaApp]

private lemma compIota_inv (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    (compIota F G a).inv = compIotaInv F G a := by
  simp [compIota, compIotaInv]

/-- Composite trihomomorphism data, first `F` then `G`. -/
def comp (F : TrihomData S T) (G : TrihomData T U) : TrihomData S U where
  toGraphHom := compGraphHom F G
  chi := compChi F G
  iota := compIota F G

@[simp] lemma comp_toGraphHom (F : TrihomData S T) (G : TrihomData T U) :
    (comp F G).toGraphHom = F.toGraphHom.comp G.toGraphHom := rfl

@[simp] lemma comp_obj (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    (comp F G).obj a = G.obj (F.obj a) := rfl

@[simp] lemma comp_homPf (F : TrihomData S T) (G : TrihomData T U) (a b : S) :
    (comp F G).homPf a b =
      (F.homPf a b).comp (G.homPf (F.obj a) (F.obj b)) := rfl

@[simp] lemma comp_map₁ (F : TrihomData S T) (G : TrihomData T U) {a b : S} (f : a ⟶ b) :
    (comp F G).map₁ f = G.map₁ (F.map₁ f) := rfl

@[simp] lemma comp_map₂ (F : TrihomData S T) (G : TrihomData T U) {a b : S} {f g : a ⟶ b}
    (η : f ⟶ g) : (comp F G).map₂ η = G.map₂ (F.map₂ η) := rfl

@[simp] lemma comp_map₃ (F : TrihomData S T) (G : TrihomData T U) {a b : S} {f g : a ⟶ b}
    {η θ : f ⟶ g} (Γ : η ⟶ θ) : (comp F G).map₃ Γ = G.map₃ (F.map₃ Γ) := rfl

lemma comp_chi (F : TrihomData S T) (G : TrihomData T U) (a b c : S) :
    (comp F G).chi a b c = compChi F G a b c := rfl

lemma comp_iota (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    (comp F G).iota a = compIota F G a := rfl

@[simp] lemma comp_chiApp (F : TrihomData S T) (G : TrihomData T U) {a b c : S}
    (f : a ⟶ b) (g : b ⟶ c) :
    (comp F G).chiApp f g = G.chiApp (F.map₁ f) (F.map₁ g) ≫ G.map₂ (F.chiApp f g) := by
  change (compChi F G a b c).hom.app (f, g) = _
  simp [compChi_hom_app, compChiApp_eq]

@[simp] lemma comp_iotaApp (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    (comp F G).iotaApp a = G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a) := by
  change (compIota F G a).hom = _
  simp [compIota_hom, compIotaApp_eq]

lemma comp_chiInv (F : TrihomData S T) (G : TrihomData T U) {a b c : S}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((comp F G).chi a b c).inv.app (f, g) =
      G.map₂ ((F.chi a b c).inv.app (f, g)) ≫
        (G.chi (F.obj a) (F.obj b) (F.obj c)).inv.app (F.map₁ f, F.map₁ g) := by
  change (compChi F G a b c).inv.app (f, g) = _
  simp [compChi_inv_app, compChiInv_eq]

lemma comp_iotaInv (F : TrihomData S T) (G : TrihomData T U) (a : S) :
    ((comp F G).iota a).inv = G.map₂ ((F.iota a).inv) ≫ (G.iota (F.obj a)).inv := by
  change (compIota F G a).inv = _
  simp [compIota_inv, compIotaInv_eq]

end Comp

end TrihomData

end Tricategory

end CategoryTheory
