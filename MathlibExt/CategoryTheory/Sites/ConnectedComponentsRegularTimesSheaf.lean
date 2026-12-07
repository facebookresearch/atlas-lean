/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularProduct

/-!
# Components of a regular group sheaf times any sheaf

On the trivial one-object group site, every section of the product of the regular
representable and a sheaf can be translated to one whose regular coordinate is the identity.
The second coordinate of this translated section determines the component.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf.RegularProduct

universe u

variable (G : Type u) [Group G]

local notation "J" => (⊥ : GrothendieckTopology (SingleObj G))
local notation "star" => op (SingleObj.star G)
local notation "R" => (RegularSquare.regular G)

local instance : (J).IsLocallyConnectedSite where
  isConnected_of_mem {X} S hS := by
    obtain rfl := GrothendieckTopology.bot_covering.mp hS
    change IsConnected (⊤ : ObjectProperty (Over X)).FullSubcategory
    let : IsConnected (Over X) := isConnected_of_isTerminal _ Over.mkIdTerminal
    exact isConnected_of_equivalent (ObjectProperty.topEquivalence (Over X)).symm

variable (F : Sheaf (⊥ : GrothendieckTopology (SingleObj G)) (Type u))

private abbrev evaluate (X : (SingleObj G)ᵒᵖ) : Sheaf J (Type u) ⥤ Type u :=
  sheafToPresheaf J (Type u) ⋙ (evaluation (SingleObj G)ᵒᵖ (Type u)).obj X

/-- Evaluating the native sheaf product at a stage gives the regular coordinate and the
second sheaf's section at that stage, via the product projections. -/
def sectionPairIso (X : (SingleObj G)ᵒᵖ) : (R ⨯ F).obj.obj X ≅ G × F.obj.obj X :=
  PreservesLimitPair.iso
    (sheafToPresheaf J (Type u) ⋙ (evaluation (SingleObj G)ᵒᵖ (Type u)).obj X) R F ≪≫
      Types.binaryProductIso _ _

/-- The first coordinate of the section comparison is the evaluated native first projection. -/
theorem sectionPairIso_fst (X : (SingleObj G)ᵒᵖ) (p : (R ⨯ F).obj.obj X) :
    ((sectionPairIso G F X).hom p).1 = (prod.fst : R ⨯ F ⟶ R).hom.app X p := by
  change ((Types.binaryProductIso _ _).hom
    ((PreservesLimitPair.iso (evaluate G X) R F).hom p)).1 = _
  rw [PreservesLimitPair.iso_hom, Types.binaryProductIso_hom_comp_fst_apply]
  exact ConcreteCategory.congr_hom
    (prodComparison_fst (evaluate G X) R F) p

/-- The second coordinate of the section comparison is the evaluated native second projection. -/
theorem sectionPairIso_snd (X : (SingleObj G)ᵒᵖ) (p : (R ⨯ F).obj.obj X) :
    ((sectionPairIso G F X).hom p).2 = (prod.snd : R ⨯ F ⟶ F).hom.app X p := by
  change ((Types.binaryProductIso _ _).hom
    ((PreservesLimitPair.iso (evaluate G X) R F).hom p)).2 = _
  rw [PreservesLimitPair.iso_hom, Types.binaryProductIso_hom_comp_snd_apply]
  exact ConcreteCategory.congr_hom
    (prodComparison_snd (evaluate G X) R F) p

private theorem sectionPairIso_map {X Y : (SingleObj G)ᵒᵖ} (f : X ⟶ Y) (p : (R ⨯ F).obj.obj X) :
    (sectionPairIso G F Y).hom ((R ⨯ F).obj.map f p) =
      (((sectionPairIso G F X).hom p).1 * f.unop,
        F.obj.map f ((sectionPairIso G F X).hom p).2) := by
  apply Prod.ext
  · simp only [sectionPairIso_fst]
    exact ConcreteCategory.congr_hom ((prod.fst : R ⨯ F ⟶ R).hom.naturality f) p
  · simp only [sectionPairIso_snd]
    exact ConcreteCategory.congr_hom ((prod.snd : R ⨯ F ⟶ F).hom.naturality f) p

/-- On a section of the product, the cocone restricts the second coordinate by the inverse
of the regular coordinate, producing a section at the unique site object. -/
def anchoredCocone : Cocone (R ⨯ F).obj where
  pt := F.obj.obj star
  ι :=
    { app := fun X ↦ ↾fun p ↦
        let pair := (sectionPairIso G F X).hom p
        F.obj.map (show SingleObj.star G ⟶ X.unop from pair.1⁻¹).op pair.2
      naturality := by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro p
        let pair := (sectionPairIso G F X).hom p
        change F.obj.map (show SingleObj.star G ⟶ Y.unop from
          ((sectionPairIso G F Y).hom ((R ⨯ F).obj.map f p)).1⁻¹).op
            ((sectionPairIso G F Y).hom ((R ⨯ F).obj.map f p)).2 =
          F.obj.map (show SingleObj.star G ⟶ X.unop from pair.1⁻¹).op pair.2
        rw [sectionPairIso_map]
        let k : Y ⟶ star := (show SingleObj.star G ⟶ Y.unop from (pair.1 * f.unop)⁻¹).op
        have comp : f ≫ k = (show SingleObj.star G ⟶ X.unop from pair.1⁻¹).op := by
          apply Quiver.Hom.unop_inj
          change f.unop * (pair.1 * f.unop)⁻¹ = pair.1⁻¹
          simp [mul_inv_rev, ← mul_assoc]
        exact (ConcreteCategory.congr_hom (F.obj.map_comp f k) pair.2).symm.trans
          (congrArg (fun h ↦ F.obj.map h pair.2) comp) }

private theorem desc_at (p : (R ⨯ F).obj.obj star) :
    colimit.desc (R ⨯ F).obj (anchoredCocone G F) (colimit.ι (R ⨯ F).obj star p) =
      F.obj.map (show SingleObj.star G ⟶ SingleObj.star G from
        ((sectionPairIso G F star).hom p).1⁻¹).op ((sectionPairIso G F star).hom p).2 :=
  ConcreteCategory.congr_hom (colimit.ι_desc (anchoredCocone G F) star) p

/-- The native components of the product of the regular representable and `F` are the
sections of `F` at the unique site object. The inverse takes the class of `(1,x)`. -/
def componentsEquiv : (π₀.{0, u, u} J).obj (R ⨯ F) ≃ F.obj.obj star where
  toFun := colimit.desc (R ⨯ F).obj (anchoredCocone G F)
  invFun x := colimit.ι (R ⨯ F).obj star ((sectionPairIso G F star).inv (1, x))
  right_inv x := by
    refine (desc_at G F ((sectionPairIso G F star).inv (1, x))).trans ?_
    rw [Iso.inv_hom_id_apply]
    simp only [inv_one]
    change F.obj.map (𝟙 (op (SingleObj.star G))) x = x
    rw [Functor.map_id]
    rfl
  left_inv c := by
    obtain ⟨X, p, rfl⟩ := Types.jointly_surjective' (F := (R ⨯ F).obj) c
    obtain rfl : X = star := Subsingleton.elim _ _
    let pair := (sectionPairIso G F star).hom p
    let k : star ⟶ star := (show SingleObj.star G ⟶ SingleObj.star G from pair.1⁻¹).op
    have hpair : (sectionPairIso G F star).inv (1, F.obj.map k pair.2) = (R ⨯ F).obj.map k p := by
      apply (sectionPairIso G F star).toEquiv.injective
      change (sectionPairIso G F star).hom
        ((sectionPairIso G F star).inv (1, F.obj.map k pair.2)) =
          (sectionPairIso G F star).hom ((R ⨯ F).obj.map k p)
      rw [Iso.inv_hom_id_apply, sectionPairIso_map]
      change (1, F.obj.map k pair.2) = (pair.1 * pair.1⁻¹, F.obj.map k pair.2)
      rw [mul_inv_cancel]
    let classAt (x : F.obj.obj star) :=
      colimit.ι (R ⨯ F).obj star ((sectionPairIso G F star).inv (1, x))
    exact (congrArg classAt (desc_at G F p)).trans
      ((congrArg (colimit.ι (R ⨯ F).obj star) hpair).trans
        (ConcreteCategory.congr_hom (colimit.w (R ⨯ F).obj k) p))

/-- On a generator represented by `(g,x)`, the components equivalence reads the
restriction of `x` along the opposite of the group arrow `g⁻¹`. -/
theorem componentsEquiv_ι (g : G) (x : F.obj.obj star) :
    componentsEquiv G F (colimit.ι (R ⨯ F).obj star ((sectionPairIso G F star).inv (g, x))) =
      F.obj.map (show SingleObj.star G ⟶ SingleObj.star G from g⁻¹).op x := by
  refine (desc_at G F ((sectionPairIso G F star).inv (g, x))).trans ?_
  rw [Iso.inv_hom_id_apply]

/-- The inverse sends `x` to the class of the product section with coordinates `(1,x)`. -/
theorem componentsEquiv_symm_apply (x : F.obj.obj star) :
    (componentsEquiv G F).symm x =
      colimit.ι (R ⨯ F).obj star ((sectionPairIso G F star).inv (1, x)) :=
  rfl

end CategoryTheory.Sheaf.RegularProduct
