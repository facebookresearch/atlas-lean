/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularTimesSheaf

/-!
# Naturality of the components of a regular sheaf times a sheaf

For the trivial one-object group site, the identification of components of `regular × F`
with sections of `F` at the unique object is natural in the sheaf `F`. The product map
keeps the regular coordinate and applies the sheaf map to the section. Consequently it
carries each native colimit generator, including the anchored representative of an inverse
image, to the corresponding generator in the target.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf.RegularProduct

universe u

variable (G : Type u) [Group G]

local notation "J" => (⊥ : GrothendieckTopology (SingleObj G))
local notation "star" => op (SingleObj.star G)
local notation "R" => (RegularSquare.regular G)

variable {F F' : Sheaf (⊥ : GrothendieckTopology (SingleObj G)) (Type u)}

/-- The section pair of the native product map is obtained by applying the sheaf map to
its second coordinate and leaving the regular coordinate fixed. -/
theorem sectionPairIso_prod_map (f : F ⟶ F') (X : (SingleObj G)ᵒᵖ) (p : (R ⨯ F).obj.obj X) :
    (sectionPairIso G F' X).hom ((prod.map (𝟙 R) f).hom.app X p) =
      (((sectionPairIso G F X).hom p).1, f.hom.app X ((sectionPairIso G F X).hom p).2) := by
  apply Prod.ext
  · simp only [sectionPairIso_fst]
    have h : prod.map (𝟙 R) f ≫ (prod.fst : R ⨯ F' ⟶ R) = (prod.fst : R ⨯ F ⟶ R) := by simp
    exact congrArg (fun k : R ⨯ F ⟶ R ↦ k.hom.app X p) h
  · simp only [sectionPairIso_snd]
    exact congrArg (fun k : R ⨯ F ⟶ F' ↦ k.hom.app X p) (prod.map_snd (𝟙 R) f)

/-- On the native colimit generator with coordinates `(g,x)`, the map on components
is the generator with coordinates `(g,f.app x)`. -/
theorem map_regularProduct_generator (f : F ⟶ F') (g : G) (x : F.obj.obj star) :
    (colimUnderlyingPresheaf.{0, u, u} J).map (prod.map (𝟙 R) f)
        (colimit.ι (R ⨯ F).obj star ((sectionPairIso G F star).inv (g, x))) =
      colimit.ι (R ⨯ F').obj star ((sectionPairIso G F' star).inv (g, f.hom.app star x)) := by
  let p := (sectionPairIso G F star).inv (g, x)
  have hp : (prod.map (𝟙 R) f).hom.app star p =
      (sectionPairIso G F' star).inv (g, f.hom.app star x) := by
    apply (sectionPairIso G F' star).toEquiv.injective
    change (sectionPairIso G F' star).hom ((prod.map (𝟙 R) f).hom.app star p) =
      (sectionPairIso G F' star).hom ((sectionPairIso G F' star).inv (g, f.hom.app star x))
    rw [sectionPairIso_prod_map]
    dsimp only [p]
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  have h := ConcreteCategory.congr_hom (ι_colimMap (prod.map (𝟙 R) f).hom star) p
  exact h.trans (congrArg (fun q ↦ colimit.ι (R ⨯ F').obj star q) hp)

/-- The native component map carries the inverse image of a section under the equivalence
to the inverse image of its image under the given sheaf morphism. -/
theorem componentsEquiv_symm_naturality (f : F ⟶ F') (x : F.obj.obj star) :
    (colimUnderlyingPresheaf.{0, u, u} J).map (prod.map (𝟙 R) f) ((componentsEquiv G F).symm x) =
      (componentsEquiv G F').symm (f.hom.app star x) :=
  map_regularProduct_generator G f 1 x

/-- The actual components equivalences give a natural isomorphism from components of the
native regular product functor to evaluation at the unique stage. -/
def componentsNatIso :
    prod.functor.obj R ⋙ colimUnderlyingPresheaf.{0, u, u} J ≅
      sheafToPresheaf J (Type u) ⋙ (evaluation (SingleObj G)ᵒᵖ (Type u)).obj star :=
  (NatIso.ofComponents (fun F ↦ (componentsEquiv G F).symm.toIso) (by
    intro F F' f
    apply ConcreteCategory.hom_ext
    intro x
    exact (componentsEquiv_symm_naturality G f x).symm)).symm

end CategoryTheory.Sheaf.RegularProduct
