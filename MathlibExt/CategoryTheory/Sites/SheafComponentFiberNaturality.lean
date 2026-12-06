/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.SheafComponentFibers

/-!
# Naturality of the sheaf component fibers

A sheaf morphism sends the fiber at a component to the fiber at its image under `π₀`.
The morphism is the map of the actual pullbacks and commutes with both projections.
The corresponding maps of coproducts make the comparison with the input sheaf natural.
-/

@[expose] public section

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

open Limits

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.IsLocallyConnectedSite] [HasColimitsOfShape Cᵒᵖ (Type w)]

/-- The second projection from the component fiber to the constant singleton sheaf. -/
def componentFiberToPoint (X : Sheaf J (Type w)) (a : (π₀ J).obj X) :
    componentFiber J X a ⟶ (constantOfConnectedCovers J).obj (PUnit : Type w) :=
  pullback.snd ((π₀Adj J).unit.app X) (componentPoint J X a)

/-- The map of the chosen component pullbacks induced by a morphism of sheaves.
The target index is the image of the source index under the actual components map. -/
def componentFiberMap {X Y : Sheaf J (Type w)} (f : X ⟶ Y) (a : (π₀ J).obj X) :
    componentFiber J X a ⟶ componentFiber J Y ((π₀ J).map f a) := by
  refine pullback.map ((π₀Adj J).unit.app X) (componentPoint J X a)
    ((π₀Adj J).unit.app Y) (componentPoint J Y ((π₀ J).map f a)) f (𝟙 _)
    ((constantOfConnectedCovers J).map ((π₀ J).map f)) ((π₀Adj J).unit.naturality f).symm ?_
  rw [Category.id_comp]
  apply Sheaf.hom_ext
  ext U s
  rfl

/-- The induced map commutes with the first pullback projection. -/
@[reassoc (attr := simp)]
theorem componentFiberMap_ι {X Y : Sheaf J (Type w)} (f : X ⟶ Y) (a : (π₀ J).obj X) :
    componentFiberMap J f a ≫ componentFiberι J Y ((π₀ J).map f a) =
      componentFiberι J X a ≫ f :=
  pullback.lift_fst _ _ _

/-- The induced map commutes with the second projection, over the identity on the singleton. -/
@[reassoc (attr := simp)]
theorem componentFiberMap_toPoint {X Y : Sheaf J (Type w)} (f : X ⟶ Y) (a : (π₀ J).obj X) :
    componentFiberMap J f a ≫ componentFiberToPoint J Y ((π₀ J).map f a) =
      componentFiberToPoint J X a := by
  unfold componentFiberMap componentFiberToPoint
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

private theorem componentFiber_hom_ext {X T : Sheaf J (Type w)} {a : (π₀ J).obj X}
    {f g : T ⟶ componentFiber J X a} (h₁ : f ≫ componentFiberι J X a = g ≫ componentFiberι J X a)
    (h₂ : f ≫ componentFiberToPoint J X a = g ≫ componentFiberToPoint J X a) : f = g :=
  pullback.hom_ext h₁ h₂

private theorem componentFiber_ι_transport (X : Sheaf J (Type w)) {a b : (π₀ J).obj X}
    (h : a = b) : eqToHom (congrArg (componentFiber J X) h) ≫ componentFiberι J X b =
      componentFiberι J X a := by
  subst b
  exact Category.id_comp _

private theorem componentFiber_toPoint_transport (X : Sheaf J (Type w)) {a b : (π₀ J).obj X}
    (h : a = b) : eqToHom (congrArg (componentFiber J X) h) ≫ componentFiberToPoint J X b =
      componentFiberToPoint J X a := by
  subst b
  exact Category.id_comp _

/-- The fiber map of an identity is the identity after transport along the identity law of `π₀`. -/
theorem componentFiberMap_id (X : Sheaf J (Type w)) (a : (π₀ J).obj X) :
    componentFiberMap J (𝟙 X) a ≫ eqToHom (congrArg (componentFiber J X)
      (ConcreteCategory.congr_hom ((π₀ J).map_id X) a)) = 𝟙 (componentFiber J X a) := by
  let h : (π₀ J).map (𝟙 X) a = a := ConcreteCategory.congr_hom ((π₀ J).map_id X) a
  change componentFiberMap J (𝟙 X) a ≫ eqToHom (congrArg (componentFiber J X) h) = _
  apply componentFiber_hom_ext J (X := X) (a := a)
  · rw [Category.assoc, componentFiber_ι_transport J X h, componentFiberMap_ι,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, componentFiber_toPoint_transport J X h, componentFiberMap_toPoint,
      Category.id_comp]

/-- The fiber map of a composite is the composite of fiber maps, transported along the
composition law of `π₀`. -/
theorem componentFiberMap_comp {X Y Z : Sheaf J (Type w)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : (π₀ J).obj X) :
    componentFiberMap J (f ≫ g) a ≫ eqToHom (congrArg (componentFiber J Z)
      (ConcreteCategory.congr_hom ((π₀ J).map_comp f g) a)) =
    componentFiberMap J f a ≫ componentFiberMap J g ((π₀ J).map f a) := by
  let h : (π₀ J).map (f ≫ g) a = (π₀ J).map g ((π₀ J).map f a) :=
    ConcreteCategory.congr_hom ((π₀ J).map_comp f g) a
  change componentFiberMap J (f ≫ g) a ≫ eqToHom (congrArg (componentFiber J Z) h) = _
  apply componentFiber_hom_ext J (X := Z) (a := (π₀ J).map g ((π₀ J).map f a))
  · rw [Category.assoc, componentFiber_ι_transport J Z h, componentFiberMap_ι,
      Category.assoc, componentFiberMap_ι, componentFiberMap_ι_assoc]
  · rw [Category.assoc, componentFiber_toPoint_transport J Z h, componentFiberMap_toPoint,
      Category.assoc, componentFiberMap_toPoint, componentFiberMap_toPoint]

/-- The fiber family has a coproduct, without assuming general coproducts of sheaves. -/
theorem hasCoproductComponentFibers (X : Sheaf J (Type w)) : HasCoproduct (componentFiber J X) :=
  HasColimit.mk ⟨componentFiberCofan J X, componentFiberCofanIsColimit J X⟩

attribute [local instance] hasCoproductComponentFibers

/-- The chosen coproduct of the component fibers compares to the original sheaf by the actual
fiber inclusions. -/
def componentFiberCoproductIso (X : Sheaf J (Type w)) :
    (∐ componentFiber J X) ≅ X :=
  colimit.isoColimitCocone ⟨componentFiberCofan J X, componentFiberCofanIsColimit J X⟩

/-- The comparison at a summand is the original pullback inclusion. -/
@[reassoc (attr := simp)]
theorem ι_componentFiberCoproductIso_hom (X : Sheaf J (Type w)) (a : (π₀ J).obj X) :
    Sigma.ι (componentFiber J X) a ≫ (componentFiberCoproductIso J X).hom = componentFiberι J X a :=
  colimit.isoColimitCocone_ι_hom
    ⟨componentFiberCofan J X, componentFiberCofanIsColimit J X⟩ (Discrete.mk a)

/-- The coproduct map induced by a sheaf morphism, formed by descending the maps of fibers
and reindexing the target inclusions along the original components map. -/
def componentFiberCoproductMap {X Y : Sheaf J (Type w)} (f : X ⟶ Y) :
    (∐ componentFiber J X) ⟶ (∐ componentFiber J Y) :=
  Sigma.desc fun a ↦ componentFiberMap J f a ≫ Sigma.ι (componentFiber J Y) ((π₀ J).map f a)

/-- The coproduct map sends each inclusion to the corresponding fiber map followed by the
inclusion indexed by the image component. -/
@[reassoc (attr := simp)]
theorem ι_componentFiberCoproductMap {X Y : Sheaf J (Type w)} (f : X ⟶ Y) (a : (π₀ J).obj X) :
    Sigma.ι (componentFiber J X) a ≫ componentFiberCoproductMap J f =
      componentFiberMap J f a ≫ Sigma.ι (componentFiber J Y) ((π₀ J).map f a) :=
  Sigma.ι_comp_desc _ _

/-- The actual comparison of coproducts with their sheaves commutes with each sheaf morphism. -/
@[reassoc (attr := simp)]
theorem componentFiberCoproductIso_naturality {X Y : Sheaf J (Type w)} (f : X ⟶ Y) :
    componentFiberCoproductMap J f ≫ (componentFiberCoproductIso J Y).hom =
      (componentFiberCoproductIso J X).hom ≫ f := by
  apply Sigma.hom_ext
  intro a
  simp

/-- The functor taking the chosen coproduct of the component fibers, acting by the actual
maps of fibers on morphisms. -/
def componentFiberCoproductFunctor : Sheaf J (Type w) ⥤ Sheaf J (Type w) where
  obj X := ∐ componentFiber J X
  map f := componentFiberCoproductMap J f
  map_id X := (cancel_mono (componentFiberCoproductIso J X).hom).1 (by simp)
  map_comp f g := (cancel_mono (componentFiberCoproductIso J _).hom).1 (by simp [Category.assoc])

/-- The actual coproduct comparison is a natural isomorphism to the identity functor. -/
def componentFiberCoproductNatIso : componentFiberCoproductFunctor J ≅ 𝟭 (Sheaf J (Type w)) :=
  NatIso.ofComponents (componentFiberCoproductIso J) (componentFiberCoproductIso_naturality J)

end CategoryTheory.Sheaf
