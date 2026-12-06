/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.SheafComponentFiberNaturality

/-!
# Sheaf morphisms in component coordinates

A morphism of sheaves on a locally connected site is equivalent to a function on their
component sets together with maps of the corresponding actual component fibers. The
inverse glues the fiber maps along their target inclusions using the source coproduct.
-/

@[expose] public section

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

open Limits

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.IsLocallyConnectedSite] [HasColimitsOfShape Cᵒᵖ (Type w)]

/-- A function on the components of two sheaves, with a map from each source fiber to
its indicated target fiber. -/
abbrev ComponentFiberHomData (X Y : Sheaf J (Type w)) :=
  Σ index : (π₀ J).obj X → (π₀ J).obj Y,
    ∀ a, componentFiber J X a ⟶ componentFiber J Y (index a)

/-- Glue the given fiber maps followed by the target inclusions, using the source coproduct. -/
def componentFiberHomDataGlue {X Y : Sheaf J (Type w)} (data : ComponentFiberHomData J X Y) :
    X ⟶ Y :=
  (componentFiberCofanIsColimit J X).desc
    (Cofan.mk Y (fun a ↦ data.2 a ≫ componentFiberι J Y (data.1 a)))

/-- The glued morphism on a source fiber is the specified fiber map followed by the
indicated target inclusion. -/
@[reassoc]
theorem ι_componentFiberHomDataGlue {X Y : Sheaf J (Type w)}
    (data : ComponentFiberHomData J X Y) (a : (π₀ J).obj X) :
    componentFiberι J X a ≫ componentFiberHomDataGlue J data =
      data.2 a ≫ componentFiberι J Y (data.1 a) :=
  (componentFiberCofanIsColimit J X).fac _ (Discrete.mk a)

private theorem data_eq_of_inclusions {X Y : Sheaf J (Type w)} (f : X ⟶ Y)
    (index : (π₀ J).obj X → (π₀ J).obj Y)
    (fiberMap : ∀ a, componentFiber J X a ⟶ componentFiber J Y (index a))
    (commutes : ∀ a, componentFiberι J X a ≫ f = fiberMap a ≫ componentFiberι J Y (index a)) :
    (⟨fun a ↦ (π₀ J).map f a, componentFiberMap J f⟩ : ComponentFiberHomData J X Y) =
      ⟨index, fiberMap⟩ := by
  have hindex : (fun a ↦ (π₀ J).map f a) = index := by
    funext a
    let point := ((isTerminalπ₀ComponentFiber J X a).from (PUnit : Type w)) PUnit.unit
    calc
      (π₀ J).map f a = (π₀ J).map f ((π₀ J).map (componentFiberι J X a) point) :=
        congrArg ((π₀ J).map f) (π₀_map_componentFiberι_apply J X a point).symm
      _ = (π₀ J).map (componentFiberι J X a ≫ f) point :=
        (ConcreteCategory.congr_hom ((π₀ J).map_comp (componentFiberι J X a) f) point).symm
      _ = (π₀ J).map (fiberMap a ≫ componentFiberι J Y (index a)) point :=
        congrArg (fun g : componentFiber J X a ⟶ Y ↦ (π₀ J).map g point) (commutes a)
      _ = (π₀ J).map (componentFiberι J Y (index a)) ((π₀ J).map (fiberMap a) point) :=
        ConcreteCategory.congr_hom
          ((π₀ J).map_comp (fiberMap a) (componentFiberι J Y (index a))) point
      _ = index a := π₀_map_componentFiberι_apply J Y (index a) _
  subst index
  apply congrArg (Sigma.mk (fun a ↦ (π₀ J).map f a))
  funext a
  apply pullback.hom_ext (f := (π₀Adj J).unit.app Y) (g := componentPoint J Y ((π₀ J).map f a))
  · exact (componentFiberMap_ι J f a).trans (commutes a)
  · apply Sheaf.hom_ext
    ext U s
    exact @Subsingleton.elim (PUnit : Type w) inferInstance _ _

/-- Morphisms of sheaves are equivalent to a function on components and actual maps of fibers.
The forward map is given by `π₀` and the induced pullback maps; the inverse is coproduct descent. -/
def componentFiberHomEquiv (X Y : Sheaf J (Type w)) :
    (X ⟶ Y) ≃ ComponentFiberHomData J X Y where
  toFun f := ⟨fun a ↦ (π₀ J).map f a, componentFiberMap J f⟩
  invFun := componentFiberHomDataGlue J
  left_inv f := by
    apply (componentFiberCofanIsColimit J X).hom_ext
    rintro ⟨a⟩
    exact (ι_componentFiberHomDataGlue J _ a).trans (componentFiberMap_ι J f a)
  right_inv := by
    rintro ⟨index, fiberMap⟩
    exact data_eq_of_inclusions J (componentFiberHomDataGlue J ⟨index, fiberMap⟩) index fiberMap
      (ι_componentFiberHomDataGlue J ⟨index, fiberMap⟩)

end CategoryTheory.Sheaf
