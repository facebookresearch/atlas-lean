/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import MathlibExt.CategoryTheory.Sites.ConnectedComponents

/-!
# Fibers of the connected-components unit

The fiber at a component is the pullback of the unit along the corresponding point of the
literal constant sheaf. Its sections are exactly the sections with that component. The
fiber inclusions exhibit the original sheaf as a coproduct, and each fiber has terminal
connected components.
-/

@[expose] public section

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

open Limits

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.IsLocallyConnectedSite] [HasColimitsOfShape Cᵒᵖ (Type w)]

/-- The point of the literal constant components sheaf given by a component `a`. -/
def componentPoint (X : Sheaf J (Type w)) (a : (π₀ J).obj X) :
    (constantOfConnectedCovers J).obj (PUnit : Type w) ⟶
      (constantOfConnectedCovers J).obj ((π₀ J).obj X) :=
  (constantOfConnectedCovers J).map (TypeCat.ofHom fun _ : PUnit ↦ a)

/-- The actual sheaf pullback of the components unit along the point at `a`. -/
def componentFiber (X : Sheaf J (Type w)) (a : (π₀ J).obj X) : Sheaf J (Type w) :=
  pullback ((π₀Adj J).unit.app X) (componentPoint J X a)

/-- The inclusion of a component fiber is the first pullback projection. -/
def componentFiberι (X : Sheaf J (Type w)) (a : (π₀ J).obj X) : componentFiber J X a ⟶ X :=
  pullback.fst _ _

/-- The component of a section of the fiber at `a`, included into `X`, is `a`. -/
theorem componentFiberι_component (X : Sheaf J (Type w)) (a : (π₀ J).obj X)
    (U : Cᵒᵖ) (s : (componentFiber J X a).obj.obj U) :
    ((π₀Adj J).unit.app X).hom.app U ((componentFiberι J X a).hom.app U s) = a := by
  have h := pullback.condition (f := (π₀Adj J).unit.app X) (g := componentPoint J X a)
  have hU := congrArg (fun f : componentFiber J X a ⟶
    (constantOfConnectedCovers J).obj ((π₀ J).obj X) ↦ f.hom.app U) h
  exact ConcreteCategory.congr_hom hU s

/-- Evaluation of the chosen pullback identifies its sections with the literal fibers of the
unit on sections. The forward map is the first projection. -/
def componentFiberSectionEquiv (X : Sheaf J (Type w)) (a : (π₀ J).obj X) (U : Cᵒᵖ) :
    (componentFiber J X a).obj.obj U ≃
      {s : X.obj.obj U // ((π₀Adj J).unit.app X).hom.app U s = a} := by
  let E := sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj U
  have hp := (IsPullback.of_hasPullback ((π₀Adj J).unit.app X) (componentPoint J X a)).map E
  refine Equiv.ofBijective (fun s ↦ ⟨(componentFiberι J X a).hom.app U s,
    componentFiberι_component J X a U s⟩) ⟨?_, ?_⟩
  · intro s t h
    exact Types.ext_of_isPullback hp (congrArg Subtype.val h)
      (@Subsingleton.elim (PUnit : Type w) inferInstance _ _)
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht, -⟩ := Types.exists_of_isPullback hp s (PUnit.unit : PUnit.{w + 1}) hs
    exact ⟨t, Subtype.ext ht⟩

/-- The forward section equivalence reads the actual inclusion of the fiber. -/
@[simp]
theorem componentFiberSectionEquiv_val (X : Sheaf J (Type w)) (a : (π₀ J).obj X)
    (U : Cᵒᵖ) (s : (componentFiber J X a).obj.obj U) :
    (componentFiberSectionEquiv J X a U s).val = (componentFiberι J X a).hom.app U s := rfl

/-- The cocone with vertex `X` and legs the actual fiber inclusions. -/
def componentFiberCofan (X : Sheaf J (Type w)) : Cofan (componentFiber J X) :=
  Cofan.mk X (componentFiberι J X)

/-- The fiber inclusions present `X` as a coproduct in the category of sheaves. At every
object the evaluated cocone is the coproduct of the fibers of the unit on sections. -/
def componentFiberCofanIsColimit (X : Sheaf J (Type w)) : IsColimit (componentFiberCofan J X) := by
  refine isColimitOfReflects (sheafToPresheaf J (Type w)) ?_
  apply evaluationJointlyReflectsColimits
  intro U
  let E := sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj U
  change IsColimit (E.mapCocone (componentFiberCofan J X))
  let e := Discrete.compNatIsoDiscrete (componentFiber J X) E
  let c : Cofan (fun a ↦ (componentFiber J X a).obj.obj U) :=
    (Cocone.precompose e.inv).obj (E.mapCocone (componentFiberCofan J X))
  apply (IsColimit.precomposeHomEquiv e.symm _).1
  change IsColimit c
  let σ := (Equiv.sigmaCongrRight (fun a ↦ componentFiberSectionEquiv J X a U)).trans
    (Equiv.sigmaFiberEquiv (((π₀Adj J).unit.app X).hom.app U))
  exact ((Cofan.nonempty_isColimit_iff_bijective_fromSigma c).2
    (show Function.Bijective c.cofanTypes.fromSigma from σ.bijective)).some

/-- On taking components, every section of a fiber maps to the indexing component. -/
theorem π₀_map_componentFiberι_apply (X : Sheaf J (Type w)) (a : (π₀ J).obj X)
    (x : (π₀ J).obj (componentFiber J X a)) : (π₀ J).map (componentFiberι J X a) x = a := by
  obtain ⟨U, s, rfl⟩ := Types.jointly_surjective' x
  calc
    _ = colimit.ι X.obj U ((componentFiberι J X a).hom.app U s) :=
      ConcreteCategory.congr_hom (colimit.ι_map (componentFiberι J X a).hom U) s
    _ = _ := by simpa only [π₀Adj_unit_app_app] using componentFiberι_component J X a U s

/-- Each fiber has terminal connected components. The preserved coproduct injects its
components into those of `X` with image the indexing point, and a section representing that
point supplies a section of the fiber. -/
def isTerminalπ₀ComponentFiber (X : Sheaf J (Type w)) (a : (π₀ J).obj X) :
    IsTerminal ((π₀ J).obj (componentFiber J X a)) := by
  letI : (π₀.{u, v, w} J).IsLeftAdjoint := (π₀Adj J).isLeftAdjoint
  let e := Discrete.compNatIsoDiscrete (componentFiber J X) (π₀ J)
  let c : Cofan (fun b ↦ (π₀ J).obj (componentFiber J X b)) :=
    (Cocone.precompose e.inv).obj ((π₀ J).mapCocone (componentFiberCofan J X))
  have hc : IsColimit c := (IsColimit.precomposeHomEquiv e.symm _).2
    (isColimitOfPreserves (π₀ J) (componentFiberCofanIsColimit J X))
  have inj : Function.Injective ((π₀ J).map (componentFiberι J X a)) :=
    Cofan.inj_injective_of_isColimit hc a
  have hex : Nonempty ((π₀ J).obj (componentFiber J X a)) := by
    obtain ⟨U, s, hs⟩ := Types.jointly_surjective' (F := X.obj) a
    have hs' : ((π₀Adj J).unit.app X).hom.app U s = a :=
      (ConcreteCategory.congr_hom (π₀Adj_unit_app_app J X U) s).trans hs
    exact ⟨colimit.ι (componentFiber J X a).obj U
      ((componentFiberSectionEquiv J X a U).symm ⟨s, hs'⟩)⟩
  let point := Classical.choice hex
  refine IsTerminal.ofUniqueHom (fun _ ↦ TypeCat.ofHom (fun _ ↦ point)) ?_
  intro A f
  apply ConcreteCategory.hom_ext
  intro x
  exact inj ((π₀_map_componentFiberι_apply J X a _).trans
    (π₀_map_componentFiberι_apply J X a _).symm)

end CategoryTheory.Sheaf
