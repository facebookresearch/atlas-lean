/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Yoneda
public import MathlibExt.CategoryTheory.Sites.ConnectedComponents

/-! # A regular action whose equalizer is not preserved by connected components

On the trivial site of a one-object group, the representable sheaf is the regular action.
Translation by a nonidentity element has no fixed points, so its equalizer with the identity
has no sections. The regular action has one component, however, and the two endomorphisms
induce the same map on components. The equalizer comparison misses that component.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Limits Opposite

/-- In the trivial topology, a covering sieve is maximal, with the identity as a terminal
object of its arrow category. -/
instance GrothendieckTopology.isLocallyConnectedSite_bot (C : Type u) [Category.{v} C] :
    (⊥ : GrothendieckTopology C).IsLocallyConnectedSite where
  isConnected_of_mem {X} S hS := by
    obtain rfl := GrothendieckTopology.bot_covering.mp hS
    let terminal := (⊤ : Sieve X).arrows.categoryMk (𝟙 X) (by trivial)
    apply isConnected_of_isTerminal _ (x := terminal)
    refine IsTerminal.ofUniqueHom (fun arrow ↦ ObjectProperty.homMk
      (Over.homMk arrow.obj.hom (Category.comp_id _))) (fun arrow leg ↦ ?_)
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    have triangle : leg.hom.left ≫ 𝟙 X = arrow.obj.hom := Over.w leg.hom
    exact (Category.comp_id leg.hom.left).symm.trans triangle

namespace Sheaf

variable (G : Type u) [Group G]

/-- The regular action on a group, as the representable sheaf on its trivial one-object site. -/
def regularGroupAction : Sheaf (⊥ : GrothendieckTopology (SingleObj G)) (Type u) :=
  ⟨yoneda.obj (SingleObj.star G), Presheaf.isSheaf_bot _⟩

variable {G}

/-- The equivariant endomorphism given by left translation, induced by postcomposition with
the group element in the one-object category. -/
def regularGroupTranslation (element : G) : regularGroupAction G ⟶ regularGroupAction G :=
  ⟨yoneda.map (SingleObj.toEnd G element).asHom⟩

local notation "J" => (⊥ : GrothendieckTopology (SingleObj G))
local notation "R" => regularGroupAction G

/-- The components of the regular action are a subsingleton. -/
theorem regularGroupComponents_subsingleton : Subsingleton ((π₀.{0, u, u} J).obj R) := by
  let e : (π₀.{0, u, u} J).obj R ≅ PUnit :=
    HasColimit.isoOfNatIso (Coyoneda.objOpOp (SingleObj.star G)).symm ≪≫
      Coyoneda.colimitCoyonedaIso (op (op (SingleObj.star G)))
  exact ⟨fun first second ↦ e.toEquiv.injective (Subsingleton.elim _ _)⟩

/-- Identity and translation by a nonidentity element have no sections in their sheaf
equalizer, since such a section would give a fixed point of translation. -/
theorem regularGroupEqualizer_obj_isEmpty (element : G) (hne : element ≠ 1) (U : (SingleObj G)ᵒᵖ) :
    IsEmpty ((equalizer (𝟙 R) (regularGroupTranslation element)).obj.obj U) := by
  refine ⟨fun point ↦ ?_⟩
  let projected : G := (equalizer.ι (𝟙 R) (regularGroupTranslation element)).hom.app U point
  have fixed := congrArg (fun f : equalizer (𝟙 R) (regularGroupTranslation element) ⟶ R ↦
    f.hom.app U point) (equalizer.condition (𝟙 R) (regularGroupTranslation element))
  simp only [Category.comp_id] at fixed
  change projected = element * projected at fixed
  exact hne (mul_right_cancel (show element * projected = 1 * projected by
    simpa only [one_mul] using fixed.symm))

/-- The connected-components comparison for the identity and a nonidentity translation
is not surjective: the sheaf equalizer has no components, but the equalizer of the induced
maps contains the component of the identity element. -/
theorem regularGroupEqualizerComparison_not_surjective (element : G) (hne : element ≠ 1) :
    ¬ Function.Surjective
      (equalizerComparison (𝟙 R) (regularGroupTranslation element) (π₀.{0, u, u} J)) := by
  let components := π₀.{0, u, u} J
  let : Subsingleton (components.obj R) := regularGroupComponents_subsingleton
  let point : (PUnit : Type u) ⟶ components.obj R :=
    TypeCat.ofHom fun _ ↦ colimit.ι (R).obj (op (SingleObj.star G)) (1 : G)
  have condition : point ≫ components.map (𝟙 R) =
      point ≫ components.map (regularGroupTranslation element) :=
    ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _
  let lift := equalizer.lift point condition
  intro surj
  obtain ⟨preimage, _⟩ := surj (lift PUnit.unit)
  change colimit (equalizer (𝟙 R) (regularGroupTranslation element)).obj at preimage
  obtain ⟨U, localPoint, _⟩ := Types.jointly_surjective' preimage
  exact (regularGroupEqualizer_obj_isEmpty element hne U).false localPoint

/-- Connected components on the trivial one-object group site do not preserve the equalizer
of the regular action's identity and a nonidentity translation. -/
theorem not_preservesRegularGroupEqualizer (element : G) (hne : element ≠ 1) :
    ¬ PreservesLimit (parallelPair (𝟙 R) (regularGroupTranslation element)) (π₀.{0, u, u} J) := by
  intro h
  exact regularGroupEqualizerComparison_not_surjective element hne
    (((isIso_iff_bijective _).mp inferInstance).2)

end Sheaf

end CategoryTheory
