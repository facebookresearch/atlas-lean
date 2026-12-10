/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Sites.EpiMono
public import MathlibExt.CategoryTheory.SheafTorsorGroupoids
public import MathlibExt.CategoryTheory.Sites.SheafTorsor

/-!
# Torsors under a sheaf of modules as torsors under its sheaf of groups

Torsors under a sheaf of groups `G` on a site are defined in
`MathlibExt.CategoryTheory.SheafTorsorGroupoids`: an action of `G` on a sheaf of sets `P`
(`SheafTorsorGroupoids.Action`) is a torsor (`SheafTorsorGroupoids.IsTorsor`) when `P ⟶ ⊤` is an
epimorphism and `(p, g) ↦ (p, p · g)` is an isomorphism, and `SheafTorsorGroupoids.TorsorGroupoid`
is the groupoid of torsors. Torsors under a sheaf of `R`-modules `M` (`CategoryTheory.SheafTorsor`)
are stated on sections instead, which is the form the extension class of a torsor uses. This file
shows that the two notions agree for the sheaf of groups underlying `M`.

* `CategoryTheory.SheafTorsor.groupSheaf M`: the sheaf of groups underlying `M`, whose sections
  over `U` are `Multiplicative (M(U))`;
* `CategoryTheory.SheafTorsor.toAction` and `CategoryTheory.SheafTorsor.isTorsor_toAction`: an
  `M`-torsor is a torsor under `groupSheaf M` in the sense of `SheafTorsorGroupoids`;
* `CategoryTheory.SheafTorsor.ofAction` and `CategoryTheory.SheafTorsor.equivTorsorGroupoid`: every
  torsor under `groupSheaf M` comes from a unique `M`-torsor, when sheaves of sets on the site can
  be sheafified;
* `CategoryTheory.SheafTorsor.fullyFaithfulToActionFunctor`: morphisms of `M`-torsors are the
  equivariant morphisms of the actions.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits Opposite MathlibExt.CategoryTheory.SheafTorsorGroupoids

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]

namespace SheafTorsor

variable (R) in
/-- The group underlying an `R`-module: its additive group, made multiplicative. -/
abbrev moduleToGrp : ModuleCat.{w} R ⥤ GrpCat.{w} :=
  forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} ⋙ forget₂ AddCommGrpCat.{w} AddGrpCat.{w} ⋙
    groupAddGroupEquivalence.inverse

variable [J.HasSheafCompose (moduleToGrp R)]

variable (M) in
/-- The sheaf of groups underlying a sheaf of `R`-modules `M`: its sections over `U` are
`Multiplicative (M(U))`. -/
abbrev groupSheaf (M : Sheaf J (ModuleCat.{w} R)) : Sheaf J GrpCat.{w} :=
  (sheafCompose J (moduleToGrp R)).obj M

variable {M : Sheaf J (ModuleCat.{w} R)}

/-- An `M`-torsor as an action of the sheaf of groups `groupSheaf M` in the sense of
`MathlibExt.CategoryTheory.SheafTorsorGroupoids.Action`: the same sheaf of sets, with `g` acting as
`m = Multiplicative.toAdd g`. -/
def toAction (T : SheafTorsor M) :
    MathlibExt.CategoryTheory.SheafTorsorGroupoids.Action J (groupSheaf M) where
  sheaf := T.P
  action :=
    { app U := TypeCat.ofHom fun x ↦ T.act U x.1 (Multiplicative.toAdd (α := M.obj.obj U) x.2)
      naturality U V f := by
        ext x
        exact (T.act_map f x.1 _).symm }
  unit U p := T.act_zero U p
  associative U p g h := (T.act_add U p _ _).symm

/-- The sheaf of the action attached to an `M`-torsor is the torsor's sheaf of sets. -/
@[simp]
lemma toAction_sheaf (T : SheafTorsor M) : T.toAction.sheaf = T.P := rfl

/-- In the action attached to an `M`-torsor, `g` acts as `Multiplicative.toAdd g`. -/
@[simp]
lemma toAction_action_app (T : SheafTorsor M) (U : Cᵒᵖ)
    (x : (pairs T.P.obj (groupSets J (groupSheaf M)).obj).obj U) :
    T.toAction.action.app U x = T.act U x.1 (Multiplicative.toAdd (α := M.obj.obj U) x.2) := rfl

-- Sections of the terminal sheaf of sets form a subsingleton.
lemma subsingleton_terminal_obj (U : Cᵒᵖ) :
    Subsingleton ((⊤_ Sheaf J (Type w)).obj.obj U) :=
  (Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj
    (sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj U) _
      terminalIsTerminal)).instSubsingleton

/-- An `M`-torsor is a torsor under `groupSheaf M` in the sense of
`MathlibExt.CategoryTheory.SheafTorsorGroupoids.IsTorsor`. -/
theorem isTorsor_toAction (T : SheafTorsor M) : IsTorsor J (groupSheaf M) T.toAction := by
  refine ⟨?_, ?_⟩
  · have : Sheaf.IsLocallySurjective (terminal.from T.toAction.sheaf) := by
      refine ⟨fun {U} s ↦ J.superset_covering ?_ (T.locallyNonempty U)⟩
      rintro V g ⟨t⟩
      exact ⟨t, (subsingleton_terminal_obj (op V)).elim _ _⟩
    exact Sheaf.epi_of_isLocallySurjective _
  · have (U : Cᵒᵖ) : IsIso ((actionPair J (groupSheaf M) T.toAction).app U) := by
      refine (isIso_iff_bijective _).2 ⟨?_, ?_⟩
      · rintro ⟨p, g⟩ ⟨p', g'⟩ h
        obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
        exact Prod.ext rfl ((T.bijective U p).1 h')
      · rintro ⟨p, q⟩
        obtain ⟨m, hm⟩ := (T.bijective U p).2 q
        exact ⟨(p, Multiplicative.ofAdd m), Prod.ext rfl hm⟩
    exact NatIso.isIso_of_isIso_app _

/-- An `M`-torsor from a torsor under `groupSheaf M` in the sense of
`MathlibExt.CategoryTheory.SheafTorsorGroupoids`, with `m` acting as `Multiplicative.ofAdd m`,
when sheafification of presheaves of sets exists on the site. -/
def ofAction [HasSheafify J (Type w)]
    (X : MathlibExt.CategoryTheory.SheafTorsorGroupoids.Action J (groupSheaf M))
    (hX : IsTorsor J (groupSheaf M) X) : SheafTorsor M where
  P := X.sheaf
  act U p m := X.action.app U (p, Multiplicative.ofAdd m)
  act_zero U p := X.unit U p
  act_add U p m m' := (X.associative U p _ _).symm
  act_map f p m := (congrArg (fun a ↦ a (p, Multiplicative.ofAdd m)) (X.action.naturality f)).symm
  bijective U p := by
    have := hX.2
    obtain ⟨hi, hs⟩ := (isIso_iff_bijective ((actionPair J (groupSheaf M) X).app U)).1 inferInstance
    refine ⟨fun m m' h ↦ ?_, fun q ↦ ?_⟩
    · exact congrArg (fun x ↦ Multiplicative.toAdd x.2)
        (@hi (p, Multiplicative.ofAdd m) (p, Multiplicative.ofAdd m') (Prod.ext rfl h))
    · obtain ⟨⟨p', g⟩, hg⟩ := hs (p, q)
      obtain ⟨rfl, hq⟩ := Prod.ext_iff.1 hg
      exact ⟨Multiplicative.toAdd g, hq⟩
  locallyNonempty Y := by
    have := (Sheaf.isLocallySurjective_iff_epi (terminal.from X.sheaf)).2 hX.1
    have hU := Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj
      (sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj (op Y)) _ terminalIsTerminal)
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J (terminal.from X.sheaf).hom
      (@default _ hU.toInhabited))
    rintro V g ⟨t, -⟩
    exact ⟨t⟩

/-- Going from an `M`-torsor to an action and back gives the torsor back, when sheafification of
presheaves of sets exists on the site. -/
@[simp]
lemma ofAction_toAction [HasSheafify J (Type w)] (T : SheafTorsor M) :
    ofAction T.toAction T.isTorsor_toAction = T := rfl

/-- Going from a torsor under `groupSheaf M` to an `M`-torsor and back gives the action back, when
sheafification of presheaves of sets exists on the site. -/
@[simp]
lemma toAction_ofAction [HasSheafify J (Type w)]
    (X : MathlibExt.CategoryTheory.SheafTorsorGroupoids.Action J (groupSheaf M))
    (hX : IsTorsor J (groupSheaf M) X) : (ofAction X hX).toAction = X := rfl

/-- `M`-torsors are the objects of the torsor groupoid
`MathlibExt.CategoryTheory.SheafTorsorGroupoids.TorsorGroupoid J (groupSheaf M)`, when
sheafification of presheaves of sets exists on the site. -/
def equivTorsorGroupoid [HasSheafify J (Type w)] :
    SheafTorsor M ≃ TorsorGroupoid J (groupSheaf M) where
  toFun T := ⟨⟨T.toAction, T.isTorsor_toAction⟩⟩
  invFun X := ofAction X.of.obj X.of.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- The functor from `M`-torsors to actions of `groupSheaf M`: it sends an `M`-torsor `T` to
`T.toAction`, and a morphism `f` of `M`-torsors to the action morphism with the same underlying
morphism of sheaves `f.hom`. -/
def toActionFunctor :
    SheafTorsor M ⥤ MathlibExt.CategoryTheory.SheafTorsorGroupoids.Action J (groupSheaf M) where
  obj T := T.toAction
  map f := (⟨f.hom, fun U p _ ↦ f.comm U p _⟩ : ActionHom J (groupSheaf M) _ _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor from `M`-torsors to actions of `groupSheaf M` is fully faithful: morphisms of
`M`-torsors are the equivariant morphisms of the actions. -/
def fullyFaithfulToActionFunctor : (toActionFunctor (J := J) (M := M)).FullyFaithful where
  preimage {T T'} f := ⟨(show ActionHom J (groupSheaf M) T.toAction T'.toAction from f).val,
    fun U p m ↦ (show ActionHom J (groupSheaf M) T.toAction T'.toAction from f).property U p
      (Multiplicative.ofAdd m)⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

end SheafTorsor

end CategoryTheory
