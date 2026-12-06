/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleCokernel
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# A presheaf quotient class that vanishes in the internal cokernel

The three-point space has a point `c` in every nonempty open. Its skyscraper of integers
at `c` maps diagonally to the sheaf of integers supported at `a` and `b`. On the two
opens separating `a` and `b`, each remaining coordinate can be lifted independently.
The global pair `(1,0)` is not a diagonal pair but is locally in the image.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalCokernelSheafificationNecessary

private inductive Point
  | a | b | c
  deriving DecidableEq

open Point

private instance : TopologicalSpace Point where
    IsOpen := fun s ↦ ∀ ⦃p : Point⦄, p ∈ s → c ∈ s
    isOpen_univ := fun _ _ ↦ Set.mem_univ c
    isOpen_inter := fun _ _ hs ht _ hp ↦ ⟨hs hp.1, ht hp.2⟩
    isOpen_sUnion := fun _ hs _ hp ↦ by
      obtain ⟨s, hfamily, hmem⟩ := Set.mem_sUnion.mp hp
      exact Set.mem_sUnion.mpr ⟨s, hfamily, hs s hfamily hmem⟩

private abbrev space : TopCat := TopCat.of Point

attribute [local instance] CommRingObj.ofSheaf

private abbrev site := Opens.grothendieckTopology space
private abbrev whole : Opens space := ⊤
private def leftOpen : Opens space := ⟨{p | p ≠ b}, fun _ _ ↦ by change c ≠ b; decide⟩
private def rightOpen : Opens space := ⟨{p | p ≠ a}, fun _ _ ↦ by change c ≠ a; decide⟩
private def branch (side : Bool) : Opens space := if side then rightOpen else leftOpen
private def intoWhole (side : Bool) : branch side ⟶ whole := homOfLE le_top
private theorem commonPoint (W : Opens space) {p : space} (hp : p ∈ W) : (c : space) ∈ W :=
  (show ∀ ⦃q : Point⦄, q ∈ W.carrier → c ∈ W.carrier from W.is_open') hp

private def tip : TopCat := @TopCat.of PUnit ⊥
private def sides : TopCat := @TopCat.of Bool ⊥
private def tipMap : tip ⟶ space := TopCat.ofHom ⟨fun _ : tip ↦ (c : space), continuous_const⟩
private def sidesMap : sides ⟶ space :=
  TopCat.ofHom ⟨fun t : sides ↦ if (show Bool from t) then b else a, continuous_bot⟩

private def integerSheaf (X : TopCat) : X.Sheaf CommRingCat.{0} where
  obj :=
    { obj := fun U ↦ CommRingCat.of (U.unop → ℤ)
      map := fun {U V} i ↦ CommRingCat.ofHom (RingHom.pi fun p : V.unop ↦
        Pi.evalRingHom (fun _ : U.unop ↦ ℤ) ⟨p.1, i.unop.le p.2⟩)
      map_id := by intro U; ext s p; rfl
      map_comp := by intro U V W i j; ext s p; rfl }
  property := (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget CommRingCat)).mpr
    (TopCat.Presheaf.toType_isSheaf X ℤ)

private abbrev scalarSheaf := (TopCat.Sheaf.pushforward CommRingCat tipMap).obj (integerSheaf tip)
private abbrev R := ModuleObj.underlyingRingSheaf site scalarSheaf
private abbrev T := ModuleObj.underlyingRingSheaf (Opens.grothendieckTopology sides)
  (integerSheaf sides)

private abbrev TipOver (W : Opens space) := (Opens.map tipMap).obj W
private abbrev SidesOver (W : Opens space) := (Opens.map sidesMap).obj W

private local instance :
    (Opens.map sidesMap).IsContinuous site (Opens.grothendieckTopology sides) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreserving_opens_map sidesMap) (coverPreserving_opens_map sidesMap)

private def diagonal : R ⟶ ((Opens.map sidesMap).sheafPushforwardContinuous RingCat
    site (Opens.grothendieckTopology sides)).obj T where
  hom :=
    { app := fun W ↦ RingCat.ofHom (RingHom.pi fun t : SidesOver W.unop ↦
        Pi.evalRingHom (fun _ : TipOver W.unop ↦ ℤ)
          ⟨PUnit.unit, commonPoint W.unop t.2⟩)
      naturality := by intro U V i; exact RingCat.hom_ext (RingHom.ext fun _ ↦ rfl) }

private abbrev source := SheafOfModules.unit R
private abbrev target : SheafOfModules.{0} R :=
  (SheafOfModules.pushforward diagonal).obj (SheafOfModules.unit T)
private abbrev f : source ⟶ target := SheafOfModules.unitToPushforwardObjUnit diagonal

private def leftIndicator (W : Opens space) : target.val.obj (op W) :=
  fun t : SidesOver W ↦ if (show Bool from t.val) then 0 else 1

private theorem indicator_not_in_range :
    letI : Module (R.obj.obj (op whole)) (target.val.obj (op whole)) :=
      (target.val.obj (op whole)).isModule
    leftIndicator whole ∉ (f.val.app (op whole)).hom.range := by
  let : Module (R.obj.obj (op whole)) (target.val.obj (op whole)) :=
    (target.val.obj (op whole)).isModule
  rintro ⟨s, hs⟩
  have ha := congrArg (fun t : target.val.obj (op whole) ↦ t ⟨false, Set.mem_univ _⟩) hs
  have hb := congrArg (fun t : target.val.obj (op whole) ↦ t ⟨true, Set.mem_univ _⟩) hs
  exact one_ne_zero (ha.symm.trans hb)

private theorem indicator_locally_in_range (side : Bool) :
    ∃ s : source.val.obj (op (branch side)),
      f.val.app (op (branch side)) s =
        target.val.map (intoWhole side).op (leftIndicator whole) := by
  refine ⟨(fun _ : TipOver (branch side) ↦ if side then 0 else 1), ?_⟩
  funext t
  obtain ⟨x, hx⟩ := t
  cases side <;> cases x
  · rfl
  · exact False.elim (hx rfl)
  · exact False.elim (hx rfl)
  · rfl

private abbrev quotient := cokernel f.val
private def globalClass : quotient.obj (op whole) := (cokernel.π f.val).app _ (leftIndicator whole)

/-- The class in the actual global presheaf cokernel is nonzero. -/
private theorem globalClass_ne_zero : globalClass ≠ 0 := by
  intro hz
  have hq := ModuleObj.presheafCokernelSectionEquiv_π site scalarSheaf f
    (op whole) (leftIndicator whole)
  change ModuleObj.presheafCokernelSectionEquiv site scalarSheaf f (op whole) globalClass = _ at hq
  rw [hz, map_zero] at hq
  let : Module (R.obj.obj (op whole)) (target.val.obj (op whole)) :=
    (target.val.obj (op whole)).isModule
  exact indicator_not_in_range ((Submodule.Quotient.mk_eq_zero _).mp hq.symm)

private theorem class_restricts_to_zero (side : Bool) :
    quotient.map (intoWhole side).op globalClass = 0 := by
  have hn := PresheafOfModules.naturality_apply (cokernel.π f.val)
    (intoWhole side).op (leftIndicator whole)
  change (cokernel.π f.val).app (op (branch side))
    (target.val.map (intoWhole side).op (leftIndicator whole)) =
      quotient.map (intoWhole side).op globalClass at hn
  obtain ⟨s, hs⟩ := indicator_locally_in_range side
  refine hn.symm.trans ?_
  rw [← hs]
  exact congrArg (fun k : source.val ⟶ quotient ↦ k.app (op (branch side)) s)
    (cokernel.condition f.val)

private theorem covering : Sieve.generate (Presieve.ofArrows branch intoWhole) ∈ site whole := by
  apply (Opens.mem_grothendieckTopology space).mpr
  intro x _
  by_cases hx : x = (b : space)
  · refine ⟨branch true, intoWhole true, Sieve.le_generate _ _ _ (.mk true), ?_⟩
    subst x
    change b ≠ a
    decide
  · exact ⟨branch false, intoWhole false, Sieve.le_generate _ _ _ (.mk false), hx⟩

private abbrev associated := (PresheafOfModules.sheafification (𝟙 R.obj)).obj quotient
private abbrev η := CategoryTheory.toSheafify site quotient.presheaf
private abbrev carrier := associated.val.presheaf ⋙ forget Ab

private theorem unit_restricts_to_zero (side : Bool) :
    associated.val.presheaf.map (intoWhole side).op (η.app (op whole) globalClass) = 0 := by
  have he := congrArg (fun k : quotient.presheaf.obj (op whole) ⟶
      associated.val.presheaf.obj (op (branch side)) ↦ k globalClass)
    (η.naturality (intoWhole side).op)
  refine he.symm.trans ?_
  exact (congrArg (fun t : quotient.obj (op (branch side)) ↦ η.app (op (branch side)) t)
    (class_restricts_to_zero side)).trans (map_zero (η.app (op (branch side))).hom)

private theorem unit_kills_globalClass : η.app (op whole) globalClass = 0 := by
  have hs : Presheaf.IsSheaf site carrier :=
    (Presheaf.isSheaf_iff_isSheaf_comp site associated.val.presheaf (forget Ab)).mp
      associated.isSheaf
  have hsep : Presieve.IsSeparatedFor carrier (Presieve.ofArrows branch intoWhole) :=
    (Presieve.isSeparatedFor_iff_generate).mpr (hs.isSheafFor _ covering).isSeparatedFor
  apply hsep.ext
  intro W k hk
  cases hk with
  | mk side =>
    exact (unit_restricts_to_zero side).trans
      (map_zero (associated.val.presheaf.map (intoWhole side).op).hom).symm

/-- The literal nonzero presheaf quotient class dies under the actual sheafification unit.
The corresponding section under the internal cokernel projection is zero. -/
example : globalClass ≠ 0 ∧ η.app (op whole) globalClass = 0 ∧
    (ModuleObj.internalSheafifiedCokernelπ site scalarSheaf f).hom.hom.app
      (op whole) (leftIndicator whole) = (0 : associated.val.obj (op whole)) := by
  refine ⟨globalClass_ne_zero, unit_kills_globalClass, ?_⟩
  exact (ModuleObj.internalSheafifiedCokernelπ_apply site scalarSheaf f
    (op whole) (leftIndicator whole)).trans unit_kills_globalClass

/-- The global comparison from the presheaf cokernel to its associated sheaf is not injective. -/
example : ¬ Function.Injective (η.app (op whole)) := by
  intro hinj
  have hz : (η.app (op whole)) (0 : quotient.obj (op whole)) = 0 :=
    map_zero (η.app (op whole)).hom
  exact globalClass_ne_zero (hinj (unit_kills_globalClass.trans hz.symm))

end InternalCokernelSheafificationNecessary
