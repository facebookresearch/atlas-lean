/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleImageLocal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Sections of a native image that need local lifts

The diagonal map from the integer sheaf supported at the common point of a three-point
space has no global preimage of `(1,0)`. The two local preimages give a section of its actual
image, whose inclusion retains the respective values on the two covering opens. Doubling
the diagonal instead excludes the odd section even on the open containing the first point.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleImageLocalTests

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

private theorem covering : Sieve.generate (Presieve.ofArrows branch intoWhole) ∈ site whole := by
  apply (Opens.mem_grothendieckTopology space).mpr
  intro x _
  by_cases hx : x = (b : space)
  · refine ⟨branch true, intoWhole true, Sieve.le_generate _ _ _ (.mk true), ?_⟩
    subst x
    change b ≠ a
    decide
  · exact ⟨branch false, intoWhole false, Sieve.le_generate _ _ _ (.mk false), hx⟩

private theorem locallyLiftable : Presheaf.imageSieve
    ((PresheafOfModules.toPresheaf R.obj).map f.val) (U := whole) (leftIndicator whole) ∈
      site whole := by
  refine site.superset_covering ((Sieve.generate_le_iff _ _).2 ?_) covering
  intro V i hi
  cases hi with
  | mk side => exact indicator_locally_in_range side

private abbrev F := (ModuleObj.moduleSheafEquivalence site scalarSheaf).inverse

/-- A section of the actual image has the indicator as its inclusion. The original
map nevertheless has no global preimage of that section of the target. -/
example : (∃! t : (image f).val.obj (op whole), (image.ι f).val.app (op whole) t =
    leftIndicator whole) ∧
    ¬ ∃ s : source.val.obj (op whole), f.val.app (op whole) s = leftIndicator whole :=
  ⟨ModuleObj.existsUnique_internalImageSection site scalarSheaf f whole
    (leftIndicator whole) locallyLiftable, indicator_not_in_range⟩

/-- The actual internal image inclusion reads one on the left and zero on the right after
restricting the lifted image section, using the native image's own restriction maps. -/
example : ∃ t : (image f).val.obj (op whole),
    ((F.map (image.ι f)).hom.hom.app (op leftOpen)
      ((image f).val.map (intoWhole false).op t)) ⟨false, by change a ≠ b; decide⟩ = 1 ∧
    ((F.map (image.ι f)).hom.hom.app (op rightOpen)
      ((image f).val.map (intoWhole true).op t)) ⟨true, by change b ≠ a; decide⟩ = 0 := by
  let e := ModuleObj.internalImageSections site scalarSheaf f
  let q := (⟨leftIndicator whole, locallyLiftable⟩ :
    {s : target.val.obj (op whole) // Presheaf.imageSieve
      ((PresheafOfModules.toPresheaf R.obj).map f.val) (U := whole) s ∈ site whole})
  let t := (e whole).symm q
  have hread (side : Bool) :
      ((F.map (image.ι f)).hom.hom.app (op (branch side))
        ((image f).val.map (intoWhole side).op t)) =
        target.val.map (intoWhole side).op (leftIndicator whole) := by
    have hi := ModuleObj.internalImageSections_val site scalarSheaf f (branch side)
      ((image f).val.map (intoWhole side).op t)
    have hr := ModuleObj.internalImageSections_restrict site scalarSheaf f (intoWhole side) t
    exact hi.symm.trans ((congrArg Subtype.val hr).trans
      (congrArg (fun z : target.val.obj (op whole) ↦ target.val.map (intoWhole side).op z)
        (congrArg Subtype.val ((e whole).apply_symm_apply q))))
  refine ⟨t, ?_, ?_⟩
  · exact congrArg (fun z : target.val.obj (op leftOpen) ↦
      z ⟨false, by change a ≠ b; decide⟩) (hread false)
  · exact congrArg (fun z : target.val.obj (op rightOpen) ↦
      z ⟨true, by change b ≠ a; decide⟩) (hread true)

/-- The native image section has the prescribed global inclusion, and naturality of that
inclusion gives the two concrete values on the proper opens. -/
example : ∃ t : (image f).val.obj (op whole),
    (image.ι f).val.app (op whole) t = leftIndicator whole ∧
    ((F.map (image.ι f)).hom.hom.app (op leftOpen)
      ((image f).val.map (intoWhole false).op t)) ⟨false, by change a ≠ b; decide⟩ = 1 ∧
    ((F.map (image.ι f)).hom.hom.app (op rightOpen)
      ((image f).val.map (intoWhole true).op t)) ⟨true, by change b ≠ a; decide⟩ = 0 := by
  obtain ⟨t, ht, _⟩ := ModuleObj.existsUnique_internalImageSection site scalarSheaf f whole
    (leftIndicator whole) locallyLiftable
  have hread (side : Bool) :
      (image.ι f).val.app (op (branch side)) ((image f).val.map (intoWhole side).op t) =
        target.val.map (intoWhole side).op (leftIndicator whole) :=
    (PresheafOfModules.naturality_apply (image.ι f).val (intoWhole side).op t).trans
      (congrArg (fun s : target.val.obj (op whole) ↦ target.val.map (intoWhole side).op s) ht)
  refine ⟨t, ht, ?_, ?_⟩
  · let x : SidesOver leftOpen := ⟨false, by change a ≠ b; decide⟩
    have hleft : target.val.map (intoWhole false).op (leftIndicator whole) x = 1 := rfl
    exact (congrArg (fun s : target.val.obj (op leftOpen) ↦ s x) (hread false)).trans hleft
  · let x : SidesOver rightOpen := ⟨true, by change b ≠ a; decide⟩
    have hright : target.val.map (intoWhole true).op (leftIndicator whole) x = 0 := rfl
    exact (congrArg (fun s : target.val.obj (op rightOpen) ↦ s x) (hread true)).trans hright

private abbrev doubled : source ⟶ target := f + f

/-- An odd value on the proper left open is excluded from the actual image of the doubled map. -/
example : ¬ ∃ t : (image doubled).val.obj (op leftOpen),
    ((F.map (image.ι doubled)).hom.hom.app (op leftOpen) t) = leftIndicator leftOpen := by
  rintro ⟨t, ht⟩
  let q := ModuleObj.internalImageSections site scalarSheaf doubled leftOpen t
  have hq : q.val = leftIndicator leftOpen :=
    (ModuleObj.internalImageSections_val site scalarSheaf doubled leftOpen t).trans ht
  have hcover := q.property
  rw [hq] at hcover
  have ha : (a : space) ∈ leftOpen := by change a ≠ b; decide
  obtain ⟨W, i, hi, haw⟩ := (Opens.mem_grothendieckTopology space).mp hcover a ha
  obtain ⟨s, hs⟩ := hi
  let x : SidesOver W := ⟨false, haw⟩
  let y : TipOver W := ⟨PUnit.unit, commonPoint W haw⟩
  have he := congrArg (fun z : target.val.obj (op W) ↦ z x) hs
  change s y + s y = (1 : ℤ) at he
  omega

end InternalModuleImageLocalTests
