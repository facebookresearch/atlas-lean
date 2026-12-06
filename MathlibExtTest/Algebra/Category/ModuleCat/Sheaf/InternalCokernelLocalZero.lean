/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalCokernelLocalZero
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Locally lifted and locally obstructed sections

On the three-point space with a common point in every nonempty open, the diagonal map
from the integer sheaf supported at the common point admits two different local lifts
of the off-diagonal class `(1,0)`. Doubling that map leaves an odd value obstructed on
every neighborhood of the first side point.-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalCokernelLocalZeroTests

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

private abbrev associated (g : source ⟶ target) : SheafOfModules.{0} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj (cokernel g.val)

/-- The indicator dies in the internal cokernel even though no global preimage exists. -/
example :
    (ModuleObj.internalSheafifiedCokernelπ site scalarSheaf f).hom.hom.app
      (op whole) (leftIndicator whole) = (0 : (associated f).val.obj (op whole)) ∧
    ¬ ∃ t : source.val.obj (op whole), f.val.app (op whole) t = leftIndicator whole := by
  constructor
  · apply (ModuleObj.internalSheafifiedCokernelπ_eq_zero_iff_imageSieve_mem
      site scalarSheaf f whole (leftIndicator whole)).2
    refine site.superset_covering ((Sieve.generate_le_iff _ _).2 ?_) covering
    intro V i hi
    cases hi with
    | mk side => exact indicator_locally_in_range side
  · exact indicator_not_in_range

private abbrev doubled : source ⟶ target := f + f

/-- On the proper open containing `a` but not `b`, doubling the diagonal map cannot
locally lift an odd section. Its image in the actual internal cokernel is nonzero. -/
example : (ModuleObj.internalSheafifiedCokernelπ site scalarSheaf doubled).hom.hom.app
    (op leftOpen) (leftIndicator leftOpen) ≠ (0 : (associated doubled).val.obj (op leftOpen)) := by
  intro hz
  obtain ⟨K, hK, hlift⟩ := (ModuleObj.internalSheafifiedCokernelπ_eq_zero_iff_exists_cover
    site scalarSheaf doubled leftOpen (leftIndicator leftOpen)).1 hz
  have ha : (a : space) ∈ leftOpen := by change a ≠ b; decide
  obtain ⟨W, i, hi, haw⟩ := (Opens.mem_grothendieckTopology space).mp hK a ha
  obtain ⟨t, ht⟩ := hlift i hi
  let x : SidesOver W := ⟨false, haw⟩
  let y : TipOver W := ⟨PUnit.unit, commonPoint W haw⟩
  have he := congrArg (fun q : target.val.obj (op W) ↦ q x) ht
  change t y + t y = (1 : ℤ) at he
  omega

end InternalCokernelLocalZeroTests
