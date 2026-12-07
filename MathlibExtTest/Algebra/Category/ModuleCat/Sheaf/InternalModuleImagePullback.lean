/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleImagePullback
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Topology.Sheaves.SheafOfFunctions

/-!
# Local pullback lifts on a discrete two-point space

For integer-valued functions, pull back multiplication by six along multiplication by four.
The section with values three and one lifts on the first singleton, where the two pullback
coordinates are two and three. It cannot lift on any open containing the second point.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace InternalModuleImagePullbackTests

private local instance : TopologicalSpace Bool := ⊥
private abbrev space := TopCat.of Bool
private abbrev site := Opens.grothendieckTopology space
private abbrev whole : Opens space := ⊤
private def openAt (point : Bool) : Opens space := ⟨{x | x = point}, trivial⟩
private abbrev leftOpen := openAt false
private abbrev rightOpen := openAt true
private abbrev leftIn : leftOpen ⟶ whole := homOfLE le_top
private abbrev rightIn : rightOpen ⟶ whole := homOfLE le_top
private def leftPoint : leftOpen := ⟨false, rfl⟩

private def integerSheaf : Sheaf site CommRingCat.{0} where
  obj :=
    { obj := fun U ↦ CommRingCat.of (U.unop → ℤ)
      map := fun {U V} i ↦ CommRingCat.ofHom (RingHom.pi fun point : V.unop ↦
        Pi.evalRingHom (fun _ : U.unop ↦ ℤ) ⟨point.val, i.unop.le point.property⟩)
      map_id := by intro U; ext s point; rfl
      map_comp := by intro U V W i j; ext s point; rfl }
  property := (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget CommRingCat)).mpr
    (TopCat.Presheaf.toType_isSheaf space ℤ)

private abbrev R := ModuleObj.underlyingRingSheaf site integerSheaf
private abbrev line := SheafOfModules.unit R
private abbrev twice : line ⟶ line := 𝟙 line + 𝟙 line
private abbrev timesSix : line ⟶ line := twice + twice + twice
private abbrev timesFour : line ⟶ line := twice + twice
private abbrev projection : pullback timesSix timesFour ⟶ line := pullback.snd timesSix timesFour
private abbrev asPresheaf := PresheafOfModules.toPresheaf R.obj

private def marker : line.val.obj (op whole) := fun point ↦ if point.val then 1 else 3
private abbrev leftRestriction : line.val.obj (op leftOpen) := line.val.map leftIn.op marker
private def leftSource : line.val.obj (op leftOpen) := fun _ ↦ 2
private abbrev pullbackSieve : Sieve whole :=
  Presheaf.imageSieve (asPresheaf.map projection.val) (U := whole) marker

private theorem leftEquation :
    timesSix.val.app (op leftOpen) leftSource =
      timesFour.val.app (op leftOpen) leftRestriction := by
  funext point
  have hpoint : point.val = false := point.property
  have hvalue : leftRestriction point = 3 := by
    change (if point.val then (1 : ℤ) else 3) = 3
    simp [hpoint]
  calc
    _ = (12 : ℤ) := rfl
    _ = _ := congrArg (fun n : ℤ ↦ n + n + (n + n)) hvalue.symm

private theorem leftLift : ∃ pair : (pullback timesSix timesFour).val.obj (op leftOpen),
    (pullback.fst timesSix timesFour).val.app (op leftOpen) pair = leftSource ∧
    projection.val.app (op leftOpen) pair = leftRestriction := by
  let ev : SheafOfModules.{0} R ⥤ Type :=
    SheafOfModules.evaluation R (op leftOpen) ⋙ CategoryTheory.forget _
  have square := ev.map_isPullback (IsPullback.of_hasPullback timesSix timesFour)
  exact Types.exists_of_isPullback square leftSource leftRestriction leftEquation

/-- On the first singleton the two native projections read two and three; the base-change
map sends the second projection to twelve. -/
example : ∃ pair : (pullback timesSix timesFour).val.obj (op leftOpen),
    (pullback.fst timesSix timesFour).val.app (op leftOpen) pair leftPoint = 2 ∧
    projection.val.app (op leftOpen) pair leftPoint = 3 ∧
    timesFour.val.app (op leftOpen) (projection.val.app (op leftOpen) pair) leftPoint = 12 := by
  obtain ⟨pair, first, second⟩ := leftLift
  refine ⟨pair, ?_, ?_, ?_⟩
  · exact congrArg (fun s : line.val.obj (op leftOpen) ↦ s leftPoint) first
  · exact congrArg (fun s : line.val.obj (op leftOpen) ↦ s leftPoint) second
  · exact congrArg (fun s : line.val.obj (op leftOpen) ↦
      timesFour.val.app (op leftOpen) s leftPoint) second

private theorem noLiftAcrossTrue {U : Opens space} (i : U ⟶ whole)
    (hpoint : (true : space) ∈ U) : ¬ pullbackSieve i := by
  rintro ⟨pair, liftEquation⟩
  change projection.val.app (op U) pair = line.val.map i.op marker at liftEquation
  let point : U := ⟨true, hpoint⟩
  have h := congrArg (fun k : pullback timesSix timesFour ⟶ line ↦ k.val.app (op U) pair point)
    (pullback.condition (f := timesSix) (g := timesFour))
  have hsecond := congrArg (fun s : line.val.obj (op U) ↦ timesFour.val.app (op U) s point)
    liftEquation
  change _ = timesFour.val.app (op U) (projection.val.app (op U) pair) point at h
  have hvalue := h.trans hsecond
  let n : ℤ := (pullback.fst timesSix timesFour).val.app (op U) pair point
  change n + n + (n + n) + (n + n) = 4 at hvalue
  omega

/-- The image sieve after applying the base-change map contains the first inclusion, not the
second. Without applying that map even the first inclusion has no source witness. -/
example :
    (Presheaf.imageSieve (asPresheaf.map timesSix.val) (U := whole)
      (timesFour.val.app (op whole) marker)) leftIn ∧
    ¬ (Presheaf.imageSieve (asPresheaf.map timesSix.val) (U := whole)
      (timesFour.val.app (op whole) marker)) rightIn ∧
    ¬ (Presheaf.imageSieve (asPresheaf.map timesSix.val) (U := whole) marker) leftIn := by
  rw [← SheafOfModules.imageSieve_pullback_snd timesSix timesFour whole marker]
  obtain ⟨pair, _, second⟩ := leftLift
  refine ⟨⟨pair, second⟩, noLiftAcrossTrue rightIn rfl, ?_⟩
  rintro ⟨lift, hlift⟩
  change timesSix.val.app (op leftOpen) lift = leftRestriction at hlift
  have h := congrArg (fun s : line.val.obj (op leftOpen) ↦ s leftPoint) hlift
  let n : ℤ := lift leftPoint
  change n + n + (n + n) + (n + n) = 3 at h
  omega

/-- On the first singleton the section belongs to the image of the native projection. -/
example : ∃! t : (image projection).val.obj (op leftOpen),
    (image.ι projection).val.app (op leftOpen) t = leftRestriction := by
  apply (ModuleObj.existsUnique_pullbackImageSection_iff site integerSheaf timesSix timesFour
    leftOpen leftRestriction).2
  apply site.covering_of_eq_top
  apply Sieve.id_mem_iff_eq_top.mp
  refine ⟨leftSource, ?_⟩
  change timesSix.val.app (op leftOpen) leftSource = line.val.map (𝟙 leftOpen).op
    (timesFour.val.app (op leftOpen) leftRestriction)
  exact leftEquation

/-- Any covering sieve on the whole space must contain some arrow through the second point,
where the comparison equation would force a multiple of six to equal four. -/
example : ¬ ∃! t : (image projection).val.obj (op whole),
    (image.ι projection).val.app (op whole) t = marker := by
  rw [ModuleObj.existsUnique_pullbackImageSection_iff site integerSheaf timesSix timesFour]
  rw [← SheafOfModules.imageSieve_pullback_snd timesSix timesFour whole marker]
  intro hcover
  obtain ⟨U, i, hi, hpoint⟩ :=
    (Opens.mem_grothendieckTopology space).mp hcover true (Set.mem_univ _)
  exact noLiftAcrossTrue i hpoint hi

end InternalModuleImagePullbackTests
