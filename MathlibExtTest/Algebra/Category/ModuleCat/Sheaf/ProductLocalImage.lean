/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Algebra.Category.ModuleCat.Sheaf.ProductLocalImage
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
Four cells and a common point form a space whose nonempty opens contain the common
point. A diagonal sheaf-module map sends one integer at the common point to that
integer at each cell in an open. The two sections depend on row and column separately;
the row and column covers refine to the four one-cell opens.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace ProductLocalImageTest

private abbrev Cell := Bool × Bool
private inductive Point
  | center
  | cell : Cell → Point

open Point

private instance : TopologicalSpace Point where
  IsOpen := fun s ↦ ∀ ⦃p : Point⦄, p ∈ s → center ∈ s
  isOpen_univ := fun _ _ ↦ Set.mem_univ center
  isOpen_inter := fun _ _ hs ht _ hp ↦ ⟨hs hp.1, ht hp.2⟩
  isOpen_sUnion := fun _ hs _ hp ↦ by
    obtain ⟨s, hfamily, hmem⟩ := Set.mem_sUnion.mp hp
    exact Set.mem_sUnion.mpr ⟨s, hfamily, hs s hfamily hmem⟩

private abbrev space : TopCat := TopCat.of Point
private abbrev site := Opens.grothendieckTopology space
private abbrev whole : Opens space := ⊤

private def key (axis : Bool) (q : Cell) : Bool := if axis then q.2 else q.1

private def block (axis side : Bool) : Opens space :=
  ⟨{p | match p with | center => True | cell q => key axis q = side}, fun _ _ ↦ trivial⟩

private def spot (q : Cell) : Opens space :=
  ⟨{p | match p with | center => True | cell t => t = q}, fun _ _ ↦ trivial⟩

private def intoBlock (axis side : Bool) : block axis side ⟶ whole := homOfLE le_top
private def intoSpot (q : Cell) : spot q ⟶ whole := homOfLE le_top

private theorem commonPoint (W : Opens space) {p : space} (hp : p ∈ W) : (center : space) ∈ W :=
  (show ∀ ⦃q : Point⦄, q ∈ W.carrier → center ∈ W.carrier from W.is_open') hp

private def tip : TopCat := @TopCat.of PUnit ⊥
private local instance : TopologicalSpace Cell := ⊥
private def cells : TopCat := TopCat.of Cell
private def tipMap : tip ⟶ space := TopCat.ofHom ⟨fun _ : tip ↦ (center : space), continuous_const⟩
private def cellsMap : cells ⟶ space :=
  TopCat.ofHom ⟨fun q : cells ↦ (cell q : space), continuous_bot⟩

private def integerSheaf (X : TopCat) : X.Sheaf RingCat.{0} where
  obj :=
    { obj := fun U ↦ RingCat.of (U.unop → ℤ)
      map := fun {U V} i ↦ RingCat.ofHom (RingHom.pi fun p : V.unop ↦
        Pi.evalRingHom (fun _ : U.unop ↦ ℤ) ⟨p.1, i.unop.le p.2⟩)
      map_id := by intro U; ext s p; rfl
      map_comp := by intro U V W i j; ext s p; rfl }
  property := (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget RingCat)).mpr
    (TopCat.Presheaf.toType_isSheaf X ℤ)

private abbrev R := (TopCat.Sheaf.pushforward RingCat tipMap).obj (integerSheaf tip)
private abbrev T := integerSheaf cells
private abbrev TipOver (W : Opens space) := (Opens.map tipMap).obj W
private abbrev CellsOver (W : Opens space) := (Opens.map cellsMap).obj W

private local instance :
    (Opens.map cellsMap).IsContinuous site (Opens.grothendieckTopology cells) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreserving_opens_map cellsMap) (coverPreserving_opens_map cellsMap)

private def diagonal : R ⟶ ((Opens.map cellsMap).sheafPushforwardContinuous RingCat
    site (Opens.grothendieckTopology cells)).obj T where
  hom :=
    { app := fun W ↦ RingCat.ofHom (RingHom.pi fun q : CellsOver W.unop ↦
        Pi.evalRingHom (fun _ : TipOver W.unop ↦ ℤ)
          ⟨PUnit.unit, commonPoint W.unop q.2⟩)
      naturality := by intro U V i; exact RingCat.hom_ext (RingHom.ext fun _ ↦ rfl) }

private abbrev source := SheafOfModules.unit R
private abbrev target : SheafOfModules.{0} R :=
  (SheafOfModules.pushforward diagonal).obj (SheafOfModules.unit T)
private abbrev f : source ⟶ target := SheafOfModules.unitToPushforwardObjUnit diagonal
private abbrev M (_ : Bool) := source
private abbrev N (_ : Bool) := target
private abbrev maps (axis : Bool) : M axis ⟶ N axis := f

private def value (axis : Bool) (q : Cell) : ℤ :=
  if axis then (if q.2 then 8 else 7) else (if q.1 then 3 else 2)

private def component (axis : Bool) : target.val.obj (op whole) :=
  fun q : CellsOver whole ↦ value axis q.val

private def pair : (∏ᶜ N).val.obj (op whole) :=
  (SheafOfModules.productSectionsIso R N (op whole)).inv component

private theorem pair_projection (axis : Bool) :
    (Limits.Pi.π N axis).val.app (op whole) pair = component axis := by
  rw [← SheafOfModules.productSectionsIso_hom_apply, pair, Iso.inv_hom_id_apply]

private abbrev image (axis : Bool) := Presheaf.imageSieve
  ((PresheafOfModules.toPresheaf R.obj).map f.val) (U := whole) (component axis)

private theorem block_in_image (axis side : Bool) : image axis (intoBlock axis side) := by
  refine ⟨fun _ : TipOver (block axis side) ↦ value axis (side, side), ?_⟩
  funext q
  have h : key axis q.val = side := q.property
  change value axis (side, side) = value axis q.val
  cases axis <;> simp [key] at h <;> simp [value, h]

private theorem spot_in_image (axis : Bool) (q : Cell) : image axis (intoSpot q) := by
  refine ⟨fun _ : TipOver (spot q) ↦ value axis q, ?_⟩
  funext t
  have h : t.val = q := t.property
  change value axis q = value axis t.val
  rw [h]

private theorem image_covering (axis : Bool) : image axis ∈ site whole := by
  apply (Opens.mem_grothendieckTopology space).mpr
  intro p _
  cases p with
  | center => exact ⟨block axis false, intoBlock axis false, block_in_image axis false, trivial⟩
  | cell q =>
    exact ⟨block axis (key axis q), intoBlock axis (key axis q),
      block_in_image axis (key axis q), rfl⟩

private abbrev jointImage := Presheaf.imageSieve
  ((PresheafOfModules.toPresheaf R.obj).map (Limits.Pi.map maps).val) (U := whole) pair

private theorem spot_membership (q : Cell) (axis : Bool) :
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf R.obj).map (maps axis).val)
      (U := whole) ((Limits.Pi.π N axis).val.app (op whole) pair) (intoSpot q) := by
  rw [pair_projection]
  exact spot_in_image axis q

-- Each one-cell open is proper, and the common refinement of the two block covers covers.
example (q : Cell) : ¬ whole ≤ spot q := by
  rcases q with ⟨row, col⟩
  intro h
  have he := h (show (cell (!row, col) : space) ∈ whole from Set.mem_univ _)
  change (!row, col) = (row, col) at he
  have hz := congrArg Prod.fst he
  cases row <;> contradiction

example (q : Cell) : spot q = block false q.1 ⊓ block true q.2 := by
  ext p
  cases p with
  | center => change True ↔ True ∧ True; simp
  | cell t =>
    change t = q ↔ t.1 = q.1 ∧ t.2 = q.2
    exact ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h ↦ Prod.ext h.1 h.2⟩

example : jointImage ∈ site whole := by
  apply (SheafOfModules.imageSieve_product_covering_iff R maps pair).2
  intro axis
  rw [pair_projection]
  exact image_covering axis

example : (⨅ axis, image axis) ∈ site whole := by
  apply (Opens.mem_grothendieckTopology space).mpr
  have h (q : Cell) : (⨅ axis, image axis) (intoSpot q) := by
    change sInf (Set.range image) (intoSpot q)
    apply (Sieve.sInf_apply (intoSpot q)).2
    rintro _ ⟨axis, rfl⟩
    exact spot_in_image axis q
  intro p _
  cases p with
  | center => exact ⟨spot (false, false), intoSpot _, h _, trivial⟩
  | cell q => exact ⟨spot q, intoSpot _, h _, rfl⟩

private abbrev q₀ : Cell := (true, false)
private abbrev V := spot q₀
private abbrev a := intoSpot q₀
private def witness : (∏ᶜ M).val.obj (op V) :=
  SheafOfModules.productLocalPreimage R maps pair a (spot_membership q₀)

example : (Limits.Pi.map maps).val.app (op V) witness = (∏ᶜ N).val.map a.op pair :=
  SheafOfModules.app_productLocalPreimage R maps pair a (spot_membership q₀)

private theorem native_projection (F : Bool → SheafOfModules.{0} R) (U : (Opens space)ᵒᵖ)
    (s : (∏ᶜ F).val.obj U) (j : Bool) :
    (SheafOfModules.productSectionsIso R F U).hom s j = (Limits.Pi.π F j).val.app U s := by
  let ev : SheafOfModules.{0} R ⥤ Type :=
    SheafOfModules.evaluation R U ⋙ CategoryTheory.forget _
  change (Types.productIso _).hom ((PreservesProduct.iso ev F).hom s) j = _
  rw [Types.productIso_hom_comp_eval_apply, PreservesProduct.iso_hom]
  exact ConcreteCategory.congr_hom (piComparison_comp_π ev F j) s

private theorem pair_projection_native (axis : Bool) :
    (Limits.Pi.π N axis).val.app (op whole) pair = component axis := by
  rw [← native_projection, pair, Iso.inv_hom_id_apply]

private theorem witness_value (axis : Bool) :
    ((Limits.Pi.π M axis).val.app (op V) witness) ⟨PUnit.unit, trivial⟩ = value axis q₀ := by
  let e := SheafOfModules.productSectionsIso R M (op V)
  let chosen : ∀ j, ↥((M j).val.obj (op V)) := fun j ↦ (spot_membership q₀ j).choose
  have hcoords : e.hom witness axis = chosen axis :=
    congrFun (e.toEquiv.apply_symm_apply chosen) axis
  have hproj := (native_projection M (op V) witness axis).symm.trans hcoords
  have h : f.val.app (op V) (chosen axis) =
      target.val.map a.op ((Limits.Pi.π N axis).val.app (op whole) pair) :=
    (spot_membership q₀ axis).choose_spec
  rw [pair_projection_native] at h
  rw [hproj]
  exact congrArg (fun t : target.val.obj (op V) ↦ t ⟨q₀, rfl⟩) h

example : ((Limits.Pi.π M false).val.app (op V) witness) ⟨PUnit.unit, trivial⟩ = 3 ∧
    ((Limits.Pi.π M true).val.app (op V) witness) ⟨PUnit.unit, trivial⟩ = 7 :=
  ⟨witness_value false, witness_value true⟩

private theorem column_excludes_row : ¬ image true (intoBlock false false) := by
  rintro ⟨t, ht⟩
  have h₀ := congrArg (fun z : target.val.obj (op (block false false)) ↦
    z ⟨(false, false), rfl⟩) ht
  have h₁ := congrArg (fun z : target.val.obj (op (block false false)) ↦
    z ⟨(false, true), rfl⟩) ht
  exact (by decide : (7 : ℤ) ≠ 8) (h₀.symm.trans h₁)

example : image false (intoBlock false false) ∧ ¬ jointImage (intoBlock false false) := by
  refine ⟨block_in_image false false, ?_⟩
  intro h
  have comparison : jointImage = ⨅ j, Presheaf.imageSieve
      ((PresheafOfModules.toPresheaf R.obj).map (maps j).val) (U := whole)
      ((Limits.Pi.π N j).val.app (op whole) pair) :=
    SheafOfModules.imageSieve_product R maps pair
  rw [comparison] at h
  change sInf (Set.range fun j ↦ Presheaf.imageSieve
    ((PresheafOfModules.toPresheaf R.obj).map (maps j).val) (U := whole)
    ((Limits.Pi.π N j).val.app (op whole) pair)) (intoBlock false false) at h
  have ht := (Sieve.sInf_apply (intoBlock false false)).1 h _ (Set.mem_range_self true)
  rw [pair_projection] at ht
  exact column_excludes_row ht

-- Project an alleged joint witness through the native product map, without the sieve comparison.
example : ¬ jointImage (intoBlock false false) := by
  let W := block false false
  let g := intoBlock false false
  rintro ⟨t, ht⟩
  have h : (Limits.Pi.map maps).val.app (op W) t = (∏ᶜ N).val.map g.op pair := ht
  have hp := congrArg (fun z : (∏ᶜ N).val.obj (op W) ↦
    (Limits.Pi.π N true).val.app (op W) z) h
  have hm := congrArg (fun v : (∏ᶜ M) ⟶ N true ↦ v.val.app (op W) t)
    (Limits.Pi.map_π maps true)
  have hn := PresheafOfModules.naturality_apply (Limits.Pi.π N true).val g.op pair
  have hr := congrArg (fun z : target.val.obj (op whole) ↦ target.val.map g.op z)
    (pair_projection_native true)
  apply column_excludes_row
  exact ⟨(Limits.Pi.π M true).val.app (op W) t, hm.symm.trans (hp.trans (hn.trans hr))⟩

end ProductLocalImageTest
