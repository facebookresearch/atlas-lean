/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.RelativeCellComplex.OriginalSubcomplexMaps
public import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCofibrations
public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated.Colimits
public import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-!
# Extending a compatible family of original cellular subcomplexes

Fill the missing original I cells against the given lifting-class map, preserving
all prescribed original boundary maps. The original successor pushouts and limit
cocones assemble the lift and show that each original subcomplex inclusion is a
cofibration with its original regular-mono presentation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite
open CategoryTheory.SmallObject

namespace HomotopicalAlgebra.EffectiveCellularSubcomplexExtension

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)

/-- The exact attaching-domain map of the original occurrence. -/
def boundary (j : O) (hj : ¬ IsMax j) (k : (c.attachCells j hj).ι) :
    ((c.attachCells j hj).π k).1.left ⟶ c.F.obj j :=
  (c.attachCells j hj).cofan₁.inj k ≫ (c.attachCells j hj).g₁

/-- The actual original attaching square on each cell occurrence. -/
theorem boundary_cell (j : O) (hj : ¬ IsMax j) (k : (c.attachCells j hj).ι) :
    boundary d c j hj k ≫ c.F.map (homOfLE (Order.le_succ j)) =
      d.I.homFamily ((c.attachCells j hj).π k) ≫ (c.attachCells j hj).cell k := by
  dsimp only [boundary, AttachCells.cell]
  rw [Category.assoc, (c.attachCells j hj).isPushout.w,
    ← Category.assoc, (c.attachCells j hj).hm]
  exact Category.assoc _ _ _

/-- Every original successor is an actual original cofibration. -/
theorem originalSuccessorCofibration (j : O) (hj : ¬ IsMax j) :
    cofibrations C (c.F.map (homOfLE (Order.le_succ j))) := by
  rw [← trivialFibrations_llp, ← d.I_rlp]
  exact d.I.transfiniteCompositions_pushouts_coproducts_le_llp_rlp _
    (SmallObject.attachCells_mem_relativeCellMaps d.I (c.attachCells j hj))

variable (h : EffectiveCofibrations C)

include h in
/-- Original cellularity proves monicity of the actual original successor. -/
theorem originalSuccessorMono (j : O) (hj : ¬ IsMax j) :
    Mono (c.F.map (homOfLE (Order.le_succ j))) :=
  h.mono_of_cofibration _ (originalSuccessorCofibration d c j hj)

/-- Equality of original generator labels retains the whole original arrow. -/
theorem generatorTransport (p q : d.I.toSet) (e : p = q) :
    d.I.homFamily p ≫ eqToHom (congrArg (fun a : d.I.toSet => a.1.right) e) =
      eqToHom (congrArg (fun a : d.I.toSet => a.1.left) e) ≫ d.I.homFamily q := by
  cases e
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include h in
/-- The original domain comparison is derived from its selected codomain square. -/
theorem subcomplexBoundary (t : CellularSubcomplex c) (j : O) (hj : ¬ IsMax j)
    (a : (t.complex.attachCells j hj).ι) :
    boundary d t.complex j hj a ≫ t.comparison.app j =
      eqToHom (congrArg (fun p : d.I.toSet => p.1.left) (t.label_eq j hj a)) ≫
        boundary d c j hj (t.cellIndex j hj a) := by
  let _ : Mono (c.F.map (homOfLE (Order.le_succ j))) := originalSuccessorMono d c h j hj
  apply (cancel_mono (c.F.map (homOfLE (Order.le_succ j)))).1
  calc
    (boundary d t.complex j hj a ≫ t.comparison.app j) ≫
        c.F.map (homOfLE (Order.le_succ j)) =
      boundary d t.complex j hj a ≫
        (t.complex.F.map (homOfLE (Order.le_succ j)) ≫ t.comparison.app (Order.succ j)) := by
          rw [Category.assoc, ← t.comparison.naturality]
    _ = (d.I.homFamily ((t.complex.attachCells j hj).π a) ≫
        (t.complex.attachCells j hj).cell a) ≫ t.comparison.app (Order.succ j) := by
          rw [← Category.assoc, boundary_cell]
    _ = d.I.homFamily ((t.complex.attachCells j hj).π a) ≫
        (eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (t.label_eq j hj a)) ≫
          (c.attachCells j hj).cell (t.cellIndex j hj a)) := by
          rw [Category.assoc, t.cell_eq]
    _ = (eqToHom (congrArg (fun p : d.I.toSet => p.1.left) (t.label_eq j hj a)) ≫
        d.I.homFamily ((c.attachCells j hj).π (t.cellIndex j hj a))) ≫
          (c.attachCells j hj).cell (t.cellIndex j hj a) := by
          rw [← Category.assoc, generatorTransport d _ _ (t.label_eq j hj a)]
    _ = (eqToHom (congrArg (fun p : d.I.toSet => p.1.left) (t.label_eq j hj a)) ≫
        boundary d c j hj (t.cellIndex j hj a)) ≫
          c.F.map (homOfLE (Order.le_succ j)) := by
          rw [Category.assoc, ← boundary_cell d c j hj (t.cellIndex j hj a), ← Category.assoc]

section OriginalFamily

variable {T : Type w} (t : T → CellularSubcomplex c) {E B : C}
  (α : ∀ i : T, (t i).endpoint ⟶ E)

/-- A family's prescribed cell map is transported to its same original generating codomain. -/
def familyCellImage (j : O) (hj : ¬ IsMax j) (i : T)
    (a : ((t i).complex.attachCells j hj).ι) :
    ((c.attachCells j hj).π ((t i).cellIndex j hj a)).1.right ⟶ E :=
  eqToHom (congrArg (fun p : d.I.toSet => p.1.right) ((t i).label_eq j hj a).symm) ≫
    ((t i).complex.attachCells j hj).cell a ≫ (t i).complex.incl.app (Order.succ j) ≫ α i

/-- Shared original occurrences receive the same actual prescribed map. -/
def FamilyCellCompatible : Prop :=
  ∀ (j : O) (hj : ¬ IsMax j) (i i' : T)
    (a : ((t i).complex.attachCells j hj).ι) (b : ((t i').complex.attachCells j hj).ι)
    (e : (t i).cellIndex j hj a = (t i').cellIndex j hj b),
    familyCellImage d c t α j hj i a =
      eqToHom (congrArg (fun k => ((c.attachCells j hj).π k).1.right) e) ≫
        familyCellImage d c t α j hj i' b

/-- Selection means an actual occurrence belongs to at least one original subcomplex. -/
def Selected (j : O) (hj : ¬ IsMax j) (k : (c.attachCells j hj).ι) : Prop :=
  ∃ (i : T) (a : ((t i).complex.attachCells j hj).ι), (t i).cellIndex j hj a = k

/-- An actual selected occurrence keeps its original codomain and a prescribed family map. -/
def selectedCellImage (j : O) (hj : ¬ IsMax j) (k : (c.attachCells j hj).ι)
    (hk : Selected d c t j hj k) : ((c.attachCells j hj).π k).1.right ⟶ E :=
  eqToHom (congrArg (fun a => ((c.attachCells j hj).π a).1.right)
    hk.choose_spec.choose_spec.symm) ≫
      familyCellImage d c t α j hj hk.choose hk.choose_spec.choose

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility makes the chosen map agree with every selected original witness. -/
theorem selectedCellImage_eq (hcells : FamilyCellCompatible d c t α)
    (j : O) (hj : ¬ IsMax j) (k : (c.attachCells j hj).ι)
    (hk : Selected d c t j hj k) (i : T) (a : ((t i).complex.attachCells j hj).ι)
    (e : (t i).cellIndex j hj a = k) :
    eqToHom (congrArg (fun a => ((c.attachCells j hj).π a).1.right) e) ≫
      selectedCellImage d c t α j hj k hk = familyCellImage d c t α j hj i a := by
  dsimp only [selectedCellImage]
  rw [← Category.assoc, eqToHom_trans]
  exact (hcells j hj i hk.choose a hk.choose_spec.choose
    (e.trans hk.choose_spec.choose_spec.symm)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include h in
/-- The prescribed selected map has the correct original attaching boundary at an extended stage. -/
theorem familyCellImage_boundary (j : O) (hj : ¬ IsMax j) (m : c.F.obj j ⟶ E)
    (hext : ∀ i : T, (t i).comparison.app j ≫ m = (t i).complex.incl.app j ≫ α i)
    (i : T) (a : ((t i).complex.attachCells j hj).ι) :
    d.I.homFamily ((c.attachCells j hj).π ((t i).cellIndex j hj a)) ≫
      familyCellImage d c t α j hj i a =
        boundary d c j hj ((t i).cellIndex j hj a) ≫ m := by
  let e := (t i).label_eq j hj a
  let L := eqToHom (congrArg (fun p : d.I.toSet => p.1.left) e)
  let Li := eqToHom (congrArg (fun p : d.I.toSet => p.1.left) e.symm)
  let Ri := eqToHom (congrArg (fun p : d.I.toSet => p.1.right) e.symm)
  change d.I.homFamily ((c.attachCells j hj).π ((t i).cellIndex j hj a)) ≫
    (Ri ≫ ((t i).complex.attachCells j hj).cell a ≫
      (t i).complex.incl.app (Order.succ j) ≫ α i) = _
  calc
    _ = (Li ≫ d.I.homFamily (((t i).complex.attachCells j hj).π a)) ≫
        (((t i).complex.attachCells j hj).cell a ≫
          (t i).complex.incl.app (Order.succ j) ≫ α i) := by
            rw [← Category.assoc, generatorTransport d _ _ e.symm]
    _ = Li ≫ ((d.I.homFamily (((t i).complex.attachCells j hj).π a) ≫
        ((t i).complex.attachCells j hj).cell a) ≫
          (t i).complex.incl.app (Order.succ j) ≫ α i) := by simp only [Category.assoc]
    _ = Li ≫ ((boundary d (t i).complex j hj a ≫
        (t i).complex.F.map (homOfLE (Order.le_succ j))) ≫
          (t i).complex.incl.app (Order.succ j) ≫ α i) := by
            rw [← boundary_cell d (t i).complex j hj a]
    _ = Li ≫ (boundary d (t i).complex j hj a ≫ (t i).complex.incl.app j ≫ α i) := by
      simp only [Category.assoc]
      rw [← Category.assoc ((t i).complex.F.map (homOfLE (Order.le_succ j)))
        ((t i).complex.incl.app (Order.succ j)) (α i),
        (Cocone.mk (t i).endpoint (t i).complex.incl).w]
    _ = Li ≫ ((boundary d (t i).complex j hj a ≫ (t i).comparison.app j) ≫ m) := by
      rw [Category.assoc, hext i]
    _ = Li ≫ ((L ≫ boundary d c j hj ((t i).cellIndex j hj a)) ≫ m) := by
      rw [subcomplexBoundary d c h (t i) j hj a]
    _ = boundary d c j hj ((t i).cellIndex j hj a) ≫ m := by
      dsimp only [Li, L]
      rw [← Category.assoc, ← Category.assoc, eqToHom_trans]
      simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every prescribed original cell map retains its actual square against the given right map. -/
theorem familyCellImage_right (q : E ⟶ B) (β : Y ⟶ B)
    (hα : ∀ i : T, α i ≫ q = (t i).inclusion ≫ β)
    (j : O) (hj : ¬ IsMax j) (i : T) (a : ((t i).complex.attachCells j hj).ι) :
    familyCellImage d c t α j hj i a ≫ q =
      (c.attachCells j hj).cell ((t i).cellIndex j hj a) ≫ c.incl.app (Order.succ j) ≫ β := by
  dsimp only [familyCellImage]
  simp only [Category.assoc]
  rw [hα i, ← Category.assoc ((t i).complex.incl.app (Order.succ j)),
    (t i).comparison_endpoint]
  simp only [Category.assoc]
  rw [← Category.assoc (((t i).complex.attachCells j hj).cell a)
    ((t i).comparison.app (Order.succ j)) (c.incl.app (Order.succ j) ≫ β), (t i).cell_eq]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include h in
/-- The chosen selected-cell map satisfies the exact current stage boundary. -/
theorem selectedCellImage_boundary (hcells : FamilyCellCompatible d c t α)
    (j : O) (hj : ¬ IsMax j) (k : (c.attachCells j hj).ι) (hk : Selected d c t j hj k)
    (m : c.F.obj j ⟶ E)
    (hext : ∀ i : T, (t i).comparison.app j ≫ m = (t i).complex.incl.app j ≫ α i) :
    d.I.homFamily ((c.attachCells j hj).π k) ≫ selectedCellImage d c t α j hj k hk =
      boundary d c j hj k ≫ m := by
  have hw := hk
  obtain ⟨i, a, e⟩ := hw
  subst k
  have hm := selectedCellImage_eq d c t α hcells j hj _ hk i a rfl
  simp only [eqToHom_refl, Category.id_comp] at hm
  rw [hm]
  exact familyCellImage_boundary d c h t α j hj m hext i a

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen selected-cell map keeps its exact original square against the right map. -/
theorem selectedCellImage_right (hcells : FamilyCellCompatible d c t α)
    (q : E ⟶ B) (β : Y ⟶ B) (hα : ∀ i : T, α i ≫ q = (t i).inclusion ≫ β)
    (j : O) (hj : ¬ IsMax j) (k : (c.attachCells j hj).ι) (hk : Selected d c t j hj k) :
    selectedCellImage d c t α j hj k hk ≫ q =
      (c.attachCells j hj).cell k ≫ c.incl.app (Order.succ j) ≫ β := by
  have hw := hk
  obtain ⟨i, a, e⟩ := hw
  subst k
  have hm := selectedCellImage_eq d c t α hcells j hj _ hk i a rfl
  simp only [eqToHom_refl, Category.id_comp] at hm
  rw [hm]
  exact familyCellImage_right d c t α q β hα j hj i a

variable (q : E ⟶ B) (r : X ⟶ E) (β : Y ⟶ B)

/-- A stage lift retains every prescribed original subcomplex-stage map. -/
@[ext]
structure StageState (j : O) extends
    HasLiftingProperty.transfiniteComposition.SqStruct (Cocone.mk Y c.incl) q
      (c.isoBot.hom ≫ r) β j where
  subcomplex (i : T) : (t i).comparison.app j ≫ f' = (t i).complex.incl.app j ≫ α i

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction preserves every actual smaller original subcomplex equation. -/
def stageMap {j j' : O} (s : StageState d c t α q r β j) (u : j' ⟶ j) :
    StageState d c t α q r β j' where
  __ := s.toSqStruct.map u
  subcomplex i := by
    dsimp
    rw [← Category.assoc, ← (t i).comparison.naturality, Category.assoc,
      s.subcomplex i, ← Category.assoc, (Cocone.mk (t i).endpoint (t i).complex.incl).w]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The original constrained lift states form an actual inverse system on the unchanged order. -/
def stageFunctor : Oᵒᵖ ⥤ Type _ where
  obj j := StageState d c t α q r β j.unop
  map u := ↾fun s => stageMap d c t α q r β s u.unop
  map_id j := by
    apply ConcreteCategory.hom_ext
    intro s
    ext
    change c.F.map (𝟙 j.unop) ≫ s.f' = s.f'
    rw [c.F.map_id, Category.id_comp]
  map_comp u v := by
    apply ConcreteCategory.hom_ext
    intro s
    ext
    change c.F.map (v.unop ≫ u.unop) ≫ s.f' =
      c.F.map v.unop ≫ (c.F.map u.unop ≫ s.f')
    rw [c.F.map_comp, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An unprescribed original cell has its actual square against the given right map. -/
theorem missingCellSquare (j : O) (hj : ¬ IsMax j) (s : StageState d c t α q r β j)
    (k : (c.attachCells j hj).ι) :
    CommSq (boundary d c j hj k ≫ s.f') (d.I.homFamily ((c.attachCells j hj).π k)) q
      ((c.attachCells j hj).cell k ≫ c.incl.app (Order.succ j) ≫ β) where
  w := by
    rw [Category.assoc, s.w₂]
    change boundary d c j hj k ≫ (c.incl.app j ≫ β) =
      d.I.homFamily ((c.attachCells j hj).π k) ≫
        ((c.attachCells j hj).cell k ≫ c.incl.app (Order.succ j) ≫ β)
    calc
      _ = boundary d c j hj k ≫
          (c.F.map (homOfLE (Order.le_succ j)) ≫ c.incl.app (Order.succ j)) ≫ β := by
            rw [(Cocone.mk Y c.incl).w]
      _ = d.I.homFamily ((c.attachCells j hj).π k) ≫
          ((c.attachCells j hj).cell k ≫ c.incl.app (Order.succ j) ≫ β) := by
            simpa only [Category.assoc] using congrArg
              (fun z => z ≫ c.incl.app (Order.succ j) ≫ β) (boundary_cell d c j hj k)

/-- Selected original cells use their prescribed map; every missing I cell uses its
original lift. -/
def completionCellImage (hq : d.I.rlp q) (j : O) (hj : ¬ IsMax j)
    (s : StageState d c t α q r β j) (k : (c.attachCells j hj).ι) :
    ((c.attachCells j hj).π k).1.right ⟶ E := by
  classical
  exact if hk : Selected d c t j hj k then selectedCellImage d c t α j hj k hk else
    let _ : HasLiftingProperty (d.I.homFamily ((c.attachCells j hj).π k)) q :=
      hq _ ((c.attachCells j hj).π k).2
    (missingCellSquare d c t α q r β j hj s k).lift

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include h in
/-- The completed occurrence map has the actual original attaching boundary. -/
theorem completionCellImage_boundary (hq : d.I.rlp q)
    (hcells : FamilyCellCompatible d c t α) (j : O) (hj : ¬ IsMax j)
    (s : StageState d c t α q r β j) (k : (c.attachCells j hj).ι) :
    d.I.homFamily ((c.attachCells j hj).π k) ≫ completionCellImage d c t α q r β hq j hj s k =
      boundary d c j hj k ≫ s.f' := by
  classical
  dsimp only [completionCellImage]
  split_ifs with hk
  · exact selectedCellImage_boundary d c h t α hcells j hj k hk s.f' s.subcomplex
  · let _ : HasLiftingProperty (d.I.homFamily ((c.attachCells j hj).π k)) q :=
      hq _ ((c.attachCells j hj).π k).2
    exact (missingCellSquare d c t α q r β j hj s k).fac_left

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every completed cell retains its actual original square against the right map. -/
theorem completionCellImage_right (hq : d.I.rlp q)
    (hcells : FamilyCellCompatible d c t α) (hα : ∀ i : T, α i ≫ q = (t i).inclusion ≫ β)
    (j : O) (hj : ¬ IsMax j) (s : StageState d c t α q r β j)
    (k : (c.attachCells j hj).ι) :
    completionCellImage d c t α q r β hq j hj s k ≫ q =
      (c.attachCells j hj).cell k ≫ c.incl.app (Order.succ j) ≫ β := by
  classical
  dsimp only [completionCellImage]
  split_ifs with hk
  · exact selectedCellImage_right d c t α hcells q β hα j hj k hk
  · let _ : HasLiftingProperty (d.I.homFamily ((c.attachCells j hj).π k)) q :=
      hq _ ((c.attachCells j hj).π k).2
    exact (missingCellSquare d c t α q r β j hj s k).fac_right

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every prescribed family cell remains its exact selected map after completion. -/
theorem completionCellImage_family (hq : d.I.rlp q)
    (hcells : FamilyCellCompatible d c t α) (j : O) (hj : ¬ IsMax j)
    (s : StageState d c t α q r β j) (i : T) (a : ((t i).complex.attachCells j hj).ι) :
    eqToHom (congrArg (fun p : d.I.toSet => p.1.right) ((t i).label_eq j hj a)) ≫
      completionCellImage d c t α q r β hq j hj s ((t i).cellIndex j hj a) =
        ((t i).complex.attachCells j hj).cell a ≫ (t i).complex.incl.app (Order.succ j) ≫ α i := by
  classical
  have hk : Selected d c t j hj ((t i).cellIndex j hj a) := ⟨i, a, rfl⟩
  have hm := selectedCellImage_eq d c t α hcells j hj _ hk i a rfl
  simp only [eqToHom_refl, Category.id_comp] at hm
  dsimp only [completionCellImage]
  rw [dite_eq_left hk, hm]
  dsimp only [familyCellImage]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- The original target cofan combines all actual completed occurrence maps. -/
def completionCofanMap (hq : d.I.rlp q) (j : O) (hj : ¬ IsMax j)
    (s : StageState d c t α q r β j) : (c.attachCells j hj).cofan₂.pt ⟶ E :=
  (c.attachCells j hj).isColimit₂.desc
    (Cofan.mk E (fun k => completionCellImage d c t α q r β hq j hj s k))

/-- Each original cofan injection retains its own actual completed occurrence map. -/
theorem completionCofanMap_inj (hq : d.I.rlp q) (j : O) (hj : ¬ IsMax j)
    (s : StageState d c t α q r β j) (k : (c.attachCells j hj).ι) :
    (c.attachCells j hj).cofan₂.inj k ≫ completionCofanMap d c t α q r β hq j hj s =
      completionCellImage d c t α q r β hq j hj s k :=
  (c.attachCells j hj).isColimit₂.fac _ ⟨k⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include h in
/-- The actual original pushout extends the current stage using exactly these completed cells. -/
def successorLift (hq : d.I.rlp q) (hcells : FamilyCellCompatible d c t α)
    (j : O) (hj : ¬ IsMax j) (s : StageState d c t α q r β j) : c.F.obj (Order.succ j) ⟶ E := by
  refine (c.attachCells j hj).isPushout.desc s.f'
    (completionCofanMap d c t α q r β hq j hj s) ?_
  apply (c.attachCells j hj).isColimit₁.hom_ext
  intro k
  change (c.attachCells j hj).cofan₁.inj k.as ≫ ((c.attachCells j hj).g₁ ≫ s.f') =
    (c.attachCells j hj).cofan₁.inj k.as ≫
      ((c.attachCells j hj).m ≫ completionCofanMap d c t α q r β hq j hj s)
  rw [← Category.assoc, ← Category.assoc, (c.attachCells j hj).hm]
  simp only [Category.assoc]
  rw [completionCofanMap_inj]
  simpa only [boundary, Category.assoc] using
    (completionCellImage_boundary d c h t α q r β hq hcells j hj s k.as).symm

/-- The original successor map recovers the same current stage lift. -/
theorem successorLift_stage (hq : d.I.rlp q) (hcells : FamilyCellCompatible d c t α)
    (j : O) (hj : ¬ IsMax j) (s : StageState d c t α q r β j) :
    c.F.map (homOfLE (Order.le_succ j)) ≫
      successorLift d c h t α q r β hq hcells j hj s = s.f' := by
  simp only [successorLift, IsPushout.inl_desc]

/-- Every original cell injection recovers its same completed occurrence map. -/
theorem successorLift_cell (hq : d.I.rlp q) (hcells : FamilyCellCompatible d c t α)
    (j : O) (hj : ¬ IsMax j) (s : StageState d c t α q r β j) (k : (c.attachCells j hj).ι) :
    (c.attachCells j hj).cell k ≫ successorLift d c h t α q r β hq hcells j hj s =
      completionCellImage d c t α q r β hq j hj s k := by
  rw [AttachCells.cell, Category.assoc]
  simp only [successorLift, IsPushout.inr_desc]
  exact completionCofanMap_inj d c t α q r β hq j hj s k

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The original common root gives the actual initial constrained state. -/
def bottomState (hrq : r ≫ q = f ≫ β) (hroot : ∀ i : T, (t i).hom ≫ α i = r) :
    StageState d c t α q r β ⊥ where
  f' := c.isoBot.hom ≫ r
  w₁ := by
    change c.F.map (𝟙 (⊥ : O)) ≫ (c.isoBot.hom ≫ r) = c.isoBot.hom ≫ r
    rw [c.F.map_id, Category.id_comp]
  w₂ := by
    change (c.isoBot.hom ≫ r) ≫ q = c.incl.app ⊥ ≫ β
    have hfac : c.isoBot.hom ≫ f = c.incl.app ⊥ := by
      symm
      simpa only [c.isoBot.hom_inv_id_assoc] using
        congrArg (fun z => c.isoBot.hom ≫ z) c.fac
    rw [Category.assoc, hrq, ← Category.assoc, hfac]
  subcomplex i := by
    apply (cancel_epi (t i).complex.isoBot.inv).1
    change (t i).complex.isoBot.inv ≫
      ((t i).comparison.app ⊥ ≫ (c.isoBot.hom ≫ r)) =
        (t i).complex.isoBot.inv ≫ ((t i).complex.incl.app ⊥ ≫ α i)
    rw [← Category.assoc, (t i).comparison_bot, ← Category.assoc,
      c.isoBot.inv_hom_id, Category.id_comp, ← Category.assoc, (t i).complex.fac]
    exact (hroot i).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every original successor extends all prescribed subcomplex maps at that same successor. -/
def successorState (hq : d.I.rlp q) (hcells : FamilyCellCompatible d c t α)
    (hα : ∀ i : T, α i ≫ q = (t i).inclusion ≫ β)
    (j : O) (hj : ¬ IsMax j) (s : StageState d c t α q r β j) :
    StageState d c t α q r β (Order.succ j) where
  f' := successorLift d c h t α q r β hq hcells j hj s
  w₁ := by
    rw [← homOfLE_comp bot_le (Order.le_succ j), c.F.map_comp, Category.assoc,
      successorLift_stage, s.w₁]
  w₂ := by
    apply (c.attachCells j hj).hom_ext
    · rw [← Category.assoc, successorLift_stage]
      change s.f' ≫ q = c.F.map (homOfLE (Order.le_succ j)) ≫ c.incl.app (Order.succ j) ≫ β
      rw [← Category.assoc, (Cocone.mk Y c.incl).w]
      exact s.w₂
    · intro k
      rw [← Category.assoc, successorLift_cell,
        completionCellImage_right d c t α q r β hq hcells hα]
  subcomplex i := by
    apply ((t i).complex.attachCells j hj).hom_ext
    · calc
        _ = ((t i).complex.F.map (homOfLE (Order.le_succ j)) ≫
            (t i).comparison.app (Order.succ j)) ≫
              successorLift d c h t α q r β hq hcells j hj s := (Category.assoc _ _ _).symm
        _ = ((t i).comparison.app j ≫ c.F.map (homOfLE (Order.le_succ j))) ≫
              successorLift d c h t α q r β hq hcells j hj s :=
                congrArg (fun z => z ≫ successorLift d c h t α q r β hq hcells j hj s)
                  ((t i).comparison.naturality (homOfLE (Order.le_succ j)))
        _ = (t i).comparison.app j ≫ s.f' := by rw [Category.assoc, successorLift_stage]
        _ = (t i).complex.incl.app j ≫ α i := s.subcomplex i
        _ = _ := by rw [← Category.assoc, (Cocone.mk (t i).endpoint (t i).complex.incl).w]
    · intro a
      calc
        _ = (((t i).complex.attachCells j hj).cell a ≫
            (t i).comparison.app (Order.succ j)) ≫
              successorLift d c h t α q r β hq hcells j hj s := (Category.assoc _ _ _).symm
        _ = (eqToHom (congrArg (fun p : d.I.toSet => p.1.right) ((t i).label_eq j hj a)) ≫
            (c.attachCells j hj).cell ((t i).cellIndex j hj a)) ≫
              successorLift d c h t α q r β hq hcells j hj s :=
                congrArg (fun z => z ≫ successorLift d c h t α q r β hq hcells j hj s)
                  ((t i).cell_eq j hj a)
        _ = eqToHom (congrArg (fun p : d.I.toSet => p.1.right) ((t i).label_eq j hj a)) ≫
            completionCellImage d c t α q r β hq j hj s ((t i).cellIndex j hj a) := by
              rw [Category.assoc, successorLift_cell]
        _ = _ := completionCellImage_family d c t α q r β hq hcells j hj s i a

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Each actual successor state restricts to the same original preceding state. -/
theorem successorState_restrict (hq : d.I.rlp q) (hcells : FamilyCellCompatible d c t α)
    (hα : ∀ i : T, α i ≫ q = (t i).inclusion ≫ β)
    (j : O) (hj : ¬ IsMax j) (s : StageState d c t α q r β j) :
    (stageFunctor d c t α q r β).map (homOfLE (Order.le_succ j)).op
      (successorState d c h t α q r β hq hcells hα j hj s) = s := by
  change stageMap d c t α q r β
    (successorState d c h t α q r β hq hcells hα j hj s)
      (homOfLE (Order.le_succ j)) = s
  ext
  exact successorLift_stage d c h t α q r β hq hcells j hj s

section OriginalLimit

variable {j : O} (hj : Order.IsSuccLimit j)
  (s : ((Set.principalSegIio j).monotone.functor.op ⋙ stageFunctor d c t α q r β).sections)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The same actual constrained family gives the original ordinary square family. -/
def ordinaryLimitFamily :
    ((Set.principalSegIio j).monotone.functor.op ⋙
      HasLiftingProperty.transfiniteComposition.sqFunctor (Cocone.mk Y c.incl) q
        (c.isoBot.hom ≫ r) β).sections where
  val a := (s.val a).toSqStruct
  property u := by
    exact congrArg StageState.toSqStruct (s.property u)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Both original continuous chains retain every subcomplex equation at an original limit. -/
def limitState : StageState d c t α q r β j where
  __ := HasLiftingProperty.transfiniteComposition.wellOrderInductionData.lift hj
    (ordinaryLimitFamily d c t α q r β s)
  subcomplex i := by
    apply ((t i).complex.F.isColimitOfIsWellOrderContinuous j hj).hom_ext
    intro a
    dsimp
    calc
      _ = ((t i).complex.F.map (homOfLE a.2.le) ≫ (t i).comparison.app j) ≫
          HasLiftingProperty.transfiniteComposition.wellOrderInductionData.liftHom hj
            (ordinaryLimitFamily d c t α q r β s) := (Category.assoc _ _ _).symm
      _ = ((t i).comparison.app a.1 ≫ c.F.map (homOfLE a.2.le)) ≫
          HasLiftingProperty.transfiniteComposition.wellOrderInductionData.liftHom hj
            (ordinaryLimitFamily d c t α q r β s) :=
              congrArg (fun z => z ≫
                HasLiftingProperty.transfiniteComposition.wellOrderInductionData.liftHom hj
                  (ordinaryLimitFamily d c t α q r β s))
                    ((t i).comparison.naturality (homOfLE a.2.le))
      _ = (t i).comparison.app a.1 ≫ (s.val (op a)).f' := by
        rw [Category.assoc,
          HasLiftingProperty.transfiniteComposition.wellOrderInductionData.liftHom_fac]
        rfl
      _ = (t i).complex.incl.app a.1 ≫ α i := (s.val (op a)).subcomplex i
      _ = _ := by rw [← Category.assoc, (Cocone.mk (t i).endpoint (t i).complex.incl).w]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual limit state restricts to every original supplied preceding state. -/
theorem limitState_restrict (a : O) (ha : a < j) :
    (stageFunctor d c t α q r β).map (homOfLE ha.le).op
      (limitState d c t α q r β hj s) = s.val (op ⟨a, ha⟩) := by
  change stageMap d c t α q r β (limitState d c t α q r β hj s)
    (homOfLE ha.le) = s.val (op ⟨a, ha⟩)
  ext
  exact HasLiftingProperty.transfiniteComposition.wellOrderInductionData.liftHom_fac hj
    (ordinaryLimitFamily d c t α q r β s) a ha

end OriginalLimit

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The full inverse-system induction data is constructed from the original cell lifts
and limits. -/
def familyInductionData (hq : d.I.rlp q) (hcells : FamilyCellCompatible d c t α)
    (hα : ∀ i : T, α i ≫ q = (t i).inclusion ≫ β) :
    (stageFunctor d c t α q r β).WellOrderInductionData :=
  Functor.WellOrderInductionData.ofExists
    (fun j hj s => ⟨successorState d c h t α q r β hq hcells hα j hj s,
      successorState_restrict d c h t α q r β hq hcells hα j hj s⟩)
    (fun _j hj s => ⟨limitState d c t α q r β hj s,
      fun a ha => limitState_restrict d c t α q r β hj s a ha⟩)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include h in
/-- Actual original cell lifts produce one whole lift extending the compatible subcomplex family. -/
theorem existsFamilyLift (hq : d.I.rlp q) (hrq : r ≫ q = f ≫ β)
    (hroot : ∀ i : T, (t i).hom ≫ α i = r)
    (hα : ∀ i : T, α i ≫ q = (t i).inclusion ≫ β)
    (hcells : FamilyCellCompatible d c t α) :
    ∃ ℓ : Y ⟶ E, f ≫ ℓ = r ∧ ℓ ≫ q = β ∧ ∀ i : T, (t i).inclusion ≫ ℓ = α i := by
  let s := (familyInductionData d c h t α q r β hq hcells hα).sectionsMk
    (bottomState d c t α q r β hrq hroot)
  let z : Cocone c.F := Cocone.mk E
    { app j := (s.val (op j)).f'
      naturality j j' u := by
        have hu := congrArg (fun z : StageState d c t α q r β j => z.f') (s.property u.op)
        change c.F.map u ≫ (s.val (op j')).f' = (s.val (op j)).f' at hu
        simpa using hu }
  let ℓ := c.isColimit.desc z
  have hℓ (j : O) : c.incl.app j ≫ ℓ = (s.val (op j)).f' := c.isColimit.fac z j
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · have hs := congrArg (fun z : StageState d c t α q r β ⊥ => z.f')
      ((familyInductionData d c h t α q r β hq hcells hα).sectionsMk_val_op_bot
        (bottomState d c t α q r β hrq hroot))
    change (s.val (op ⊥)).f' = c.isoBot.hom ≫ r at hs
    calc
      f ≫ ℓ = (c.isoBot.inv ≫ c.incl.app ⊥) ≫ ℓ := congrArg (fun z => z ≫ ℓ) c.fac.symm
      _ = c.isoBot.inv ≫ (c.incl.app ⊥ ≫ ℓ) := Category.assoc _ _ _
      _ = c.isoBot.inv ≫ (s.val (op ⊥)).f' := congrArg (fun z => c.isoBot.inv ≫ z) (hℓ ⊥)
      _ = c.isoBot.inv ≫ (c.isoBot.hom ≫ r) := congrArg (fun z => c.isoBot.inv ≫ z) hs
      _ = r := c.isoBot.inv_hom_id_assoc r
  · apply c.isColimit.hom_ext
    intro j
    rw [← Category.assoc, hℓ]
    exact (s.val (op j)).w₂
  · intro i
    apply (t i).complex.isColimit.hom_ext
    intro j
    rw [← Category.assoc, (t i).comparison_endpoint, Category.assoc, hℓ]
    exact (s.val (op j)).subcomplex i

end OriginalFamily

section OriginalInclusion

variable (t : CellularSubcomplex c)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include h in
/-- Every original subcomplex inclusion is a cofibration, derived by filling its missing
original I cells. -/
theorem inclusionCofibration : cofibrations C t.inclusion := by
  rw [← trivialFibrations_llp, ← d.I_rlp]
  intro E B q hq
  refine ⟨fun {α} {β} sq => ?_⟩
  let tf : PUnit.{w + 1} → CellularSubcomplex c := fun _ => t
  let af : ∀ i : PUnit.{w + 1}, (tf i).endpoint ⟶ E := fun _ => α
  have hrq : (t.hom ≫ α) ≫ q = f ≫ β := by
    rw [Category.assoc, sq.w, ← Category.assoc, t.fac]
  have hroot : ∀ i : PUnit.{w + 1}, (tf i).hom ≫ af i = t.hom ≫ α := fun _ => rfl
  have hα : ∀ i : PUnit.{w + 1}, af i ≫ q = (tf i).inclusion ≫ β := fun _ => sq.w
  have hcells : FamilyCellCompatible d c tf af := by
    intro j hj i i' a b e
    change t.cellIndex j hj a = t.cellIndex j hj b at e
    have hab : a = b := (t.cellIndex j hj).injective e
    subst b
    change familyCellImage d c tf af j hj i a =
      𝟙 _ ≫ familyCellImage d c tf af j hj i' a
    rw [Category.id_comp]
  obtain ⟨ℓ, _hℓroot, hℓq, hℓ⟩ :=
    existsFamilyLift d c h tf af q (t.hom ≫ α) β hq hrq hroot hα hcells
  exact CommSq.HasLift.mk' { l := ℓ, fac_left := hℓ PUnit.unit, fac_right := hℓq }

include h in
/-- Monicity of an original subcomplex inclusion follows from its proved cofibration. -/
theorem inclusionMono : Mono t.inclusion :=
  h.mono_of_cofibration t.inclusion (inclusionCofibration d c h t)

/-- The original subcomplex inclusion has its actual regular-mono presentation. -/
def inclusionRegularMono : RegularMono t.inclusion :=
  h.effectivePresentation t.inclusion (inclusionCofibration d c h t)

/-- The original inclusion equalizes its two actual original pushout legs. -/
def inclusionPushoutEqualizer :
    IsLimit (Fork.ofι t.inclusion (pushout.condition (f := t.inclusion) (g := t.inclusion))) :=
  h.originalPushoutEqualizer t.inclusion (inclusionCofibration d c h t)

end OriginalInclusion

end HomotopicalAlgebra.EffectiveCellularSubcomplexExtension
