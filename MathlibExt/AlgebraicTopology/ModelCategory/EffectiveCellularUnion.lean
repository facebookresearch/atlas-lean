/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularSubcomplexContainment
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer

/-!
# Same-ordinal unions of the original cellular subcomplexes

Build the union from the original root, original common cell occurrences and
actual diagrams at each original cut. The chosen cocones and attachments keep the
unchanged ordinal and generating arrows, with precisely the union of the original
supports. Each input retains its actual maps and chosen cellular presentation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite

namespace HomotopicalAlgebra.EffectiveCellularUnion

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  {c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f}
  {I : Type w} (t : I → CellularSubcomplex c)

/-- A cut is an original stage, or the original endpoint. -/
def before (cut : Option O) (a : c.Cells) : Prop :=
  match cut with
  | none => True
  | some j => a.j < j

/-- The object at an unchanged original stage or original endpoint. -/
abbrev ambient (cut : Option O) : C :=
  match cut with
  | none => Y
  | some j => c.F.obj j

/-- The same original root arrow at every cut. -/
def ambientRoot (cut : Option O) : X ⟶ ambient (c := c) cut :=
  match cut with
  | none => f
  | some j => c.rootAtStage j

/-- The original cell's actual map at its chosen later cut. -/
def ambientCell (a : c.Cells) (cut : Option O) (ha : before cut a) :
    a.i.1.right ⟶ ambient (c := c) cut :=
  match cut with
  | none => a.ι
  | some j => a.toStage j ha

private theorem ambientCell_congr (a b : c.Cells) (e : a = b)
    (cut : Option O) (ha : before cut a) (hb : before cut b) :
    ambientCell a cut ha =
      eqToHom (congrArg (fun z : c.Cells => z.i.1.right) e) ≫ ambientCell b cut hb := by
  cases e
  rw [eqToHom_refl, Category.id_comp]

/-- Every supplied subcomplex keeps its actual endpoint or stage object. -/
abbrev piece (i : I) (cut : Option O) : C :=
  match cut with
  | none => (t i).endpoint
  | some j => (t i).complex.F.obj j

/-- The original root into the supplied actual subcomplex piece. -/
def pieceRoot (i : I) (cut : Option O) : X ⟶ piece t i cut :=
  match cut with
  | none => (t i).hom
  | some j => (t i).complex.rootAtStage j

/-- The supplied actual whole comparison at each cut. -/
abbrev pieceComparison (i : I) (cut : Option O) :
    piece t i cut ⟶ ambient (c := c) cut :=
  match cut with
  | none => (t i).inclusion
  | some j => (t i).comparison.app j

/-- The cell map is transported only to the same original generator codomain. -/
def pieceCell (i : I) (a : (t i).complex.Cells) (cut : Option O)
    (ha : before cut ((t i).originalCell a)) :
    ((t i).originalCell a).i.1.right ⟶ piece t i cut :=
  match cut with
  | none => (t i).originalCellTarget a
  | some j => (t i).originalCellAtStage a j ha

@[reassoc]
theorem pieceRoot_comparison (i : I) (cut : Option O) :
    pieceRoot t i cut ≫ pieceComparison t i cut = ambientRoot (c := c) cut := by
  cases cut with
  | none => exact (t i).fac
  | some j => exact (t i).rootAtStage_comparison j

@[reassoc]
theorem pieceCell_comparison (i : I) (a : (t i).complex.Cells) (cut : Option O)
    (ha : before cut ((t i).originalCell a)) :
    pieceCell t i a cut ha ≫ pieceComparison t i cut =
      ambientCell ((t i).originalCell a) cut ha := by
  cases cut with
  | none => exact (t i).originalCellTarget_inclusion a
  | some j => exact (t i).originalCellAtStage_comparison a j ha

/-- Original stages lie below later original stages and the original endpoint. -/
abbrev CutLE (a b : Option O) : Prop :=
  match a, b with
  | none, none => True
  | none, some _ => False
  | some _, none => True
  | some j, some k => j ≤ k

theorem before_mono {a b : Option O} (hab : CutLE a b) {z : c.Cells}
    (hz : before a z) : before b z := by
  cases a with
  | none =>
    cases b with
    | none => trivial
    | some k => exact False.elim hab
  | some j =>
    cases b with
    | none => trivial
    | some k => exact hz.trans_le hab

/-- The same original piece transition, including its actual endpoint cocone. -/
abbrev pieceMap (i : I) (a b : Option O) (hab : CutLE a b) :
    piece t i a ⟶ piece t i b :=
  match a, b with
  | none, none => 𝟙 (t i).endpoint
  | none, some _ => False.elim hab
  | some j, none => (t i).complex.incl.app j
  | some _j, some _k => (t i).complex.F.map (homOfLE hab)

/-- The literal original ambient transition or original endpoint leg. -/
def ambientMap (a b : Option O) (hab : CutLE a b) :
    ambient (c := c) a ⟶ ambient (c := c) b :=
  match a, b with
  | none, none => 𝟙 Y
  | none, some _ => False.elim hab
  | some j, none => c.incl.app j
  | some _j, some _k => c.F.map (homOfLE hab)

@[reassoc]
theorem pieceRoot_map (i : I) (a b : Option O) (hab : CutLE a b) :
    pieceRoot t i a ≫ pieceMap t i a b hab = pieceRoot t i b := by
  cases a with
  | none =>
    cases b with
    | none =>
      change (t i).hom ≫ 𝟙 (t i).endpoint = (t i).hom
      exact Category.comp_id _
    | some k => exact False.elim hab
  | some j =>
    cases b with
    | none => exact (t i).complex.rootAtStage_incl j
    | some k => exact (t i).complex.rootAtStage_map (homOfLE hab)

@[reassoc]
theorem pieceCell_map (i : I) (z : (t i).complex.Cells) (a b : Option O)
    (hab : CutLE a b) (hz : before a ((t i).originalCell z)) :
    pieceCell t i z a hz ≫ pieceMap t i a b hab =
      pieceCell t i z b (before_mono hab hz) := by
  cases a with
  | none =>
    cases b with
    | none =>
      change (t i).originalCellTarget z ≫ 𝟙 (t i).endpoint = (t i).originalCellTarget z
      exact Category.comp_id _
    | some k => exact False.elim hab
  | some j =>
    cases b with
    | none => exact (t i).originalCellAtStage_incl z j hz
    | some k => exact (t i).originalCellAtStage_map z hz (homOfLE hab)

@[reassoc]
theorem pieceMap_comparison (i : I) (a b : Option O) (hab : CutLE a b) :
    pieceMap t i a b hab ≫ pieceComparison t i b =
      pieceComparison t i a ≫ ambientMap (c := c) a b hab := by
  cases a with
  | none =>
    cases b with
    | none =>
      change 𝟙 (t i).endpoint ≫ (t i).inclusion = (t i).inclusion ≫ 𝟙 Y
      rw [Category.id_comp, Category.comp_id]
    | some k => exact False.elim hab
  | some j =>
    cases b with
    | none => exact (t i).comparison_endpoint j
    | some k => exact (t i).comparison.naturality (homOfLE hab)

@[reassoc]
theorem ambientRoot_map (a b : Option O) (hab : CutLE a b) :
    ambientRoot (c := c) a ≫ ambientMap (c := c) a b hab = ambientRoot (c := c) b := by
  cases a with
  | none =>
    cases b with
    | none =>
      change f ≫ 𝟙 Y = f
      exact Category.comp_id _
    | some k => exact False.elim hab
  | some j =>
    cases b with
    | none => exact c.rootAtStage_incl j
    | some k => exact c.rootAtStage_map (homOfLE hab)

/-- A relation identifies two actual selected occurrences of the same
original cell. It does not identify different original cells. -/
structure SharedCell (cut : Option O) where
  /-- The index of the first effective subcomplex containing this shared original cell. -/
  left : I
  /-- The index of the second effective subcomplex containing this shared original cell. -/
  right : I
  /-- The selected cell occurrence in the first effective subcomplex. -/
  leftCell : (t left).complex.Cells
  /-- The selected cell occurrence in the second effective subcomplex. -/
  rightCell : (t right).complex.Cells
  same : (t left).originalCell leftCell = (t right).originalCell rightCell
  leftBefore : before cut ((t left).originalCell leftCell)
  rightBefore : before cut ((t right).originalCell rightCell)

/-- Only the same root and the same selected original cells are glued. -/
def shape (cut : Option O) : MultispanShape.{w, w} where
  L := I ⊕ SharedCell t cut
  R := Option I
  fst a := match a with
    | Sum.inl _ => none
    | Sum.inr a => some a.left
  snd a := match a with
    | Sum.inl i => some i
    | Sum.inr a => some a.right

/-- The literal original root and cell maps form the actual gluing diagram. -/
def index (cut : Option O) : MultispanIndex (shape t cut) C where
  left a := match a with
    | Sum.inl _ => X
    | Sum.inr a => ((t a.left).originalCell a.leftCell).i.1.right
  right i := match i with
    | none => X
    | some i => piece t i cut
  fst a := match a with
    | Sum.inl _ => 𝟙 X
    | Sum.inr a => pieceCell t a.left a.leftCell cut a.leftBefore
  snd a := match a with
    | Sum.inl i => pieceRoot t i cut
    | Sum.inr a =>
      eqToHom (congrArg (fun z : c.Cells => z.i.1.right) a.same) ≫
        pieceCell t a.right a.rightCell cut a.rightBefore

variable [HasColimitsOfSize.{w, w} C]

/-- This actual colimit exists from the original I coproduct dictionary and
the original finite coequalizers, including an empty family of subcomplexes. -/
def obj (cut : Option O) : C := multicoequalizer (index t cut)

/-- The unchanged root enters the actual union piece. -/
def root (cut : Option O) : X ⟶ obj t cut := Multicoequalizer.π (index t cut) none

/-- Each supplied piece has its actual original union colimit map. -/
def inclusion (i : I) (cut : Option O) : piece t i cut ⟶ obj t cut :=
  Multicoequalizer.π (index t cut) (some i)

@[reassoc]
theorem pieceRoot_inclusion (i : I) (cut : Option O) :
    pieceRoot t i cut ≫ inclusion t i cut = root t cut := by
  exact (Category.id_comp _).symm.trans
    (Multicoequalizer.condition (index t cut) (Sum.inl i)) |>.symm

/-- Every original shared-cell relation holds at the actual union object. -/
@[reassoc]
theorem sharedCell_inclusion (cut : Option O) (a : SharedCell t cut) :
    pieceCell t a.left a.leftCell cut a.leftBefore ≫ inclusion t a.left cut =
      eqToHom (congrArg (fun z : c.Cells => z.i.1.right) a.same) ≫
        pieceCell t a.right a.rightCell cut a.rightBefore ≫ inclusion t a.right cut := by
  simpa only [Category.assoc] using
    (show pieceCell t a.left a.leftCell cut a.leftBefore ≫ inclusion t a.left cut =
      (eqToHom (congrArg (fun z : c.Cells => z.i.1.right) a.same) ≫
        pieceCell t a.right a.rightCell cut a.rightBefore) ≫ inclusion t a.right cut from
      Multicoequalizer.condition (index t cut) (Sum.inr a))

/-- The original root and piece comparisons give the actual ambient cocone. -/
def ambientCoconeMap (cut : Option O) (i : Option I) :
    (index t cut).right i ⟶ ambient (c := c) cut :=
  match i with
  | none => ambientRoot cut
  | some i => pieceComparison t i cut

omit [HasColimitsOfSize.{w, w} C] in
/-- The ambient cocone satisfies the original root and shared-cell equations. -/
theorem ambientCoconeCondition (cut : Option O) (a : (shape t cut).L) :
    (index t cut).fst a ≫ ambientCoconeMap t cut ((shape t cut).fst a) =
      (index t cut).snd a ≫ ambientCoconeMap t cut ((shape t cut).snd a) := by
  cases a with
  | inl i =>
    exact (Category.id_comp _).trans (pieceRoot_comparison t i cut).symm
  | inr a =>
    change pieceCell t a.left a.leftCell cut a.leftBefore ≫ pieceComparison t a.left cut =
      (eqToHom (congrArg (fun z : c.Cells => z.i.1.right) a.same) ≫
        pieceCell t a.right a.rightCell cut a.rightBefore) ≫ pieceComparison t a.right cut
    rw [pieceCell_comparison, Category.assoc, pieceCell_comparison]
    exact ambientCell_congr _ _ a.same cut a.leftBefore a.rightBefore

/-- The union comparison is the descender of the actual original cocone. -/
def comparison (cut : Option O) : obj t cut ⟶ ambient (c := c) cut :=
  Multicoequalizer.desc (index t cut) _ (ambientCoconeMap t cut)
    (ambientCoconeCondition t cut)

@[reassoc]
theorem root_comparison (cut : Option O) :
    root t cut ≫ comparison t cut = ambientRoot (c := c) cut :=
  Multicoequalizer.π_desc (index t cut) _ _ _ none

@[reassoc]
theorem inclusion_comparison (i : I) (cut : Option O) :
    inclusion t i cut ≫ comparison t cut = pieceComparison t i cut :=
  Multicoequalizer.π_desc (index t cut) _ _ _ (some i)

include t in
/-- Actual maps from a union are determined by the same root and all
unchanged original subcomplex pieces. -/
theorem hom_ext (cut : Option O) {Z : C} {f g : obj t cut ⟶ Z}
    (hr : root t cut ≫ f = root t cut ≫ g)
    (ht : ∀ i : I, inclusion t i cut ≫ f = inclusion t i cut ≫ g) : f = g := by
  apply Multicoequalizer.hom_ext (index t cut)
  intro i
  cases i with
  | none => exact hr
  | some i => exact ht i

/-- All target maps use the original transitions and original union inclusions. -/
def mapCoconeMap (a b : Option O) (hab : CutLE a b) (i : Option I) :
    (index t a).right i ⟶ obj t b :=
  match i with
  | none => root t b
  | some i => pieceMap t i a b hab ≫ inclusion t i b

/-- The unchanged original transitions preserve each actual shared-cell relation. -/
theorem mapCoconeCondition (a b : Option O) (hab : CutLE a b) (z : (shape t a).L) :
    (index t a).fst z ≫ mapCoconeMap t a b hab ((shape t a).fst z) =
      (index t a).snd z ≫ mapCoconeMap t a b hab ((shape t a).snd z) := by
  cases z with
  | inl i =>
    change 𝟙 X ≫ root t b = pieceRoot t i a ≫ (pieceMap t i a b hab ≫ inclusion t i b)
    rw [Category.id_comp, ← Category.assoc, pieceRoot_map, pieceRoot_inclusion]
  | inr z =>
    change pieceCell t z.left z.leftCell a z.leftBefore ≫
      (pieceMap t z.left a b hab ≫ inclusion t z.left b) =
      (eqToHom (congrArg (fun k : c.Cells => k.i.1.right) z.same) ≫
        pieceCell t z.right z.rightCell a z.rightBefore) ≫
          (pieceMap t z.right a b hab ≫ inclusion t z.right b)
    rw [← Category.assoc, pieceCell_map]
    simp only [Category.assoc]
    rw [← Category.assoc (pieceCell t z.right z.rightCell a z.rightBefore), pieceCell_map]
    exact sharedCell_inclusion t b
      { left := z.left
        right := z.right
        leftCell := z.leftCell
        rightCell := z.rightCell
        same := z.same
        leftBefore := before_mono hab z.leftBefore
        rightBefore := before_mono hab z.rightBefore }

/-- The actual union transition is the descender of these same original maps. -/
def map (a b : Option O) (hab : CutLE a b) : obj t a ⟶ obj t b :=
  Multicoequalizer.desc (index t a) _ (mapCoconeMap t a b hab)
    (mapCoconeCondition t a b hab)

@[reassoc]
theorem root_map (a b : Option O) (hab : CutLE a b) : root t a ≫ map t a b hab = root t b :=
  Multicoequalizer.π_desc (index t a) _ _ _ none

@[reassoc]
theorem inclusion_map (i : I) (a b : Option O) (hab : CutLE a b) :
    inclusion t i a ≫ map t a b hab = pieceMap t i a b hab ≫ inclusion t i b :=
  Multicoequalizer.π_desc (index t a) _ _ _ (some i)

@[reassoc]
theorem map_comparison (a b : Option O) (hab : CutLE a b) :
    map t a b hab ≫ comparison t b = comparison t a ≫ ambientMap (c := c) a b hab := by
  apply hom_ext t a
  · rw [← Category.assoc, root_map, root_comparison,
      ← Category.assoc, root_comparison, ambientRoot_map]
  · intro i
    rw [← Category.assoc, inclusion_map, Category.assoc, inclusion_comparison,
      ← Category.assoc, inclusion_comparison]
    exact pieceMap_comparison t i a b hab

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The union retains the actual whole original stage order. -/
abbrev F : O ⥤ C where
  obj j := obj t (some j)
  map g := map t (some _) (some _) (leOfHom g)
  map_id j := by
    apply hom_ext t (some j)
    · rw [root_map, Category.comp_id]
    · intro i
      rw [inclusion_map, Category.comp_id]
      change (t i).complex.F.map (𝟙 j) ≫ inclusion t i (some j) = inclusion t i (some j)
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp g h := by
    apply hom_ext t (some _)
    · rw [root_map, ← Category.assoc, root_map, root_map]
    · intro i
      rw [inclusion_map, ← Category.assoc, inclusion_map, Category.assoc, inclusion_map]
      change (t i).complex.F.map (g ≫ h) ≫ inclusion t i (some _) =
        (t i).complex.F.map g ≫ ((t i).complex.F.map h ≫ inclusion t i (some _))
      rw [CategoryTheory.Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The union's endpoint cocone keeps every actual original endpoint map. -/
abbrev endpointCocone : Cocone (F t) where
  pt := obj t none
  ι :=
    { app j := map t (some j) none trivial
      naturality j k g := by
        change map t (some j) (some k) (leOfHom g) ≫ map t (some k) none trivial =
          map t (some j) none trivial ≫ 𝟙 (obj t none)
        rw [Category.comp_id]
        apply hom_ext t (some j)
        · rw [← Category.assoc, root_map, root_map, root_map]
        · intro i
          rw [← Category.assoc, inclusion_map, Category.assoc, inclusion_map, inclusion_map]
          change (t i).complex.F.map g ≫ ((t i).complex.incl.app k ≫ inclusion t i none) =
            (t i).complex.incl.app j ≫ inclusion t i none
          rw [← Category.assoc, (Cocone.mk (t i).endpoint (t i).complex.incl).w] }

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- An actual union cocone restricts along the original maps of each whole
input complex. -/
def pieceCocone (s : Cocone (F t)) (i : I) : Cocone (t i).complex.F where
  pt := s.pt
  ι :=
    { app j := inclusion t i (some j) ≫ s.ι.app j
      naturality j k g := by
        change (t i).complex.F.map g ≫ (inclusion t i (some k) ≫ s.ι.app k) =
          (inclusion t i (some j) ≫ s.ι.app j) ≫ 𝟙 s.pt
        calc
          _ = (inclusion t i (some j) ≫ map t (some j) (some k) (leOfHom g)) ≫ s.ι.app k := by
            rw [inclusion_map, Category.assoc]
            rfl
          _ = inclusion t i (some j) ≫ s.ι.app j := by
            rw [Category.assoc]
            exact congrArg (fun z => inclusion t i (some j) ≫ z) (s.w g)
          _ = (inclusion t i (some j) ≫ s.ι.app j) ≫ 𝟙 s.pt :=
            (Category.comp_id _).symm }

/-- Every piece uses its actual original endpoint colimit descender. -/
def pieceDesc (s : Cocone (F t)) (i : I) : (t i).endpoint ⟶ s.pt :=
  (t i).complex.isColimit.desc (pieceCocone t s i)

@[reassoc]
theorem pieceDesc_fac (s : Cocone (F t)) (i : I) (j : O) :
    (t i).complex.incl.app j ≫ pieceDesc t s i = inclusion t i (some j) ≫ s.ι.app j :=
  (t i).complex.isColimit.fac (pieceCocone t s i) j

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Each selected original cell retains its actual stage in the piece descender. -/
@[reassoc]
theorem pieceCell_desc (s : Cocone (F t)) (i : I) (z : (t i).complex.Cells)
    (j : O) (hz : before (some j) ((t i).originalCell z)) :
    pieceCell t i z none trivial ≫ pieceDesc t s i =
      pieceCell t i z (some j) hz ≫ inclusion t i (some j) ≫ s.ι.app j := by
  change (t i).originalCellTarget z ≫ pieceDesc t s i =
    (t i).originalCellAtStage z j hz ≫ inclusion t i (some j) ≫ s.ι.app j
  rw [← (t i).originalCellAtStage_incl z j hz, Category.assoc, pieceDesc_fac]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Every actual original stage gives the same union root cocone map. -/
@[reassoc]
theorem root_cocone (s : Cocone (F t)) (j : O) :
    root t (some j) ≫ s.ι.app j = root t (some ⊥) ≫ s.ι.app ⊥ := by
  calc
    _ = (root t (some ⊥) ≫ map t (some ⊥) (some j) bot_le) ≫ s.ι.app j :=
      congrArg (fun z => z ≫ s.ι.app j) (root_map t _ _ bot_le).symm
    _ = root t (some ⊥) ≫ s.ι.app ⊥ := by
      rw [Category.assoc]
      exact congrArg (fun z => root t (some ⊥) ≫ z) (s.w (homOfLE bot_le))

/-- The original piece endpoint maps and the original root form the final
actual colimit cocone. -/
def wholeCoconeMap (s : Cocone (F t)) (i : Option I) : (index t none).right i ⟶ s.pt :=
  match i with
  | none => root t (some ⊥) ≫ s.ι.app ⊥
  | some i => pieceDesc t s i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The whole original cocone respects the same root and original cell occurrences. -/
theorem wholeCoconeCondition (s : Cocone (F t)) (a : (shape t none).L) :
    (index t none).fst a ≫ wholeCoconeMap t s ((shape t none).fst a) =
      (index t none).snd a ≫ wholeCoconeMap t s ((shape t none).snd a) := by
  cases a with
  | inl i =>
    change 𝟙 X ≫ (root t (some ⊥) ≫ s.ι.app ⊥) = (t i).hom ≫ pieceDesc t s i
    rw [Category.id_comp]
    have hi : (t i).complex.isoBot.inv ≫ inclusion t i (some ⊥) = root t (some ⊥) := by
      simpa only [pieceRoot, RelativeCellComplex.rootAtStage, homOfLE_refl,
        CategoryTheory.Functor.map_id, Category.comp_id] using pieceRoot_inclusion t i (some ⊥)
    symm
    calc
      (t i).hom ≫ pieceDesc t s i =
          ((t i).complex.isoBot.inv ≫ (t i).complex.incl.app ⊥) ≫ pieceDesc t s i :=
        congrArg (fun z => z ≫ pieceDesc t s i) (t i).complex.fac.symm
      _ = (t i).complex.isoBot.inv ≫ (inclusion t i (some ⊥) ≫ s.ι.app ⊥) := by
        rw [Category.assoc, pieceDesc_fac]
      _ = root t (some ⊥) ≫ s.ι.app ⊥ := by rw [← Category.assoc, hi]
  | inr a =>
    let j := Order.succ a.leftCell.j
    have ha : before (some j) ((t a.left).originalCell a.leftCell) :=
      Order.lt_succ_of_not_isMax a.leftCell.hj
    have hb : before (some j) ((t a.right).originalCell a.rightCell) := by
      change ((t a.right).originalCell a.rightCell).j < j
      rw [← congrArg (fun z : c.Cells => z.j) a.same]
      exact ha
    let z : SharedCell t (some j) :=
      { left := a.left
        right := a.right
        leftCell := a.leftCell
        rightCell := a.rightCell
        same := a.same
        leftBefore := ha
        rightBefore := hb }
    change pieceCell t a.left a.leftCell none trivial ≫ pieceDesc t s a.left =
      (eqToHom (congrArg (fun k : c.Cells => k.i.1.right) a.same) ≫
        pieceCell t a.right a.rightCell none trivial) ≫ pieceDesc t s a.right
    rw [pieceCell_desc t s a.left a.leftCell j ha, Category.assoc,
      pieceCell_desc t s a.right a.rightCell j hb]
    simpa only [Category.assoc] using
      congrArg (fun q => q ≫ s.ι.app j) (sharedCell_inclusion t (some j) z)

/-- This final descender uses all actual input endpoint cocones and their
original cell and root maps. -/
def wholeDesc (s : Cocone (F t)) : (endpointCocone t).pt ⟶ s.pt :=
  Multicoequalizer.desc (index t none) _ (wholeCoconeMap t s) (wholeCoconeCondition t s)

@[reassoc]
theorem wholeDesc_root (s : Cocone (F t)) :
    root t none ≫ wholeDesc t s = root t (some ⊥) ≫ s.ι.app ⊥ :=
  Multicoequalizer.π_desc (index t none) _ _ _ none

@[reassoc]
theorem wholeDesc_piece (s : Cocone (F t)) (i : I) :
    inclusion t i none ≫ wholeDesc t s = pieceDesc t s i :=
  Multicoequalizer.π_desc (index t none) _ _ _ (some i)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The actual union endpoint cocone is colimiting by the unchanged whole
input complex cocones and original shared-cell maps. -/
def endpointIsColimit : IsColimit (endpointCocone t) where
  desc s := wholeDesc t s
  fac s j := by
    apply hom_ext t (some j)
    · rw [← Category.assoc, root_map, wholeDesc_root]
      exact (root_cocone t s j).symm
    · intro i
      rw [← Category.assoc, inclusion_map, Category.assoc, wholeDesc_piece]
      exact pieceDesc_fac t s i j
  uniq s m hm := by
    apply hom_ext t none
    · rw [wholeDesc_root]
      calc
        root t none ≫ m =
            (root t (some ⊥) ≫ (endpointCocone t).ι.app ⊥) ≫ m :=
          congrArg (fun z => z ≫ m) (root_map t (some ⊥) none trivial).symm
        _ = root t (some ⊥) ≫ s.ι.app ⊥ := by rw [Category.assoc, hm]
    · intro i
      rw [wholeDesc_piece]
      apply (t i).complex.isColimit.hom_ext
      intro j
      calc
        _ = ((t i).complex.incl.app j ≫ inclusion t i none) ≫ m :=
          (Category.assoc _ _ _).symm
        _ = (inclusion t i (some j) ≫ (endpointCocone t).ι.app j) ≫ m :=
          congrArg (fun z => z ≫ m) (inclusion_map t i (some j) none trivial).symm
        _ = inclusion t i (some j) ≫ s.ι.app j := by rw [Category.assoc, hm]
        _ = (t i).complex.incl.app j ≫ pieceDesc t s i := (pieceDesc_fac t s i j).symm

open EffectiveCellularSubcomplexExtension

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The actual union endpoint relations give compatible prescribed maps
on exactly the same original cell occurrences. -/
theorem wholeFamilyCompatible {E : C} (α : obj t none ⟶ E) :
    FamilyCellCompatible d c t (fun i => inclusion t i none ≫ α) := by
  intro j hj i i' a b e
  let ca : (t i).complex.Cells := ⟨j, hj, a⟩
  let cb : (t i').complex.Cells := ⟨j, hj, b⟩
  have he : (t i).originalCell ca = (t i').originalCell cb :=
    congrArg (fun k => ({ j := j, hj := hj, k := k } : c.Cells)) e
  let z : SharedCell t none :=
    { left := i
      right := i'
      leftCell := ca
      rightCell := cb
      same := he
      leftBefore := trivial
      rightBefore := trivial }
  have hz := congrArg (fun q => q ≫ α) (sharedCell_inclusion t none z)
  simpa only [familyCellImage, pieceCell, CellularSubcomplex.originalCellTarget,
    RelativeCellComplex.Cells.ι, RelativeCellComplex.Cells.i, CellularSubcomplex.originalCell,
    ca, cb, z, Category.assoc] using hz

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The actual union endpoint comparison is a cofibration, proved by
filling missing original cells and preserving every original piece map. -/
theorem endpointComparisonCofibration (h : EffectiveCofibrations C) :
    cofibrations C (comparison t none) := by
  rw [← trivialFibrations_llp, ← d.I_rlp]
  intro E B q hq
  refine ⟨fun {α} {β} sq => ?_⟩
  let af (i : I) : (t i).endpoint ⟶ E := inclusion t i none ≫ α
  let r : X ⟶ E := root t none ≫ α
  have hrq : r ≫ q = f ≫ β := by
    dsimp only [r]
    rw [Category.assoc, sq.w, ← Category.assoc, root_comparison]
    rfl
  have hr (i : I) : (t i).hom ≫ af i = r := by
    change pieceRoot t i none ≫ (inclusion t i none ≫ α) = root t none ≫ α
    rw [← Category.assoc, pieceRoot_inclusion]
  have haf (i : I) : af i ≫ q = (t i).inclusion ≫ β := by
    dsimp only [af]
    rw [Category.assoc, sq.w, ← Category.assoc, inclusion_comparison]
  obtain ⟨ℓ, hℓr, hℓq, hℓ⟩ := existsFamilyLift d c h t af q r β hq hrq hr haf
    (wholeFamilyCompatible t α)
  have hcomp : comparison t none ≫ ℓ = α := by
    apply hom_ext t none
    · rw [← Category.assoc, root_comparison]
      exact hℓr
    · intro i
      rw [← Category.assoc, inclusion_comparison]
      exact hℓ i
  exact CommSq.HasLift.mk' { l := ℓ, fac_left := hcomp, fac_right := hℓq }

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- A prefix family's cell image is the exact original cell map to that
same original endpoint stage, followed by its actual union projection. -/
theorem prefixFamilyImage {E : C} (j : O) (α : obj t (some j) ⟶ E)
    (a : Set.Iic j) (ha : ¬ IsMax a) (i : I)
    (k : ((t i).complex.attachCells a.1 (prefixNotMax a ha)).ι) :
    familyCellImage d (prefixComplex d c j)
      (fun i => prefixSubcomplex d c (t i) j)
      (fun i => inclusion t i (some j) ≫ α) a ha i k =
    pieceCell t i ⟨a.1, prefixNotMax a ha, k⟩ (some j)
      (prefixStage_lt_endpoint a ha) ≫ inclusion t i (some j) ≫ α := by
  let e := eqToHom (congrArg (fun p : d.I.toSet => p.1.right)
    ((t i).label_eq a.1 (prefixNotMax a ha) k).symm)
  let z : (prefixComplex d (t i).complex j).Cells := ⟨a, ha, k⟩
  have h₀ : familyCellImage d (prefixComplex d c j)
      (fun i => prefixSubcomplex d c (t i) j)
      (fun i => inclusion t i (some j) ≫ α) a ha i k =
        e ≫ z.ι ≫ (inclusion t i (some j) ≫ α) := by
    dsimp only [familyCellImage, prefixSubcomplex, e, z, RelativeCellComplex.Cells.ι]
    simp only [Category.assoc]
  calc
    _ = e ≫ z.ι ≫ (inclusion t i (some j) ≫ α) := h₀
    _ = e ≫ ((t i).complex.attachCells a.1 (prefixNotMax a ha)).cell k ≫
        (t i).complex.F.map (homOfLE (Order.succ_le_of_lt (prefixStage_lt_endpoint a ha))) ≫
          (inclusion t i (some j) ≫ α) := by
      rw [prefixComplex_cell_inclusion, Category.assoc]
    _ = _ := by
      dsimp only [e, pieceCell, CellularSubcomplex.originalCellAtStage,
        RelativeCellComplex.Cells.toStage, RelativeCellComplex.Cells.i,
        CellularSubcomplex.originalCell]
      simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The literal original-stage relations give compatible maps on the
actual closed original prefix, including all original occurrence labels. -/
theorem prefixFamilyCompatible {E : C} (j : O) (α : obj t (some j) ⟶ E) :
    FamilyCellCompatible d (prefixComplex d c j)
      (fun i => prefixSubcomplex d c (t i) j)
      (fun i => inclusion t i (some j) ≫ α) := by
  intro a ha i i' k k' e
  change (t i).cellIndex a.1 (prefixNotMax a ha) k =
    (t i').cellIndex a.1 (prefixNotMax a ha) k' at e
  let ca : (t i).complex.Cells := ⟨a.1, prefixNotMax a ha, k⟩
  let cb : (t i').complex.Cells := ⟨a.1, prefixNotMax a ha, k'⟩
  have he : (t i).originalCell ca = (t i').originalCell cb :=
    congrArg (fun k => ({ j := a.1, hj := prefixNotMax a ha, k := k } : c.Cells)) e
  let z : SharedCell t (some j) :=
    { left := i
      right := i'
      leftCell := ca
      rightCell := cb
      same := he
      leftBefore := prefixStage_lt_endpoint a ha
      rightBefore := prefixStage_lt_endpoint a ha }
  rw [prefixFamilyImage, prefixFamilyImage]
  simpa only [ca, cb, z, RelativeCellComplex.Cells.i, CellularSubcomplex.originalCell,
    Category.assoc] using
      congrArg (fun q => q ≫ α) (sharedCell_inclusion t (some j) z)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Every actual union-stage comparison is a cofibration, from the
unchanged closed-prefix histories and the original I lifting property. -/
theorem stageComparisonCofibration (h : EffectiveCofibrations C) (j : O) :
    cofibrations C (comparison t (some j)) := by
  rw [← trivialFibrations_llp, ← d.I_rlp]
  intro E B q hq
  refine ⟨fun {α} {β} sq => ?_⟩
  let tf := fun i => prefixSubcomplex d c (t i) j
  let af (i : I) : (tf i).endpoint ⟶ E := inclusion t i (some j) ≫ α
  let r : X ⟶ E := root t (some j) ≫ α
  have hrq : r ≫ q =
      (c.isoBot.inv ≫ c.F.map (homOfLE (bot_le : (⊥ : O) ≤ j))) ≫ β := by
    dsimp only [r]
    rw [Category.assoc, sq.w, ← Category.assoc, root_comparison]
    rfl
  have hr (i : I) : (tf i).hom ≫ af i = r := by
    change pieceRoot t i (some j) ≫ (inclusion t i (some j) ≫ α) = root t (some j) ≫ α
    rw [← Category.assoc, pieceRoot_inclusion]
  have haf (i : I) : af i ≫ q = (tf i).inclusion ≫ β := by
    dsimp only [af]
    rw [Category.assoc, sq.w, ← Category.assoc, inclusion_comparison]
    rfl
  obtain ⟨ℓ, hℓr, hℓq, hℓ⟩ := existsFamilyLift d (prefixComplex d c j) h tf af q r β
    hq hrq hr haf (prefixFamilyCompatible t j α)
  have hcomp : comparison t (some j) ≫ ℓ = α := by
    apply hom_ext t (some j)
    · rw [← Category.assoc, root_comparison]
      exact hℓr
    · intro i
      rw [← Category.assoc, inclusion_comparison]
      exact hℓ i
  exact CommSq.HasLift.mk' { l := ℓ, fac_left := hcomp, fac_right := hℓq }

section OriginalLimit

variable {j : O} (hj : Order.IsSuccLimit j)
  (s : Cocone ((Set.principalSegIio j).monotone.functor ⋙ F t))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- An actual limit cocone restricts to each unchanged original input chain. -/
def limitPieceCocone (i : I) :
    Cocone ((Set.principalSegIio j).monotone.functor ⋙ (t i).complex.F) where
  pt := s.pt
  ι :=
    { app a := inclusion t i (some a.1) ≫ s.ι.app a
      naturality a b g := by
        change (t i).complex.F.map (homOfLE (leOfHom g)) ≫
          (inclusion t i (some b.1) ≫ s.ι.app b) =
            (inclusion t i (some a.1) ≫ s.ι.app a) ≫ 𝟙 s.pt
        calc
          _ = (inclusion t i (some a.1) ≫ map t (some a.1) (some b.1) (leOfHom g)) ≫
              s.ι.app b := by rw [inclusion_map, Category.assoc]
          _ = inclusion t i (some a.1) ≫ s.ι.app a := by
            rw [Category.assoc]
            exact congrArg (fun z => inclusion t i (some a.1) ≫ z) (s.w g)
          _ = _ := (Category.comp_id _).symm }

/-- The same original input limit universal property constructs its map. -/
def limitPieceDesc (i : I) : (t i).complex.F.obj j ⟶ s.pt :=
  ((t i).complex.F.isColimitOfIsWellOrderContinuous j hj).desc (limitPieceCocone t s i)

@[reassoc]
theorem limitPieceDesc_fac (i : I) (a : O) (ha : a < j) :
    (t i).complex.F.map (homOfLE ha.le) ≫ limitPieceDesc t hj s i =
      inclusion t i (some a) ≫ s.ι.app ⟨a, ha⟩ :=
  ((t i).complex.F.isColimitOfIsWellOrderContinuous j hj).fac (limitPieceCocone t s i) ⟨a, ha⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Every smaller original stage recovers the same actual limit root map. -/
@[reassoc]
theorem root_limit_cocone (a : Set.Iio j) :
    root t (some a.1) ≫ s.ι.app a =
      root t (some ⊥) ≫ s.ι.app ⟨⊥, hj.bot_lt⟩ := by
  calc
    _ = (root t (some ⊥) ≫ map t (some ⊥) (some a.1) bot_le) ≫ s.ι.app a :=
      congrArg (fun z => z ≫ s.ι.app a) (root_map t _ _ bot_le).symm
    _ = root t (some ⊥) ≫ s.ι.app ⟨⊥, hj.bot_lt⟩ := by
      rw [Category.assoc]
      let a₀ : Set.Iio j := ⟨⊥, hj.bot_lt⟩
      have hle : a₀ ≤ a := show a₀.1 ≤ a.1 from bot_le
      have hw := s.w (homOfLE hle)
      change map t (some ⊥) (some a.1) bot_le ≫ s.ι.app a = s.ι.app a₀ at hw
      exact congrArg (fun z => root t (some ⊥) ≫ z) hw

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Original cell maps descend from their same actual smaller original stage. -/
@[reassoc]
theorem limitPieceCell_desc (i : I) (z : (t i).complex.Cells)
    (hz : before (some j) ((t i).originalCell z)) (a : O) (ha : a < j)
    (hza : before (some a) ((t i).originalCell z)) :
    pieceCell t i z (some j) hz ≫ limitPieceDesc t hj s i =
      pieceCell t i z (some a) hza ≫ inclusion t i (some a) ≫ s.ι.app ⟨a, ha⟩ := by
  change (t i).originalCellAtStage z j hz ≫ limitPieceDesc t hj s i =
    (t i).originalCellAtStage z a hza ≫ inclusion t i (some a) ≫ s.ι.app ⟨a, ha⟩
  rw [← (t i).originalCellAtStage_map z hza (homOfLE ha.le), Category.assoc,
    limitPieceDesc_fac]

/-- The actual original root and input limit maps form the union limit cocone. -/
def limitCoconeMap (i : Option I) : (index t (some j)).right i ⟶ s.pt :=
  match i with
  | none => root t (some ⊥) ≫ s.ι.app ⟨⊥, hj.bot_lt⟩
  | some i => limitPieceDesc t hj s i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Original continuity respects the same original root and shared-cell relations. -/
theorem limitCoconeCondition (a : (shape t (some j)).L) :
    (index t (some j)).fst a ≫ limitCoconeMap t hj s ((shape t (some j)).fst a) =
      (index t (some j)).snd a ≫ limitCoconeMap t hj s ((shape t (some j)).snd a) := by
  cases a with
  | inl i =>
    change 𝟙 X ≫ (root t (some ⊥) ≫ s.ι.app ⟨⊥, hj.bot_lt⟩) =
      (t i).complex.rootAtStage j ≫ limitPieceDesc t hj s i
    rw [Category.id_comp]
    have hi : (t i).complex.isoBot.inv ≫ inclusion t i (some ⊥) = root t (some ⊥) := by
      simpa only [pieceRoot, RelativeCellComplex.rootAtStage, homOfLE_refl,
        CategoryTheory.Functor.map_id, Category.comp_id] using pieceRoot_inclusion t i (some ⊥)
    dsimp only [RelativeCellComplex.rootAtStage]
    rw [Category.assoc, limitPieceDesc_fac t hj s i ⊥ hj.bot_lt, ← Category.assoc, hi]
  | inr a =>
    let k := Order.succ a.leftCell.j
    have hk : k < j := (Order.IsSuccLimit.succ_lt_iff hj).mpr a.leftBefore
    have ha : before (some k) ((t a.left).originalCell a.leftCell) :=
      Order.lt_succ_of_not_isMax a.leftCell.hj
    have hb : before (some k) ((t a.right).originalCell a.rightCell) := by
      change ((t a.right).originalCell a.rightCell).j < k
      rw [← congrArg (fun z : c.Cells => z.j) a.same]
      exact ha
    let z : SharedCell t (some k) :=
      { left := a.left
        right := a.right
        leftCell := a.leftCell
        rightCell := a.rightCell
        same := a.same
        leftBefore := ha
        rightBefore := hb }
    change pieceCell t a.left a.leftCell (some j) a.leftBefore ≫ limitPieceDesc t hj s a.left =
      (eqToHom (congrArg (fun z : c.Cells => z.i.1.right) a.same) ≫
        pieceCell t a.right a.rightCell (some j) a.rightBefore) ≫ limitPieceDesc t hj s a.right
    rw [limitPieceCell_desc t hj s a.left a.leftCell a.leftBefore k hk ha,
      Category.assoc, limitPieceCell_desc t hj s a.right a.rightCell a.rightBefore k hk hb]
    simpa only [Category.assoc] using
      congrArg (fun q => q ≫ s.ι.app ⟨k, hk⟩) (sharedCell_inclusion t (some k) z)

/-- The limit descender uses the actual original input limit cocones. -/
def limitDesc : obj t (some j) ⟶ s.pt :=
  Multicoequalizer.desc (index t (some j)) _ (limitCoconeMap t hj s)
    (limitCoconeCondition t hj s)

@[reassoc]
theorem limitDesc_root :
    root t (some j) ≫ limitDesc t hj s = root t (some ⊥) ≫ s.ι.app ⟨⊥, hj.bot_lt⟩ :=
  Multicoequalizer.π_desc (index t (some j)) _ _ _ none

@[reassoc]
theorem limitDesc_piece (i : I) :
    inclusion t i (some j) ≫ limitDesc t hj s = limitPieceDesc t hj s i :=
  Multicoequalizer.π_desc (index t (some j)) _ _ _ (some i)

end OriginalLimit

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The actual union diagram is continuous on the unchanged original ordinal. -/
theorem wellOrderContinuous : (F t).IsWellOrderContinuous where
  nonempty_isColimit j hj := ⟨
    { desc s := limitDesc t hj s
      fac s a := by
        have ha : a.1 < j := a.2
        change map t (some a.1) (some j) ha.le ≫ limitDesc t hj s = s.ι.app a
        apply hom_ext t (some a.1)
        · rw [← Category.assoc, root_map, limitDesc_root]
          exact (root_limit_cocone t hj s a).symm
        · intro i
          rw [← Category.assoc, inclusion_map, Category.assoc, limitDesc_piece]
          exact limitPieceDesc_fac t hj s i a.1 a.2
      uniq s m hm := by
        change obj t (some j) ⟶ s.pt at m
        have hm' (a : Set.Iio j) :
            map t (some a.1) (some j) (show a.1 ≤ j from (show a.1 < j from a.2).le) ≫ m =
              s.ι.app a := by
          have hma := hm a
          change map t (some a.1) (some j) (show a.1 ≤ j from (show a.1 < j from a.2).le) ≫ m =
            s.ι.app a at hma
          exact hma
        apply hom_ext t (some j)
        · rw [limitDesc_root]
          calc
            root t (some j) ≫ m =
                (root t (some ⊥) ≫ (F t).map (homOfLE (bot_le : (⊥ : O) ≤ j))) ≫ m :=
              congrArg (fun z => z ≫ m) (root_map t (some ⊥) (some j) bot_le).symm
            _ = root t (some ⊥) ≫ s.ι.app ⟨⊥, hj.bot_lt⟩ := by
              let a₀ : Set.Iio j := ⟨⊥, by exact hj.bot_lt⟩
              exact (Category.assoc _ _ _).trans
                (congrArg (fun z => root t (some ⊥) ≫ z) (hm' a₀))
        · intro i
          rw [limitDesc_piece]
          apply ((t i).complex.F.isColimitOfIsWellOrderContinuous j hj).hom_ext
          intro a
          calc
            _ = ((t i).complex.F.map (homOfLE a.2.le) ≫ inclusion t i (some j)) ≫ m :=
              (Category.assoc _ _ _).symm
            _ = (inclusion t i (some a.1) ≫ (F t).map (homOfLE a.2.le)) ≫ m :=
              congrArg (fun z => z ≫ m) (inclusion_map t i (some a.1) (some j) a.2.le).symm
            _ = inclusion t i (some a.1) ≫ s.ι.app a := by rw [Category.assoc, hm']
            _ = (t i).complex.F.map (homOfLE a.2.le) ≫ limitPieceDesc t hj s i :=
              (limitPieceDesc_fac t hj s i a.1 a.2).symm }⟩

section OriginalAttachments

variable (j : O) (hj : ¬ IsMax j)

/-- The actual original occurrences selected by at least one original piece. -/
abbrev cells : Type w := {k : (c.attachCells j hj).ι // Selected d c t j hj k}

/-- The actual selected original occurrence retains one original piece witness. -/
def witnessPiece (k : cells t j hj) : I := k.2.choose

/-- Its witness is a literal original occurrence in that unchanged piece stage. -/
def witnessCell (k : cells t j hj) : ((t (witnessPiece t j hj k)).complex.attachCells j hj).ι :=
  k.2.choose_spec.choose

omit [HasColimitsOfSize.{w, w} C] in
/-- The witness selects exactly the same original occurrence. -/
theorem witnessCell_eq (k : cells t j hj) :
    (t (witnessPiece t j hj k)).cellIndex j hj (witnessCell t j hj k) = k.1 :=
  k.2.choose_spec.choose_spec

/-- The selected cell uses its unchanged original generating arrow label. -/
abbrev cellLabel (k : cells t j hj) : d.I.toSet := (c.attachCells j hj).π k.1

omit [HasColimitsOfSize.{w, w} C] in
/-- The chosen witness retains the exact original generator. -/
theorem witnessLabel_eq (k : cells t j hj) :
    ((t (witnessPiece t j hj k)).complex.attachCells j hj).π (witnessCell t j hj k) =
      cellLabel t j hj k :=
  ((t (witnessPiece t j hj k)).label_eq j hj (witnessCell t j hj k)).trans
    (congrArg (c.attachCells j hj).π (witnessCell_eq t j hj k))

/-- The actual original generator domain maps through the chosen original piece
at the unchanged stage. -/
def sourceCell (k : cells t j hj) : (cellLabel t j hj k).1.left ⟶ obj t (some j) :=
  eqToHom (congrArg (fun p : d.I.toSet => p.1.left) (witnessLabel_eq t j hj k).symm) ≫
    boundary d (t (witnessPiece t j hj k)).complex j hj (witnessCell t j hj k) ≫
      inclusion t (witnessPiece t j hj k) (some j)

/-- The same selected original generating codomain enters the next original union stage. -/
def targetCell (k : cells t j hj) : (cellLabel t j hj k).1.right ⟶ obj t (some (Order.succ j)) :=
  eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (witnessLabel_eq t j hj k).symm) ≫
    ((t (witnessPiece t j hj k)).complex.attachCells j hj).cell (witnessCell t j hj k) ≫
      inclusion t (witnessPiece t j hj k) (some (Order.succ j))

omit [HasColimitsOfSize.{w, w} C] in
private theorem boundary_congr (k k' : (c.attachCells j hj).ι) (e : k = k') :
    boundary d c j hj k =
      eqToHom (congrArg (fun a => ((c.attachCells j hj).π a).1.left) e) ≫ boundary d c j hj k' := by
  cases e
  rw [eqToHom_refl, Category.id_comp]

omit [HasColimitsOfSize.{w, w} C] in
private theorem cell_congr (k k' : (c.attachCells j hj).ι) (e : k = k') :
    (c.attachCells j hj).cell k =
      eqToHom (congrArg (fun a => ((c.attachCells j hj).π a).1.right) e) ≫
        (c.attachCells j hj).cell k' := by
  cases e
  rw [eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The chosen domain map is the original attaching map under the actual stage comparison. -/
@[reassoc]
theorem sourceCell_comparison (h : EffectiveCofibrations C) (k : cells t j hj) :
    sourceCell t j hj k ≫ comparison t (some j) = boundary d c j hj k.1 := by
  dsimp only [sourceCell]
  rw [Category.assoc, Category.assoc, inclusion_comparison, subcomplexBoundary d c h]
  rw [← Category.assoc, eqToHom_trans]
  exact (boundary_congr j hj k.1 _ (witnessCell_eq t j hj k).symm).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The chosen target map is the original cell inclusion under the actual next-stage comparison. -/
@[reassoc]
theorem targetCell_comparison (k : cells t j hj) :
    targetCell t j hj k ≫ comparison t (some (Order.succ j)) = (c.attachCells j hj).cell k.1 := by
  dsimp only [targetCell]
  rw [Category.assoc, Category.assoc, inclusion_comparison, (t (witnessPiece t j hj k)).cell_eq]
  rw [← Category.assoc, eqToHom_trans]
  exact (cell_congr j hj k.1 _ (witnessCell_eq t j hj k).symm).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Every selected cell retains its exact original attaching square in the actual union. -/
theorem cell_square (h : EffectiveCofibrations C) (k : cells t j hj) :
    sourceCell t j hj k ≫ (F t).map (homOfLE (Order.le_succ j)) =
      d.I.homFamily (cellLabel t j hj k) ≫ targetCell t j hj k := by
  let _ : Mono (comparison t (some (Order.succ j))) :=
    h.mono_of_cofibration _ (stageComparisonCofibration t h (Order.succ j))
  apply (cancel_mono (comparison t (some (Order.succ j)))).1
  rw [Category.assoc, map_comparison, ← Category.assoc, sourceCell_comparison t j hj h,
    Category.assoc, targetCell_comparison]
  exact boundary_cell d c j hj k.1

/-- The actual selected original domains use their working-size source cofan. -/
abbrev sourceCofan : Cofan (fun k : cells t j hj => (cellLabel t j hj k).1.left) :=
  colimit.cocone (Discrete.functor (fun k : cells t j hj => (cellLabel t j hj k).1.left))

/-- The actual selected original codomains use their working-size target cofan. -/
abbrev targetCofan : Cofan (fun k : cells t j hj => (cellLabel t j hj k).1.right) :=
  colimit.cocone (Discrete.functor (fun k : cells t j hj => (cellLabel t j hj k).1.right))

/-- The original selected I arrows give the literal coproduct attaching arrow. -/
def cellMap : (sourceCofan t j hj).pt ⟶ (targetCofan t j hj).pt :=
  (colimit.isColimit _).desc
    (Cofan.mk _ (fun k => d.I.homFamily (cellLabel t j hj k) ≫ (targetCofan t j hj).inj k))

@[reassoc]
theorem cellMap_inj (k : cells t j hj) :
    (sourceCofan t j hj).inj k ≫ cellMap t j hj =
      d.I.homFamily (cellLabel t j hj k) ≫ (targetCofan t j hj).inj k :=
  (colimit.isColimit (Discrete.functor
    (fun k : cells t j hj => (cellLabel t j hj k).1.left))).fac
      (Cofan.mk _ (fun k => d.I.homFamily (cellLabel t j hj k) ≫ (targetCofan t j hj).inj k)) ⟨k⟩

/-- The unchanged actual source maps combine through their original source cofan. -/
def sourceMap : (sourceCofan t j hj).pt ⟶ obj t (some j) :=
  (colimit.isColimit _).desc (Cofan.mk _ (sourceCell t j hj))

/-- The unchanged actual target cell maps combine through their original target cofan. -/
def targetMap : (targetCofan t j hj).pt ⟶ obj t (some (Order.succ j)) :=
  (colimit.isColimit _).desc (Cofan.mk _ (targetCell t j hj))

@[reassoc]
theorem sourceMap_inj (k : cells t j hj) :
    (sourceCofan t j hj).inj k ≫ sourceMap t j hj = sourceCell t j hj k :=
  (colimit.isColimit (Discrete.functor
    (fun k : cells t j hj => (cellLabel t j hj k).1.left))).fac
      (Cofan.mk _ (sourceCell t j hj)) ⟨k⟩

@[reassoc]
theorem targetMap_inj (k : cells t j hj) :
    (targetCofan t j hj).inj k ≫ targetMap t j hj = targetCell t j hj k :=
  (colimit.isColimit (Discrete.functor
    (fun k : cells t j hj => (cellLabel t j hj k).1.right))).fac
      (Cofan.mk _ (targetCell t j hj)) ⟨k⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The entire original selected-cell cofans satisfy the actual original union square. -/
theorem attaching_square (h : EffectiveCofibrations C) :
    sourceMap t j hj ≫ (F t).map (homOfLE (Order.le_succ j)) =
      cellMap t j hj ≫ targetMap t j hj := by
  apply (colimit.isColimit (Discrete.functor
    (fun k : cells t j hj => (cellLabel t j hj k).1.left))).hom_ext
  intro k
  change ((sourceCofan t j hj).inj k.as) ≫
    (sourceMap t j hj ≫ (F t).map (homOfLE (Order.le_succ j))) =
      (sourceCofan t j hj).inj k.as ≫ (cellMap t j hj ≫ targetMap t j hj)
  rw [← Category.assoc, sourceMap_inj t j hj k.as,
    ← Category.assoc, cellMap_inj t j hj k.as, Category.assoc, targetMap_inj t j hj k.as]
  exact cell_square t j hj h k.as

/-- Every supplied piece cell selects its literal original union occurrence. -/
abbrev familyOccurrence (i : I) (a : ((t i).complex.attachCells j hj).ι) : cells t j hj :=
  ⟨(t i).cellIndex j hj a, ⟨i, a, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Every original witness gives the same union attaching-domain map. -/
theorem sourceCell_family (h : EffectiveCofibrations C) (i : I)
    (a : ((t i).complex.attachCells j hj).ι) :
    eqToHom (congrArg (fun p : d.I.toSet => p.1.left) ((t i).label_eq j hj a)) ≫
      sourceCell t j hj (familyOccurrence t j hj i a) =
        boundary d (t i).complex j hj a ≫ inclusion t i (some j) := by
  let _ : Mono (comparison t (some j)) := h.mono_of_cofibration _ (stageComparisonCofibration t h j)
  apply (cancel_mono (comparison t (some j))).1
  rw [Category.assoc, sourceCell_comparison t j hj h, Category.assoc, inclusion_comparison]
  exact (subcomplexBoundary d c h (t i) j hj a).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Every original witness gives the same union target-cell map. -/
theorem targetCell_family (h : EffectiveCofibrations C) (i : I)
    (a : ((t i).complex.attachCells j hj).ι) :
    eqToHom (congrArg (fun p : d.I.toSet => p.1.right) ((t i).label_eq j hj a)) ≫
      targetCell t j hj (familyOccurrence t j hj i a) =
        ((t i).complex.attachCells j hj).cell a ≫ inclusion t i (some (Order.succ j)) := by
  let _ : Mono (comparison t (some (Order.succ j))) :=
    h.mono_of_cofibration _ (stageComparisonCofibration t h (Order.succ j))
  apply (cancel_mono (comparison t (some (Order.succ j)))).1
  rw [Category.assoc, targetCell_comparison t j hj, Category.assoc, inclusion_comparison]
  exact ((t i).cell_eq j hj a).symm

variable (s : PushoutCocone (sourceMap t j hj) (cellMap t j hj))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- An arbitrary pushout test cocone retains each original selected cell square. -/
theorem testCell_square (k : cells t j hj) :
    sourceCell t j hj k ≫ s.inl =
      d.I.homFamily (cellLabel t j hj k) ≫ (targetCofan t j hj).inj k ≫ s.inr := by
  have h := congrArg (fun q => (sourceCofan t j hj).inj k ≫ q) s.condition
  rw [← Category.assoc, sourceMap_inj t j hj k,
    ← Category.assoc, cellMap_inj t j hj k, Category.assoc] at h
  exact h

/-- Original piece cells map through their same original selected target summand. -/
def pieceStepCell (i : I) (a : ((t i).complex.attachCells j hj).ι) :
    (((t i).complex.attachCells j hj).π a).1.right ⟶ s.pt :=
  eqToHom (congrArg (fun p : d.I.toSet => p.1.right) ((t i).label_eq j hj a)) ≫
    (targetCofan t j hj).inj (familyOccurrence t j hj i a) ≫ s.inr

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The original piece attaching boundary agrees in every test cocone. -/
theorem pieceStepCell_boundary (h : EffectiveCofibrations C) (i : I)
    (a : ((t i).complex.attachCells j hj).ι) :
    boundary d (t i).complex j hj a ≫ (inclusion t i (some j) ≫ s.inl) =
      d.I.homFamily (((t i).complex.attachCells j hj).π a) ≫ pieceStepCell t j hj s i a := by
  rw [← Category.assoc, ← sourceCell_family t j hj h i a, Category.assoc, testCell_square]
  dsimp only [pieceStepCell]
  rw [← Category.assoc, ← generatorTransport d _ _ ((t i).label_eq j hj a), Category.assoc]

/-- The actual original target cofan combines the test values of all piece cells. -/
def pieceStepCofanMap (i : I) : ((t i).complex.attachCells j hj).cofan₂.pt ⟶ s.pt :=
  ((t i).complex.attachCells j hj).isColimit₂.desc (Cofan.mk _ (pieceStepCell t j hj s i))

@[reassoc]
theorem pieceStepCofanMap_inj (i : I) (a : ((t i).complex.attachCells j hj).ι) :
    ((t i).complex.attachCells j hj).cofan₂.inj a ≫ pieceStepCofanMap t j hj s i =
      pieceStepCell t j hj s i a :=
  ((t i).complex.attachCells j hj).isColimit₂.fac (Cofan.mk _ (pieceStepCell t j hj s i)) ⟨a⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Each original piece pushout supplies its actual next-stage test map. -/
def pieceStepMap (h : EffectiveCofibrations C) (i : I) :
    (t i).complex.F.obj (Order.succ j) ⟶ s.pt := by
  refine ((t i).complex.attachCells j hj).isPushout.desc
    (inclusion t i (some j) ≫ s.inl) (pieceStepCofanMap t j hj s i) ?_
  apply ((t i).complex.attachCells j hj).isColimit₁.hom_ext
  intro a
  change ((t i).complex.attachCells j hj).cofan₁.inj a.as ≫
      (((t i).complex.attachCells j hj).g₁ ≫ (inclusion t i (some j) ≫ s.inl)) =
    ((t i).complex.attachCells j hj).cofan₁.inj a.as ≫
      (((t i).complex.attachCells j hj).m ≫ pieceStepCofanMap t j hj s i)
  calc
    _ = boundary d (t i).complex j hj a.as ≫ (inclusion t i (some j) ≫ s.inl) := by
      dsimp only [boundary]
      simp only [Category.assoc]
    _ = d.I.homFamily (((t i).complex.attachCells j hj).π a.as) ≫
        pieceStepCell t j hj s i a.as := pieceStepCell_boundary t j hj s h i a.as
    _ = (d.I.homFamily (((t i).complex.attachCells j hj).π a.as) ≫
        ((t i).complex.attachCells j hj).cofan₂.inj a.as) ≫ pieceStepCofanMap t j hj s i := by
      rw [Category.assoc, pieceStepCofanMap_inj]
    _ = (((t i).complex.attachCells j hj).cofan₁.inj a.as ≫
        ((t i).complex.attachCells j hj).m) ≫ pieceStepCofanMap t j hj s i :=
      congrArg (fun z => z ≫ pieceStepCofanMap t j hj s i)
        (((t i).complex.attachCells j hj).hm a.as).symm
    _ = _ := Category.assoc _ _ _

@[reassoc]
theorem pieceStepMap_stage (h : EffectiveCofibrations C) (i : I) :
    (t i).complex.F.map (homOfLE (Order.le_succ j)) ≫ pieceStepMap t j hj s h i =
      inclusion t i (some j) ≫ s.inl := by
  simp only [pieceStepMap, IsPushout.inl_desc]

@[reassoc]
theorem pieceStepMap_cell (h : EffectiveCofibrations C) (i : I)
    (a : ((t i).complex.attachCells j hj).ι) :
    ((t i).complex.attachCells j hj).cell a ≫ pieceStepMap t j hj s h i =
      pieceStepCell t j hj s i a := by
  rw [AttachCells.cell, Category.assoc]
  simp only [pieceStepMap, IsPushout.inr_desc]
  exact pieceStepCofanMap_inj t j hj s i a

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Every test piece map preserves the same original common root. -/
theorem pieceStepMap_root (h : EffectiveCofibrations C) (i : I) :
    pieceRoot t i (some (Order.succ j)) ≫ pieceStepMap t j hj s h i = root t (some j) ≫ s.inl := by
  change (t i).complex.rootAtStage (Order.succ j) ≫ pieceStepMap t j hj s h i = _
  rw [← (t i).complex.rootAtStage_map (homOfLE (Order.le_succ j)),
    Category.assoc, pieceStepMap_stage, ← Category.assoc]
  exact congrArg (fun z => z ≫ s.inl) (pieceRoot_inclusion t i (some j))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Earlier original cells retain their actual earlier-stage test maps. -/
theorem pieceStepMap_before_cell (h : EffectiveCofibrations C) (i : I) (z : (t i).complex.Cells)
    (hz : before (some (Order.succ j)) ((t i).originalCell z))
    (hzj : before (some j) ((t i).originalCell z)) :
    pieceCell t i z (some (Order.succ j)) hz ≫ pieceStepMap t j hj s h i =
      pieceCell t i z (some j) hzj ≫ inclusion t i (some j) ≫ s.inl := by
  change (t i).originalCellAtStage z (Order.succ j) hz ≫ pieceStepMap t j hj s h i =
    (t i).originalCellAtStage z j hzj ≫ inclusion t i (some j) ≫ s.inl
  rw [← (t i).originalCellAtStage_map z hzj (homOfLE (Order.le_succ j)),
    Category.assoc, pieceStepMap_stage]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- A current original cell uses exactly its own original union target summand. -/
theorem pieceStepMap_current_cell (h : EffectiveCofibrations C) (i : I)
    (a : ((t i).complex.attachCells j hj).ι) :
    pieceCell t i ⟨j, hj, a⟩ (some (Order.succ j)) (Order.lt_succ_of_not_isMax hj) ≫
        pieceStepMap t j hj s h i =
      (targetCofan t j hj).inj (familyOccurrence t j hj i a) ≫ s.inr := by
  change (eqToHom (congrArg (fun p : d.I.toSet => p.1.right) ((t i).label_eq j hj a).symm) ≫
    (((t i).complex.attachCells j hj).cell a ≫ (t i).complex.F.map (𝟙 (Order.succ j)))) ≫
      pieceStepMap t j hj s h i = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id,
    Category.assoc, pieceStepMap_cell]
  dsimp only [pieceStepCell]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private theorem targetCofan_inj_congr (k k' : cells t j hj) (e : k = k') :
    (targetCofan t j hj).inj k =
      eqToHom (congrArg (fun z : cells t j hj => (cellLabel t j hj z).1.right) e) ≫
        (targetCofan t j hj).inj k' := by
  cases e
  rw [eqToHom_refl, Category.id_comp]

/-- The actual next-stage piece maps and common root form the test gluing cocone. -/
def stepCoconeMap (h : EffectiveCofibrations C) (i : Option I) :
    (index t (some (Order.succ j))).right i ⟶ s.pt :=
  match i with
  | none => root t (some j) ≫ s.inl
  | some i => pieceStepMap t j hj s h i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The actual test maps respect both earlier and current shared original cells. -/
theorem stepCoconeCondition (h : EffectiveCofibrations C) (z : (shape t (some (Order.succ j))).L) :
    (index t (some (Order.succ j))).fst z ≫ stepCoconeMap t j hj s h
        ((shape t (some (Order.succ j))).fst z) =
      (index t (some (Order.succ j))).snd z ≫ stepCoconeMap t j hj s h
        ((shape t (some (Order.succ j))).snd z) := by
  cases z with
  | inl i =>
    change 𝟙 X ≫ (root t (some j) ≫ s.inl) =
      pieceRoot t i (some (Order.succ j)) ≫ pieceStepMap t j hj s h i
    rw [Category.id_comp]
    exact (pieceStepMap_root t j hj s h i).symm
  | inr z =>
    rcases z with ⟨i, i', ⟨a, ha, k⟩, ⟨b, hb, k'⟩, same, hba, hbb⟩
    have hstage : a = b := congrArg (fun z : c.Cells => z.j) same
    have hle : a ≤ j := (Order.lt_succ_iff_of_not_isMax hj).mp hba
    by_cases hlt : a < j
    · have hlt' : b < j := hstage ▸ hlt
      change pieceCell t i ⟨a, ha, k⟩ (some (Order.succ j)) hba ≫
          pieceStepMap t j hj s h i =
        (eqToHom (congrArg (fun z : c.Cells => z.i.1.right) same) ≫
          pieceCell t i' ⟨b, hb, k'⟩ (some (Order.succ j)) hbb) ≫ pieceStepMap t j hj s h i'
      rw [pieceStepMap_before_cell t j hj s h i ⟨a, ha, k⟩ hba hlt,
        Category.assoc, pieceStepMap_before_cell t j hj s h i' ⟨b, hb, k'⟩ hbb hlt']
      simpa only [Category.assoc] using congrArg (fun q => q ≫ s.inl)
        (sharedCell_inclusion t (some j)
          { left := i, right := i', leftCell := ⟨a, ha, k⟩, rightCell := ⟨b, hb, k'⟩,
            same := same, leftBefore := hlt, rightBefore := hlt' })
    · have haj : a = j := le_antisymm hle (le_of_not_gt hlt)
      subst a
      subst b
      have ek : (t i).cellIndex j hj k = (t i').cellIndex j hj k' := by
        change ({ j := j, hj := hj, k := (t i).cellIndex j hj k } : c.Cells) =
          ({ j := j, hj := hj, k := (t i').cellIndex j hj k' } : c.Cells) at same
        injection same
      change pieceCell t i ⟨j, hj, k⟩ (some (Order.succ j)) hba ≫ pieceStepMap t j hj s h i =
        (eqToHom (congrArg (fun z : c.Cells => z.i.1.right) same) ≫
          pieceCell t i' ⟨j, hj, k'⟩ (some (Order.succ j)) hbb) ≫ pieceStepMap t j hj s h i'
      rw [pieceStepMap_current_cell, Category.assoc, pieceStepMap_current_cell]
      have e : familyOccurrence t j hj i k = familyOccurrence t j hj i' k' := Subtype.ext ek
      have hi : (targetCofan t j hj).inj (familyOccurrence t j hj i k) =
          eqToHom (congrArg (fun z : cells t j hj => (cellLabel t j hj z).1.right) e) ≫
            (targetCofan t j hj).inj (familyOccurrence t j hj i' k') := by
        exact targetCofan_inj_congr t j hj _ _ e
      simpa only [Category.assoc] using congrArg (fun q => q ≫ s.inr) hi

/-- Every test pushout cocone descends through the actual original next-stage union. -/
def stepDesc (h : EffectiveCofibrations C) : obj t (some (Order.succ j)) ⟶ s.pt :=
  Multicoequalizer.desc (index t (some (Order.succ j))) _
    (stepCoconeMap t j hj s h) (stepCoconeCondition t j hj s h)

@[reassoc]
theorem stepDesc_root (h : EffectiveCofibrations C) :
    root t (some (Order.succ j)) ≫ stepDesc t j hj s h = root t (some j) ≫ s.inl :=
  Multicoequalizer.π_desc (index t (some (Order.succ j))) _ _ _ none

@[reassoc]
theorem stepDesc_piece (h : EffectiveCofibrations C) (i : I) :
    inclusion t i (some (Order.succ j)) ≫ stepDesc t j hj s h = pieceStepMap t j hj s h i :=
  Multicoequalizer.π_desc (index t (some (Order.succ j))) _ _ _ (some i)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The actual next-stage descender keeps the supplied source-stage map. -/
@[reassoc]
theorem stepDesc_stage (h : EffectiveCofibrations C) :
    (F t).map (homOfLE (Order.le_succ j)) ≫ stepDesc t j hj s h = s.inl := by
  apply hom_ext t (some j)
  · rw [← Category.assoc, root_map, stepDesc_root]
  · intro i
    rw [← Category.assoc, inclusion_map, Category.assoc, stepDesc_piece]
    exact pieceStepMap_stage t j hj s h i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Every original selected target summand retains the test cocone value. -/
@[reassoc]
theorem stepDesc_cell (h : EffectiveCofibrations C) (k : cells t j hj) :
    targetCell t j hj k ≫ stepDesc t j hj s h = (targetCofan t j hj).inj k ≫ s.inr := by
  obtain ⟨i, a, ek⟩ := k.2
  have e : familyOccurrence t j hj i a = k := Subtype.ext ek
  subst k
  apply (cancel_epi (eqToHom (congrArg (fun p : d.I.toSet => p.1.right)
    ((t i).label_eq j hj a)))).1
  rw [← Category.assoc, targetCell_family t j hj h i a,
    Category.assoc, stepDesc_piece, pieceStepMap_cell]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The complete actual original target cofan retains the test target map. -/
@[reassoc]
theorem stepDesc_target (h : EffectiveCofibrations C) :
    targetMap t j hj ≫ stepDesc t j hj s h = s.inr := by
  apply (colimit.isColimit (Discrete.functor
    (fun k : cells t j hj => (cellLabel t j hj k).1.right))).hom_ext
  intro k
  change (targetCofan t j hj).inj k.as ≫ (targetMap t j hj ≫ stepDesc t j hj s h) =
    (targetCofan t j hj).inj k.as ≫ s.inr
  rw [← Category.assoc, targetMap_inj t j hj k.as, stepDesc_cell]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The source stage and every original selected target cell determine the
actual next-stage descender uniquely. -/
theorem stepDesc_unique (h : EffectiveCofibrations C) (m : obj t (some (Order.succ j)) ⟶ s.pt)
    (hm₀ : (F t).map (homOfLE (Order.le_succ j)) ≫ m = s.inl)
    (hm₁ : targetMap t j hj ≫ m = s.inr) : m = stepDesc t j hj s h := by
  have hmCell (k : cells t j hj) :
      targetCell t j hj k ≫ m = (targetCofan t j hj).inj k ≫ s.inr := by
    rw [← targetMap_inj t j hj k, Category.assoc, hm₁]
  apply hom_ext t (some (Order.succ j))
  · rw [stepDesc_root]
    calc
      root t (some (Order.succ j)) ≫ m =
          (root t (some j) ≫ (F t).map (homOfLE (Order.le_succ j))) ≫ m :=
        congrArg (fun z => z ≫ m) (root_map t (some j) (some (Order.succ j)) (Order.le_succ j)).symm
      _ = root t (some j) ≫ s.inl := by rw [Category.assoc, hm₀]
  · intro i
    rw [stepDesc_piece]
    apply ((t i).complex.attachCells j hj).hom_ext
    · rw [← Category.assoc, ← inclusion_map t i (some j) (some (Order.succ j)) (Order.le_succ j),
        Category.assoc, hm₀, pieceStepMap_stage]
    · intro a
      rw [← Category.assoc, ← targetCell_family t j hj h i a,
        Category.assoc, hmCell, pieceStepMap_cell]
      rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The actual union successor is the pushout of the selected original I cells. -/
theorem attachingIsPushout (h : EffectiveCofibrations C) :
    IsPushout (sourceMap t j hj) (cellMap t j hj)
      ((F t).map (homOfLE (Order.le_succ j))) (targetMap t j hj) :=
  IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (attaching_square t j hj h)
    (fun s => stepDesc t j hj s h) (fun s => stepDesc_stage t j hj s h)
    (fun s => stepDesc_target t j hj s h)
    (fun s m hm₀ hm₁ => stepDesc_unique t j hj s h m hm₀ hm₁))

/-- All chosen original cells, their unchanged generating labels, and their
actual original maps form the union attaching data. -/
abbrev attachCells (h : EffectiveCofibrations C) :
    AttachCells.{w} d.I.homFamily ((F t).map (homOfLE (Order.le_succ j))) where
  ι := cells t j hj
  π := cellLabel t j hj
  cofan₁ := sourceCofan t j hj
  cofan₂ := targetCofan t j hj
  isColimit₁ := colimit.isColimit _
  isColimit₂ := colimit.isColimit _
  m := cellMap t j hj
  hm := cellMap_inj t j hj
  g₁ := sourceMap t j hj
  g₂ := targetMap t j hj
  isPushout := attachingIsPushout t j hj h

end OriginalAttachments

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The union bottom keeps the original root as its actual inverse map. -/
abbrev botIso (h : EffectiveCofibrations C) : (F t).obj ⊥ ≅ X := by
  let b : obj t (some ⊥) ⟶ X := comparison t (some ⊥) ≫ c.isoBot.hom
  letI : Mono (comparison t (some ⊥)) :=
    h.mono_of_cofibration _ (stageComparisonCofibration t h ⊥)
  letI : Mono b := inferInstance
  have hb : root t (some ⊥) ≫ b = 𝟙 X := by
    dsimp only [b]
    rw [← Category.assoc, root_comparison]
    change (c.isoBot.inv ≫ c.F.map (𝟙 (⊥ : O))) ≫ c.isoBot.hom = 𝟙 X
    rw [c.F.map_id, Category.comp_id, c.isoBot.inv_hom_id]
  refine ⟨b, root t (some ⊥), ?_, hb⟩
  apply (cancel_mono b).1
  rw [Category.assoc, hb, Category.comp_id, Category.id_comp]

/-- The union is an actual relative I-cell history on the unchanged
original ordinal, with exactly the selected original cell occurrences. -/
abbrev complex (h : EffectiveCofibrations C) :
    RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) (root t none) where
  F := F t
  isoBot := botIso t h
  isWellOrderContinuous := wellOrderContinuous t
  incl := (endpointCocone t).ι
  isColimit := endpointIsColimit t
  fac := root_map t (some ⊥) none trivial
  attachCells j hj := attachCells t j hj h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- This is the genuine union subcomplex, preserving the original root,
ordinal, generating arrows, selected occurrences and endpoint cocones. -/
abbrev unionSubcomplex (h : EffectiveCofibrations C) : CellularSubcomplex c where
  endpoint := obj t none
  hom := root t none
  inclusion := comparison t none
  complex := complex t h
  comparison :=
    { app j := comparison t (some j)
      naturality j k g := map_comparison t (some j) (some k) (leOfHom g) }
  comparison_bot := by
    change root t (some ⊥) ≫ comparison t (some ⊥) = c.isoBot.inv
    rw [root_comparison]
    change c.isoBot.inv ≫ c.F.map (𝟙 (⊥ : O)) = c.isoBot.inv
    rw [c.F.map_id, Category.comp_id]
  comparison_endpoint j := map_comparison t (some j) none trivial
  cellIndex j hj := ⟨Subtype.val, Subtype.val_injective⟩
  label_eq j hj k := rfl
  cell_eq j hj k := by
    change cells t j hj at k
    change ((targetCofan t j hj).inj k ≫ targetMap t j hj) ≫
        comparison t (some (Order.succ j)) = 𝟙 _ ≫ (c.attachCells j hj).cell k.1
    rw [targetMap_inj t j hj k, targetCell_comparison, Category.id_comp]

/-- Each original input is a genuine subcomplex of the actual union,
retaining its entire original history and occurrence embedding. -/
def pieceSubcomplex (h : EffectiveCofibrations C) (i : I) : CellularSubcomplex (complex t h) where
  endpoint := (t i).endpoint
  hom := (t i).hom
  inclusion := inclusion t i none
  complex := (t i).complex
  comparison :=
    { app j := inclusion t i (some j)
      naturality j k g := (inclusion_map t i (some j) (some k) (leOfHom g)).symm }
  comparison_bot := by
    change (t i).complex.isoBot.inv ≫ inclusion t i (some ⊥) = root t (some ⊥)
    simpa only [pieceRoot, RelativeCellComplex.rootAtStage, homOfLE_refl,
      CategoryTheory.Functor.map_id, Category.comp_id] using pieceRoot_inclusion t i (some ⊥)
  comparison_endpoint j := (inclusion_map t i (some j) none trivial).symm
  cellIndex j hj :=
    { toFun a := familyOccurrence t j hj i a
      inj' a b hab := (t i).cellIndex j hj |>.injective (congrArg Subtype.val hab) }
  label_eq j hj a := (t i).label_eq j hj a
  cell_eq j hj a := by
    change ((t i).complex.attachCells j hj).cell a ≫ inclusion t i (some (Order.succ j)) =
      eqToHom (congrArg (fun p : d.I.toSet => p.1.right) ((t i).label_eq j hj a)) ≫
        ((targetCofan t j hj).inj (familyOccurrence t j hj i a) ≫ targetMap t j hj)
    rw [targetMap_inj]
    exact (targetCell_family t j hj h i a).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The union selects exactly the union of the original occurrence supports. -/
theorem union_support (h : EffectiveCofibrations C) :
    (unionSubcomplex t h).support = ⋃ i : I, (t i).support := by
  ext a
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨i, k, hk⟩ := b.k.2
    apply Set.mem_iUnion.mpr
    refine ⟨i, ⟨⟨b.j, b.hj, k⟩, ?_⟩⟩
    exact (congrArg (fun k => ({ j := b.j, hj := b.hj, k := k } : c.Cells)) hk).trans hb
  · intro ha
    obtain ⟨i, b, hb⟩ := Set.mem_iUnion.mp ha
    refine ⟨⟨b.j, b.hj, familyOccurrence t b.j b.hj i b.k⟩, ?_⟩
    exact hb

/-- The exact number of original union cells is bounded by the sum of the
actual original input cell counts. -/
theorem union_cells_cardinal_le (h : EffectiveCofibrations C) :
    Cardinal.mk (complex t h).Cells ≤
      Cardinal.sum (fun i : I => Cardinal.mk (t i).complex.Cells) := by
  change Cardinal.mk (unionSubcomplex t h).complex.Cells ≤ _
  rw [← (unionSubcomplex t h).support_cardinal, union_support]
  simpa only [CellularSubcomplex.support_cardinal] using
    (Cardinal.mk_iUnion_le_sum_mk (f := fun i : I => (t i).support))

end HomotopicalAlgebra.EffectiveCellularUnion
