/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.FirstQuadrantFiltrationMaps

public import Mathlib.CategoryTheory.Filtration.Basic
public import MathlibExt.Algebra.Homology.FirstQuadrantFiltration
public import MathlibExt.Algebra.Homology.PartialTotalFunctor

/-!
# Filtration packaging of the canonical partial-total tower

The existing partial-total stages and their monomorphisms into the total complex define
an increasing filtration. This packages the canonical maps as subobjects without a second
stage complex or differential. Degreewise completeness uses the retained-cell retraction
under preadditivity and finite coproducts, without an abelian hypothesis.

The original bounded-coproduct filtration is retained separately in
`HomologicalComplex₂.LegacyCoproduct`, with its original stage objects, maps
and endpoints. No equality between the distinct chosen stage presentations
is postulated; canonical Main definitions remain the primary model.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The partial-total inclusions, packaged as an increasing filtration of the full total. -/
noncomputable def horizontalTotalFiltration :
    CategoryTheory.Filtration (K.total (ComplexShape.down ℕ)) ℕ where
  toMonoOver :=
    { obj := fun p => MonoOver.mk (K.partialTotalι p)
      map := fun {_ _} f => MonoOver.homMk (K.partialTotalMap (leOfHom f))
        (K.partialTotalMap_comp_partialTotalι (leOfHom f))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }

omit [HasZeroObject C] in
/-- The underlying stage diagram is exactly the canonical partial-total functor. -/
@[simp]
theorem horizontalTotalFiltration_diagram_eq :
    (horizontalTotalFiltration K).diagram = K.partialTotalFunctor := by
  rfl

omit [HasZeroObject C] in
/-- The degree-p subobject inclusion is the canonical partial-total inclusion. -/
@[simp]
theorem horizontalTotalFiltration_ι_app (p : ℕ) :
    (horizontalTotalFiltration K).ι.app p = K.partialTotalι p := rfl

omit [HasZeroObject C] in
/-- The packaged natural stage is the canonical partial total. -/
@[simp]
theorem horizontalTotalFiltration_diagram_obj (p : ℕ) :
    (horizontalTotalFiltration K).diagram.obj p = K.partialTotal p := rfl

omit [HasZeroObject C] in
/-- The subobject carrier of each packaged stage is the canonical partial total. -/
@[simp]
theorem horizontalTotalFiltration_toMonoOver_obj_left (p : ℕ) :
    ((horizontalTotalFiltration K).toMonoOver.obj p).obj.left = K.partialTotal p := rfl

omit [HasZeroObject C] in
/-- The packaged transition is the canonical inclusion between partial totals. -/
theorem horizontalTotalFiltration_diagram_map {p q : ℕ} (h : p ≤ q) :
    (horizontalTotalFiltration K).diagram.map (homOfLE h) = K.partialTotalMap h := rfl

/-- Once n≤p, evaluation of the packaged stage inclusion is an isomorphism in degree n. -/
noncomputable def horizontalTotalFiltrationEvalIsoOfLE (p n : ℕ) (h : n ≤ p) :
    ((horizontalTotalFiltration K).obj p).X n ≅ (K.total (ComplexShape.down ℕ)).X n :=
  partialTotalXIsoOfLE K p n h

@[simp]
theorem horizontalTotalFiltrationEvalIsoOfLE_hom (p n : ℕ) (h : n ≤ p) :
    (horizontalTotalFiltrationEvalIsoOfLE K p n h).hom =
      ((horizontalTotalFiltration K).ι.app p).f n := rfl

end HomologicalComplex₂

end

@[expose] public section

open CategoryTheory Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace HomologicalComplex₂.LegacyCoproduct

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ))

/-- Inclusion of a horizontal filtration stage into the total complex. -/
noncomputable def horizontalFilteredTotalComplexToTotal (k : ℕ) :
    horizontalFilteredTotalComplex K k ⟶
      K.total (ComplexShape.down ℕ) where
  f := horizontalFilteredTotalToTotal K k
  comm' := by
    intro n m hnm
    obtain rfl : n = m + 1 := hnm.symm
    exact (horizontalFilteredTotalD_toTotal K k m).symm

noncomputable instance horizontalFilteredTotalComplexToTotal_mono (k : ℕ) :
    Mono (horizontalFilteredTotalComplexToTotal K k) :=
  HomologicalComplex.mono_of_mono_f _ fun n => by
    change Mono (horizontalFilteredTotalToTotal K k n)
    infer_instance

omit [HasZeroObject C] in
@[reassoc (attr := simp)]
theorem horizontalFilteredTotalComplexMap_toTotal
    {k l : ℕ} (h : k ≤ l) :
    horizontalFilteredTotalComplexMap K h ≫
        horizontalFilteredTotalComplexToTotal K l =
      horizontalFilteredTotalComplexToTotal K k := by
  ext n
  exact horizontalFilteredTotalMap_toTotal K h n

/-- The horizontal filtration of a first-quadrant total complex, bundled
using Mathlib's canonical filtration API. -/
noncomputable def horizontalTotalFiltration :
    CategoryTheory.Filtration (K.total (ComplexShape.down ℕ)) ℕ where
  toMonoOver :=
    { obj := fun k => MonoOver.mk
        (horizontalFilteredTotalComplexToTotal K k)
      map := fun {k l} f => MonoOver.homMk
        (horizontalFilteredTotalComplexMap K (leOfHom f))
        (horizontalFilteredTotalComplexMap_toTotal K (leOfHom f))
      map_id := by
        intro k
        apply Subsingleton.elim
      map_comp := by
        intro k l m f g
        apply Subsingleton.elim }

omit [HasZeroObject C] in
@[simp]
theorem horizontalTotalFiltration_diagram_obj (k : ℕ) :
    (horizontalTotalFiltration K).diagram.obj k =
      horizontalFilteredTotalComplex K k :=
  rfl

omit [HasZeroObject C] in
theorem horizontalTotalFiltration_diagram_map
    {k l : ℕ} (h : k ≤ l) :
    (horizontalTotalFiltration K).diagram.map (homOfLE h) =
      horizontalFilteredTotalComplexMap K h :=
  rfl

omit [HasZeroObject C] in
@[simp]
theorem horizontalTotalFiltration_ι_app (k : ℕ) :
    (horizontalTotalFiltration K).ι.app k =
      horizontalFilteredTotalComplexToTotal K k :=
  rfl

/-- In total degree `n`, stage `k` of the canonical filtration is the whole
total degree whenever `n ≤ k`. -/
noncomputable def horizontalTotalFiltrationEvalIsoOfLE
    (k n : ℕ) (h : n ≤ k) :
    ((horizontalTotalFiltration K).obj k).X n ≅
      (K.total (ComplexShape.down ℕ)).X n :=
  horizontalFilteredTotalIsoOfLE K k n h

omit [HasZeroObject C] in
@[simp]
theorem horizontalTotalFiltrationEvalIsoOfLE_hom
    (k n : ℕ) (h : n ≤ k) :
    (horizontalTotalFiltrationEvalIsoOfLE K k n h).hom =
      ((horizontalTotalFiltration K).ι.app k).f n :=
  rfl

end HomologicalComplex₂.LegacyCoproduct

end

namespace HomologicalComplex₂

/-- The original callable retains its bounded-coproduct model. -/
@[reassoc (attr := simp)]
abbrev horizontalFilteredTotalComplexMap_toTotal := @LegacyCoproduct.horizontalFilteredTotalComplexMap_toTotal

/-- The original callable retains its bounded-coproduct model. -/
noncomputable abbrev horizontalFilteredTotalComplexToTotal := @LegacyCoproduct.horizontalFilteredTotalComplexToTotal

/-- The original callable retains its bounded-coproduct model. -/
abbrev horizontalFilteredTotalComplexToTotal_mono := @LegacyCoproduct.horizontalFilteredTotalComplexToTotal_mono

end HomologicalComplex₂


noncomputable section

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasFiniteCoproducts C]
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The original bounded-coproduct complex and the canonical partial total
are isomorphic through their actual maps into the same full total. -/
def horizontalFilteredTotalComplexPartialTotalIso (p : ℕ) :
    horizontalFilteredTotalComplex K p ≅ K.partialTotal p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => horizontalFilteredTotalPartialTotalIso K p n) (by
      intro i j hij
      dsimp only [horizontalFilteredTotalPartialTotalIso]
      letI : IsSplitMono ((K.partialTotalι p).f j) :=
        ⟨⟨partialTotalι_f_splitMono K p j⟩⟩
      apply (cancel_mono ((K.partialTotalι p).f j)).1
      calc
        _ = horizontalFilteredTotalPartialTotalHom K p i ≫
            ((K.partialTotal p).d i j ≫ (K.partialTotalι p).f j) := by
          simp only [Category.assoc]
        _ = horizontalFilteredTotalPartialTotalHom K p i ≫
            ((K.partialTotalι p).f i ≫ (K.total (ComplexShape.down ℕ)).d i j) := by
          rw [(K.partialTotalι p).comm i j]
        _ = (horizontalFilteredTotalPartialTotalHom K p i ≫
            (K.partialTotalι p).f i) ≫ (K.total (ComplexShape.down ℕ)).d i j := by
          simp only [Category.assoc]
        _ = horizontalFilteredTotalToTotal K p i ≫
            (K.total (ComplexShape.down ℕ)).d i j := by
          rw [horizontalFilteredTotalPartialTotalHom_toTotal]
        _ = (horizontalFilteredTotalComplex K p).d i j ≫
            horizontalFilteredTotalToTotal K p j :=
          ((horizontalFilteredTotalComplexToTotal K p).comm i j)
        _ = (horizontalFilteredTotalComplex K p).d i j ≫
            (horizontalFilteredTotalPartialTotalHom K p j ≫ (K.partialTotalι p).f j) := by
          rw [horizontalFilteredTotalPartialTotalHom_toTotal]
        _ = _ := by simp only [Category.assoc])

/-- The chain comparison preserves the original inclusion into the full total. -/
@[reassoc]
theorem horizontalFilteredTotalComplexPartialTotalIso_hom_toTotal (p : ℕ) :
    (horizontalFilteredTotalComplexPartialTotalIso K p).hom ≫ K.partialTotalι p =
      horizontalFilteredTotalComplexToTotal K p := by
  apply HomologicalComplex.Hom.ext
  funext n
  change horizontalFilteredTotalPartialTotalHom K p n ≫ (K.partialTotalι p).f n =
    horizontalFilteredTotalToTotal K p n
  exact horizontalFilteredTotalPartialTotalHom_toTotal K p n

/-- Every original finite stage and transition has its canonical partial-total
comparison, with the same actual inclusion into the full total. -/
def horizontalFilteredTotalComplexPartialTotalNatIso :
    (LegacyCoproduct.horizontalTotalFiltration K).diagram ≅ K.partialTotalFunctor :=
  NatIso.ofComponents (fun p => horizontalFilteredTotalComplexPartialTotalIso K p) (by
    intro p q f
    change horizontalFilteredTotalComplexMap K (leOfHom f) ≫
        (horizontalFilteredTotalComplexPartialTotalIso K q).hom =
      (horizontalFilteredTotalComplexPartialTotalIso K p).hom ≫
        K.partialTotalMap (leOfHom f)
    letI : Mono (K.partialTotalι q) := K.partialTotalι_mono q
    apply (cancel_mono (K.partialTotalι q)).1
    calc
      _ = horizontalFilteredTotalComplexMap K (leOfHom f) ≫
          ((horizontalFilteredTotalComplexPartialTotalIso K q).hom ≫ K.partialTotalι q) := by
        simp only [Category.assoc]
      _ = horizontalFilteredTotalComplexMap K (leOfHom f) ≫
          horizontalFilteredTotalComplexToTotal K q := by
        rw [horizontalFilteredTotalComplexPartialTotalIso_hom_toTotal]
      _ = horizontalFilteredTotalComplexToTotal K p :=
        horizontalFilteredTotalComplexMap_toTotal K (leOfHom f)
      _ = (horizontalFilteredTotalComplexPartialTotalIso K p).hom ≫ K.partialTotalι p :=
        (horizontalFilteredTotalComplexPartialTotalIso_hom_toTotal K p).symm
      _ = (horizontalFilteredTotalComplexPartialTotalIso K p).hom ≫
          (K.partialTotalMap (leOfHom f) ≫ K.partialTotalι q) := by
        rw [K.partialTotalMap_comp_partialTotalι]
      _ = _ := by simp only [Category.assoc])

end HomologicalComplex₂

end
