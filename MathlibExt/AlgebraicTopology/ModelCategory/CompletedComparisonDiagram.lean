/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# The colimit of an original comparison diagram after completing its selected part

For `α : F ⟶ G` and a completion cocone `d` on `F`, the stage at `i` is
the literal pushout of `α.app i` and `d.ι.app i`. Original colimit cocones
of `F` and `G` induce the colimit of these stages by a full cocone universal
property. A chosen map from one index to every index identifies the constant
completion legs; ordinal diagrams use their original bottom maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
universe u v uJ vJ
open CategoryTheory Limits
namespace HomotopicalAlgebra.CompletedComparisonDiagram

variable {C : Type u} [Category.{v} C] [HasPushouts C]
  {J : Type uJ} [Category.{vJ} J] {F G : J ⥤ C}
  (α : F ⟶ G) (d : Cocone F)

/-- Each stage completes the selected part using the same original completion cocone. -/
def diagram : J ⥤ C where
  obj i := pushout (α.app i) (d.ι.app i)
  map {i j} f := pushout.map (α.app i) (d.ι.app i) (α.app j) (d.ι.app j)
    (G.map f) (𝟙 d.pt) (F.map f) (α.naturality f).symm
    ((Category.comp_id _).trans (d.w f).symm)
  map_id i := by
    apply pushout.hom_ext <;> simp [pushout.map]
  map_comp f g := by
    apply pushout.hom_ext <;> simp [pushout.map, Category.assoc, Functor.map_comp]

/-- The stage map preserves the original larger-diagram map on its first pushout leg. -/
theorem map_inl {i j : J} (f : i ⟶ j) :
    pushout.inl (α.app i) (d.ι.app i) ≫ (diagram α d).map f =
      G.map f ≫ pushout.inl (α.app j) (d.ι.app j) := by
  dsimp only [diagram, pushout.map]
  rw [pushout.inl_desc]

/-- Every stage map preserves the same completion leg. -/
theorem map_inr {i j : J} (f : i ⟶ j) :
    pushout.inr (α.app i) (d.ι.app i) ≫ (diagram α d).map f =
      pushout.inr (α.app j) (d.ι.app j) := by
  dsimp only [diagram, pushout.map]
  rw [pushout.inr_desc]
  exact Category.id_comp _

variable (a : Cocone F) (ha : IsColimit a) (b : Cocone G)

omit [HasPushouts C] in
def comparisonCocone : Cocone F where
  pt := b.pt
  ι := α ≫ b.ι

omit [HasPushouts C] in
/-- The original comparison of colimits is induced by the complete original cocones. -/
def comparison : a.pt ⟶ b.pt := ha.desc (comparisonCocone α b)

omit [HasPushouts C] in
/-- The completion map is induced by its original whole cocone. -/
def completion : a.pt ⟶ d.pt := ha.desc d

omit [HasPushouts C] in
private theorem comparison_fac (i : J) :
    a.ι.app i ≫ comparison (α := α) (ha := ha) (b := b) = α.app i ≫ b.ι.app i :=
  ha.fac _ i

omit [HasPushouts C] in
private theorem completion_fac (i : J) :
    a.ι.app i ≫ completion (d := d) (ha := ha) = d.ι.app i := ha.fac _ i

theorem cocone_compatibility (i : J) :
    α.app i ≫ (b.ι.app i ≫ pushout.inl (comparison (α := α) (ha := ha) (b := b))
      (completion (d := d) (ha := ha))) =
        d.ι.app i ≫ pushout.inr (comparison (α := α) (ha := ha) (b := b))
          (completion (d := d) (ha := ha)) := by
  calc
    _ = (α.app i ≫ b.ι.app i) ≫ pushout.inl _ _ := (Category.assoc _ _ _).symm
    _ = (a.ι.app i ≫ comparison (α := α) (ha := ha) (b := b)) ≫ pushout.inl _ _ :=
      congrArg (fun q => q ≫ pushout.inl _ _) (comparison_fac
        (a := a) (α := α) (ha := ha) (b := b) i).symm
    _ = a.ι.app i ≫ (comparison (α := α) (ha := ha) (b := b) ≫ pushout.inl _ _) :=
      Category.assoc _ _ _
    _ = a.ι.app i ≫ (completion (d := d) (ha := ha) ≫ pushout.inr _ _) :=
      congrArg (fun q => a.ι.app i ≫ q) (pushout.condition)
    _ = (a.ι.app i ≫ completion (d := d) (ha := ha)) ≫ pushout.inr _ _ :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun q => q ≫ pushout.inr _ _) (completion_fac (a := a) (d := d) (ha := ha) i)

/-- The completed stage cocone retains both original colimit legs. -/
def cocone : Cocone (diagram α d) where
  pt := pushout (comparison (α := α) (ha := ha) (b := b)) (completion (d := d) (ha := ha))
  ι :=
    { app := fun i => pushout.desc (b.ι.app i ≫ pushout.inl _ _) (pushout.inr _ _)
        (cocone_compatibility (a := a) (α := α) (d := d) (ha := ha) (b := b) i)
      naturality := by
        intro i j f
        rw [Functor.const_obj_map]
        apply Eq.trans ?_ (Category.comp_id _).symm
        apply pushout.hom_ext
        · erw [← Category.assoc, map_inl, Category.assoc, pushout.inl_desc]
          erw [← Category.assoc, b.w f, pushout.inl_desc]
        · erw [← Category.assoc, map_inr, pushout.inr_desc, pushout.inr_desc] }

private theorem cocone_inl (i : J) :
    pushout.inl (α.app i) (d.ι.app i) ≫
      (cocone (α := α) (d := d) (ha := ha) (b := b)).ι.app i = b.ι.app i ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

private theorem cocone_inr (i : J) :
    pushout.inr (α.app i) (d.ι.app i) ≫
      (cocone (α := α) (d := d) (ha := ha) (b := b)).ι.app i = pushout.inr _ _ :=
  pushout.inr_desc _ _ _

variable (hb : IsColimit b) (i₀ : J) («from» : ∀ i : J, i₀ ⟶ i)
  (s : Cocone (diagram α d))

def largerCocone : Cocone G where
  pt := s.pt
  ι :=
    { app := fun i => pushout.inl (α.app i) (d.ι.app i) ≫ s.ι.app i
      naturality := by
        intro i j f
        calc
          _ = (G.map f ≫ pushout.inl (α.app j) (d.ι.app j)) ≫ s.ι.app j :=
            (Category.assoc _ _ _).symm
          _ = (pushout.inl (α.app i) (d.ι.app i) ≫ (diagram α d).map f) ≫ s.ι.app j :=
            congrArg (fun k => k ≫ s.ι.app j) (map_inl α d f).symm
          _ = pushout.inl (α.app i) (d.ι.app i) ≫ ((diagram α d).map f ≫ s.ι.app j) :=
            Category.assoc _ _ _
          _ = pushout.inl (α.app i) (d.ι.app i) ≫ s.ι.app i :=
            congrArg (fun k => pushout.inl (α.app i) (d.ι.app i) ≫ k) (s.w f)
          _ = _ := (Category.comp_id _).symm }

def completionLeg : d.pt ⟶ s.pt :=
  pushout.inr (α.app i₀) (d.ι.app i₀) ≫ s.ι.app i₀

include «from» in
private theorem completionLeg_eq (i : J) :
    pushout.inr (α.app i) (d.ι.app i) ≫ s.ι.app i =
      completionLeg (α := α) (d := d) i₀ s := by
  calc
    _ = (pushout.inr (α.app i₀) (d.ι.app i₀) ≫ (diagram α d).map («from» i)) ≫ s.ι.app i :=
      congrArg (fun q => q ≫ s.ι.app i) (map_inr α d («from» i)).symm
    _ = pushout.inr (α.app i₀) (d.ι.app i₀) ≫ ((diagram α d).map («from» i) ≫ s.ι.app i) :=
      Category.assoc _ _ _
    _ = _ := congrArg (fun q => pushout.inr (α.app i₀) (d.ι.app i₀) ≫ q) (s.w («from» i))

def largerDesc : b.pt ⟶ s.pt := hb.desc (largerCocone α d s)

private theorem largerDesc_fac (i : J) :
    b.ι.app i ≫ largerDesc (α := α) (d := d) (b := b) (hb := hb) s =
      pushout.inl (α.app i) (d.ι.app i) ≫ s.ι.app i := hb.fac _ i

include «from» in
theorem desc_compatibility :
    comparison (α := α) (ha := ha) (b := b) ≫ largerDesc (α := α) (d := d) (b := b) (hb := hb) s =
      completion (d := d) (ha := ha) ≫ completionLeg (α := α) (d := d) i₀ s := by
  apply ha.hom_ext
  intro i
  calc
    _ = (a.ι.app i ≫ comparison (α := α) (ha := ha) (b := b)) ≫
        largerDesc (α := α) (d := d) (b := b) (hb := hb) s := (Category.assoc _ _ _).symm
    _ = (α.app i ≫ b.ι.app i) ≫ largerDesc (α := α) (d := d) (b := b) (hb := hb) s :=
      congrArg (fun q => q ≫ largerDesc (α := α) (d := d) (b := b) (hb := hb) s)
        (comparison_fac (a := a) (α := α) (ha := ha) (b := b) i)
    _ = α.app i ≫ (pushout.inl (α.app i) (d.ι.app i) ≫ s.ι.app i) := by
      rw [Category.assoc, largerDesc_fac]
    _ = (α.app i ≫ pushout.inl (α.app i) (d.ι.app i)) ≫ s.ι.app i :=
      (Category.assoc _ _ _).symm
    _ = (d.ι.app i ≫ pushout.inr (α.app i) (d.ι.app i)) ≫ s.ι.app i :=
      congrArg (fun q => q ≫ s.ι.app i) (pushout.condition)
    _ = d.ι.app i ≫ completionLeg (α := α) (d := d) i₀ s := by
      erw [Category.assoc, completionLeg_eq (α := α) (d := d) (i₀ := i₀) («from» := «from»)]
    _ = (a.ι.app i ≫ completion (d := d) (ha := ha)) ≫
        completionLeg (α := α) (d := d) i₀ s :=
      congrArg (fun q => q ≫ completionLeg (α := α) (d := d) i₀ s)
        (completion_fac (a := a) (d := d) (ha := ha) i).symm
    _ = _ := Category.assoc _ _ _

/-- Completed-stage cocones descend using both original colimit universal properties. -/
def desc : (cocone (α := α) (d := d) (ha := ha) (b := b)).pt ⟶ s.pt :=
  pushout.desc (largerDesc (α := α) (d := d) (b := b) (hb := hb) s)
    (completionLeg (α := α) (d := d) i₀ s)
    (desc_compatibility
        (a := a) (α := α) (d := d)
        (b := b) (ha := ha) (hb := hb) (i₀ := i₀) («from» := «from») (s := s))

include «from» in
theorem desc_fac (i : J) :
    (cocone (α := α) (d := d) (ha := ha) (b := b)).ι.app i ≫
      desc (α := α) (d := d)
        (b := b) (ha := ha) (hb := hb) (i₀ := i₀) («from» := «from») (s := s) = s.ι.app i := by
  apply pushout.hom_ext
  · erw [← Category.assoc, cocone_inl, Category.assoc, desc, pushout.inl_desc]
    exact largerDesc_fac (α := α) (d := d) (b := b) (hb := hb) s i
  · erw [← Category.assoc, cocone_inr, desc, pushout.inr_desc]
    exact (completionLeg_eq (α := α) (d := d) (i₀ := i₀) («from» := «from») (s := s) i).symm

/-- The completed comparison stages have the colimit induced by the original whole cocones. -/
def isColimit : IsColimit (cocone (α := α) (d := d) (ha := ha) (b := b)) where
  desc s := desc (α := α) (d := d)
        (b := b) (ha := ha) (hb := hb) (i₀ := i₀) («from» := «from») (s := s)
  fac s i := desc_fac
        (a := a) (α := α) (d := d)
        (b := b) (ha := ha) (hb := hb) (i₀ := i₀) («from» := «from») (s := s) i
  uniq s q h := by
    apply pushout.hom_ext
    · rw [desc, pushout.inl_desc]
      apply hb.hom_ext
      intro i
      refine (Category.assoc _ _ _).symm.trans ?_
      calc
        _ = (pushout.inl (α.app i) (d.ι.app i) ≫
            (cocone (α := α) (d := d) (ha := ha) (b := b)).ι.app i) ≫ q :=
          congrArg (fun r => r ≫ q) (cocone_inl
        (a := a) (α := α) (d := d) (ha := ha) (b := b) i).symm
        _ = pushout.inl (α.app i) (d.ι.app i) ≫ s.ι.app i := by erw [Category.assoc, h i]
        _ = _ := (largerDesc_fac (α := α) (d := d) (b := b) (hb := hb) s i).symm
    · rw [desc, pushout.inr_desc]
      calc
        _ = (pushout.inr (α.app i₀) (d.ι.app i₀) ≫
            (cocone (α := α) (d := d) (ha := ha) (b := b)).ι.app i₀) ≫ q :=
          congrArg (fun r => r ≫ q) (cocone_inr
        (a := a) (α := α) (d := d) (ha := ha) (b := b) i₀).symm
        _ = pushout.inr (α.app i₀) (d.ι.app i₀) ≫ s.ι.app i₀ := by erw [Category.assoc, h i₀]

omit [HasPushouts C] in
/-- Completing a colimit cocone by itself induces the identity of its endpoint. -/
theorem completion_self : completion (d := a) (ha := ha) = 𝟙 a.pt := by
  apply ha.hom_ext
  intro i
  rw [completion_fac, Category.comp_id]

/-- The fully completed comparison has the unchanged larger colimit endpoint. -/
def selfPointIso : (cocone (α := α) (d := a) (ha := ha) (b := b)).pt ≅ b.pt := by
  let η := completion (d := a) (ha := ha)
  letI : IsIso η := by
    change IsIso (completion (d := a) (ha := ha))
    rw [completion_self]
    infer_instance
  exact (asIso (pushout.inl (comparison (α := α) (ha := ha) (b := b)) η)).symm

/-- The endpoint identification retains the original larger-colimit pushout leg. -/
theorem selfPointIso_inv :
    (selfPointIso (α := α) (ha := ha) (b := b)).inv =
      pushout.inl (comparison (α := α) (ha := ha) (b := b)) (completion (d := a) (ha := ha)) :=
  rfl

end HomotopicalAlgebra.CompletedComparisonDiagram
