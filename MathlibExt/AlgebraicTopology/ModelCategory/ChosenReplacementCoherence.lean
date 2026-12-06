/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenReplacementDerivedAdjunction
public import Mathlib.AlgebraicTopology.ModelCategory.RightHomotopy

/-!
# Coherence of the two original replacement paths

The two Q paths are homotopic by lifting a good cylinder through the
original trivial fibration. The dual R paths lift through the original
trivial cofibration into a good path object. Quillen Brown preservation
identifies their images in the canonical localizations.

These equalities determine the chosen derived unit and counit on arbitrary
objects, with the original q and r inverses and the original adjunction maps.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uC uD vC vD

open CategoryTheory Limits

namespace HomotopicalAlgebra.ChosenReplacementCoherence

open ChosenReplacementDerivedAdjunction

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]

/-- The maps `q.Q.map (q.q.app X)` and `q.q.app (q.Q.obj X)` from `q.Q.obj (q.Q.obj X)` to
`q.Q.obj X` are left homotopic, without any fibrancy hypothesis on `X`. -/
theorem q_iterate_leftHomotopy (q : CofibrantReplacementData (C := C)) (X : C) :
    LeftHomotopyRel (q.Q.map (q.q.app X)) (q.q.app (q.Q.obj X)) := by
  let f : q.Q.obj (q.Q.obj X) ⟶ q.Q.obj X := q.Q.map (q.q.app X)
  let g : q.Q.obj (q.Q.obj X) ⟶ q.Q.obj X := q.q.app (q.Q.obj X)
  let p : q.Q.obj X ⟶ X := q.q.app X
  have hp : f ≫ p = g ≫ p := by
    have h := q.q.naturality p
    change f ≫ p = g ≫ p at h
    exact h
  let : Fibration p := (fibration_iff p).mpr (q.q_trivialFibration X).1
  let : WeakEquivalence p := (weakEquivalence_iff p).mpr (q.q_trivialFibration X).2
  obtain ⟨P, hP⟩ := Cylinder.exists_very_good (q.Q.obj (q.Q.obj X))
  let : P.IsVeryGood := hP
  have sq : CommSq (coprod.desc f g) P.i p (P.π ≫ g ≫ p) := by
    constructor
    apply coprod.hom_ext
    · simpa only [Category.assoc, coprod.inl_desc_assoc, P.inl_i_assoc,
        P.i₀_π_assoc] using hp
    · simp only [coprod.inr_desc_assoc, P.inr_i_assoc, P.i₁_π_assoc]
  refine ⟨P, ⟨{ h := sq.lift, h₀ := ?_, h₁ := ?_ }⟩⟩
  · have h := congrArg (fun k => coprod.inl ≫ k) sq.fac_left
    simpa only [P.inl_i_assoc, coprod.inl_desc, Category.assoc] using h
  · have h := congrArg (fun k => coprod.inr ≫ k) sq.fac_left
    simpa only [P.inr_i_assoc, coprod.inr_desc, Category.assoc] using h

/-- The maps `r.R.map (r.r.app Y)` and `r.r.app (r.R.obj Y)` from `r.R.obj Y` to `r.R.obj
(r.R.obj Y)` are right homotopic, without any cofibrancy hypothesis on `Y`. -/
theorem r_iterate_rightHomotopy (r : FibrantReplacementData (C := D)) (Y : D) :
    RightHomotopyRel (r.R.map (r.r.app Y)) (r.r.app (r.R.obj Y)) := by
  let f : r.R.obj Y ⟶ r.R.obj (r.R.obj Y) := r.R.map (r.r.app Y)
  let g : r.R.obj Y ⟶ r.R.obj (r.R.obj Y) := r.r.app (r.R.obj Y)
  let i : Y ⟶ r.R.obj Y := r.r.app Y
  have hi : i ≫ f = i ≫ g := by
    have h := r.r.naturality i
    change i ≫ g = i ≫ f at h
    exact h.symm
  let : Cofibration i := (cofibration_iff i).mpr (r.r_trivialCofibration Y).1
  let : WeakEquivalence i := (weakEquivalence_iff i).mpr (r.r_trivialCofibration Y).2
  obtain ⟨P, hP⟩ := PathObject.exists_very_good (r.R.obj (r.R.obj Y))
  let : P.IsVeryGood := hP
  have sq : CommSq (i ≫ f ≫ P.ι) i P.p (prod.lift f g) := by
    constructor
    apply prod.hom_ext
    · simp only [Category.assoc, P.p_fst, P.ι_p₀, prod.lift_fst, Category.comp_id]
    · simpa only [Category.assoc, P.p_snd, P.ι_p₁, prod.lift_snd, Category.comp_id] using hi
  refine ⟨P, ⟨{ h := sq.lift, h₀ := ?_, h₁ := ?_ }⟩⟩
  · have h := congrArg (fun k => k ≫ prod.fst) sq.fac_right
    simpa only [Category.assoc, P.p_fst, prod.lift_fst] using h
  · have h := congrArg (fun k => k ≫ prod.snd) sq.fac_right
    simpa only [Category.assoc, P.p_snd, prod.lift_snd] using h

include adj in
/-- If `f` and `g` are left homotopic with cofibrant source, then `(projection D).map (L.map f)
= (projection D).map (L.map g)`. -/
theorem left_image_eq {X : C} [IsCofibrant X] {Y : C} {f g : X ⟶ Y}
    (h : LeftHomotopyRel f g) :
    (projection D).map (L.map f) = (projection D).map (L.map g) := by
  obtain ⟨P, hP, ⟨h⟩⟩ := h.exists_good_cylinder
  let : P.IsGood := hP
  let : WeakEquivalence (L.map P.π) :=
    Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrant (adj := adj) P.π
  let : IsIso ((projection D).map (L.map P.π)) :=
    Localization.inverts (projection D) (weakEquivalences D) _ (mem_weakEquivalences _)
  have hi : (projection D).map (L.map P.i₀) = (projection D).map (L.map P.i₁) := by
    apply (cancel_mono ((projection D).map (L.map P.π))).mp
    simp only [← Functor.map_comp, P.i₀_π, P.i₁_π]
  calc
    _ = (projection D).map (L.map (P.i₀ ≫ h.h)) :=
      (congrArg (fun k => (projection D).map (L.map k)) h.h₀).symm
    _ = (projection D).map (L.map P.i₀) ≫ (projection D).map (L.map h.h) := by
      simp only [Functor.map_comp]
    _ = (projection D).map (L.map P.i₁) ≫ (projection D).map (L.map h.h) :=
      congrArg (fun k => k ≫ (projection D).map (L.map h.h)) hi
    _ = (projection D).map (L.map (P.i₁ ≫ h.h)) := by
      simp only [Functor.map_comp]
    _ = _ := congrArg (fun k => (projection D).map (L.map k)) h.h₁

include adj in
/-- If `f` and `g` are right homotopic with fibrant target, then `(projection C).map (R.map f) =
(projection C).map (R.map g)`. -/
theorem right_image_eq {X : D} {Y : D} [IsFibrant Y] {f g : X ⟶ Y}
    (h : RightHomotopyRel f g) :
    (projection C).map (R.map f) = (projection C).map (R.map g) := by
  obtain ⟨P, hP, ⟨h⟩⟩ := h.exists_good_pathObject
  let : P.IsGood := hP
  let : WeakEquivalence (R.map P.ι) :=
    Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_fibrant (adj := adj) P.ι
  let : IsIso ((projection C).map (R.map P.ι)) :=
    Localization.inverts (projection C) (weakEquivalences C) _ (mem_weakEquivalences _)
  have hp : (projection C).map (R.map P.p₀) = (projection C).map (R.map P.p₁) := by
    apply (cancel_epi ((projection C).map (R.map P.ι))).mp
    simp only [← Functor.map_comp, P.ι_p₀, P.ι_p₁]
  calc
    _ = (projection C).map (R.map (h.h ≫ P.p₀)) :=
      (congrArg (fun k => (projection C).map (R.map k)) h.h₀).symm
    _ = (projection C).map (R.map h.h) ≫ (projection C).map (R.map P.p₀) := by
      simp only [Functor.map_comp]
    _ = (projection C).map (R.map h.h) ≫ (projection C).map (R.map P.p₁) :=
      congrArg (fun k => (projection C).map (R.map h.h) ≫ k) hp
    _ = (projection C).map (R.map (h.h ≫ P.p₁)) := by
      simp only [Functor.map_comp]
    _ = _ := congrArg (fun k => (projection C).map (R.map k)) h.h₁

/-- The image `(left adj q).map ((projection C).map (q.q.app X))` equals `(leftComparison adj
q).app (q.Q.obj X)`. -/
theorem left_map_q (q : CofibrantReplacementData (C := C)) (X : C) :
    (left adj q).map ((projection C).map (q.q.app X)) =
      (leftComparison adj q).app (q.Q.obj X) := by
  let : IsCofibrant (q.Q.obj (q.Q.obj X)) := q.q_cofibrant (q.Q.obj X)
  have h₀ : (left adj q).map ((projection C).map (q.q.app X)) =
      (projection D).map (L.map (q.Q.map (q.q.app X))) := left_map adj q _
  have h₁ : (projection D).map (L.map (q.Q.map (q.q.app X))) =
      (projection D).map (L.map (q.q.app (q.Q.obj X))) :=
    left_image_eq adj (q_iterate_leftHomotopy q X)
  have h₂ : (projection D).map (L.map (q.q.app (q.Q.obj X))) =
      (leftComparison adj q).app (q.Q.obj X) := (leftComparison_app adj q (q.Q.obj X)).symm
  exact h₀.trans (h₁.trans h₂)

/-- The image `(right adj r).map ((projection D).map (r.r.app Y))` equals `(rightComparison adj
r).app (r.R.obj Y)`. -/
theorem right_map_r (r : FibrantReplacementData (C := D)) (Y : D) :
    (right adj r).map ((projection D).map (r.r.app Y)) =
      (rightComparison adj r).app (r.R.obj Y) := by
  let : IsFibrant (r.R.obj (r.R.obj Y)) := r.r_fibrant (r.R.obj Y)
  have h₀ : (right adj r).map ((projection D).map (r.r.app Y)) =
      (projection C).map (R.map (r.R.map (r.r.app Y))) := right_map adj r _
  have h₁ : (projection C).map (R.map (r.R.map (r.r.app Y))) =
      (projection C).map (R.map (r.r.app (r.R.obj Y))) :=
    right_image_eq adj (r_iterate_rightHomotopy r Y)
  have h₂ : (projection C).map (R.map (r.r.app (r.R.obj Y))) =
      (rightComparison adj r).app (r.R.obj Y) := (rightComparison_app adj r (r.R.obj Y)).symm
  exact h₀.trans (h₁.trans h₂)

/-- The isomorphism from the localization image of `q.Q.obj X` to that of `X` with hom
`(projection C).map (q.q.app X)`. -/
def sourceReplacementIso (q : CofibrantReplacementData (C := C)) (X : C) :
    (projection C).obj (q.Q.obj X) ≅ (projection C).obj X := by
  let : IsIso ((projection C).map (q.q.app X)) :=
    Localization.inverts (projection C) (weakEquivalences C) _ (q.q_trivialFibration X).2
  exact asIso ((projection C).map (q.q.app X))

/-- The isomorphism from the localization image of `Y` to that of `r.R.obj Y` with hom
`(projection D).map (r.r.app Y)`. -/
def targetReplacementIso (r : FibrantReplacementData (C := D)) (Y : D) :
    (projection D).obj Y ≅ (projection D).obj (r.R.obj Y) := by
  let : IsIso ((projection D).map (r.r.app Y)) :=
    Localization.inverts (projection D) (weakEquivalences D) _ (r.r_trivialCofibration Y).2
  exact asIso ((projection D).map (r.r.app Y))

/-- The hom of `sourceReplacementIso q X` is `(projection C).map (q.q.app X)`. -/
@[simp]
theorem sourceReplacementIso_hom (q : CofibrantReplacementData (C := C)) (X : C) :
    (sourceReplacementIso q X).hom = (projection C).map (q.q.app X) := rfl

/-- The hom of `targetReplacementIso r Y` is `(projection D).map (r.r.app Y)`. -/
@[simp]
theorem targetReplacementIso_hom (r : FibrantReplacementData (C := D)) (Y : D) :
    (targetReplacementIso r Y).hom = (projection D).map (r.r.app Y) := rfl

variable (q : CofibrantReplacementData (C := C))
  (r : FibrantReplacementData (C := D))

/-- Precompose the chosen derived unit at the image of `X` with `(projection C).map (q.q.app X)`
to get `(projection C).map (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X))))`. -/
theorem unit_q_original_word (X : C) :
    (projection C).map (q.q.app X) ≫
        (chosenAdjunction adj q r).unit.app ((projection C).obj X) =
      (projection C).map
        (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))) := by
  let eta := (chosenAdjunction adj q r).unit.app ((projection C).obj (q.Q.obj X))
  have hc := left_map_q adj q X
  let A := (projection C).obj (q.Q.obj X)
  let B := (right adj r).obj ((left adj q).obj ((projection C).obj X))
  let a : A ⟶ B :=
    eta ≫ (right adj r).map ((left adj q).map ((projection C).map (q.q.app X)))
  let b : A ⟶ B := eta ≫ (right adj r).map ((leftComparison adj q).app (q.Q.obj X))
  let c : A ⟶ B := (projection C).map (adj.unit.app (q.Q.obj X)) ≫
    (rightComparison adj r).app (L.obj (q.Q.obj X))
  let d : A ⟶ B := (projection C).map (adj.unit.app (q.Q.obj X)) ≫
    (projection C).map (R.map (r.r.app (L.obj (q.Q.obj X))))
  have h₀ : (projection C).map (q.q.app X) ≫
      (chosenAdjunction adj q r).unit.app ((projection C).obj X) = a :=
    (chosenAdjunction adj q r).unit.naturality ((projection C).map (q.q.app X))
  have h₁ : a = b :=
    congrArg (fun k : (left adj q).obj A ⟶ (left adj q).obj ((projection C).obj X) =>
      eta ≫ (right adj r).map k) hc
  have h₂ : b = c := unit_fac adj q r (q.Q.obj X)
  have h₃ : c = d :=
    congrArg (fun k : (projection C).obj (R.obj (L.obj (q.Q.obj X))) ⟶ B =>
      (projection C).map (adj.unit.app (q.Q.obj X)) ≫ k)
      (rightComparison_app adj r (L.obj (q.Q.obj X)))
  have h₄ : d = (projection C).map
      (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))) :=
    ((projection C).map_comp _ _).symm
  exact h₀.trans (h₁.trans (h₂.trans (h₃.trans h₄)))

/-- Postcompose the chosen derived counit at the image of `Y` with `(projection D).map (r.r.app
Y)` to get `(projection D).map (L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj
Y))`. -/
theorem counit_r_original_word (Y : D) :
    (chosenAdjunction adj q r).counit.app ((projection D).obj Y) ≫
        (projection D).map (r.r.app Y) =
      (projection D).map
        (L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)) := by
  let epsilon := (chosenAdjunction adj q r).counit.app ((projection D).obj (r.R.obj Y))
  have hc := right_map_r adj r Y
  let A := (left adj q).obj ((right adj r).obj ((projection D).obj Y))
  let B := (projection D).obj (r.R.obj Y)
  let a : A ⟶ B :=
    (left adj q).map ((right adj r).map ((projection D).map (r.r.app Y))) ≫ epsilon
  let b : A ⟶ B := (left adj q).map ((rightComparison adj r).app (r.R.obj Y)) ≫ epsilon
  let c : A ⟶ B := (leftComparison adj q).app (R.obj (r.R.obj Y)) ≫
    (projection D).map (adj.counit.app (r.R.obj Y))
  let d : A ⟶ B := (projection D).map (L.map (q.q.app (R.obj (r.R.obj Y)))) ≫
    (projection D).map (adj.counit.app (r.R.obj Y))
  have h₀ : (chosenAdjunction adj q r).counit.app ((projection D).obj Y) ≫
      (projection D).map (r.r.app Y) = a :=
    ((chosenAdjunction adj q r).counit.naturality ((projection D).map (r.r.app Y))).symm
  have h₁ : a = b :=
    congrArg (fun k : (right adj r).obj ((projection D).obj Y) ⟶
        (right adj r).obj B => (left adj q).map k ≫ epsilon) hc
  have h₂ : b = c := counit_fac adj q r (r.R.obj Y)
  have h₃ : c = d :=
    congrArg (fun k : A ⟶ (projection D).obj (L.obj (R.obj (r.R.obj Y))) =>
      k ≫ (projection D).map (adj.counit.app (r.R.obj Y)))
      (leftComparison_app adj q (R.obj (r.R.obj Y)))
  have h₄ : d = (projection D).map
      (L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)) :=
    ((projection D).map_comp _ _).symm
  exact h₀.trans (h₁.trans (h₂.trans (h₃.trans h₄)))

/-- The chosen derived unit at the image of `X` is `(sourceReplacementIso q X).inv` followed by
`(projection C).map (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X))))`. -/
theorem unit_original_inverse (X : C) :
    (chosenAdjunction adj q r).unit.app ((projection C).obj X) =
      (sourceReplacementIso q X).inv ≫ (projection C).map
        (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))) := by
  let eta := (chosenAdjunction adj q r).unit.app ((projection C).obj X)
  let i := sourceReplacementIso q X
  calc
    _ = 𝟙 _ ≫ eta := (Category.id_comp eta).symm
    _ = (i.inv ≫ i.hom) ≫ eta := congrArg (fun k => k ≫ eta) i.inv_hom_id.symm
    _ = i.inv ≫ (i.hom ≫ eta) := Category.assoc _ _ _
    _ = _ := congrArg (fun k => i.inv ≫ k) (unit_q_original_word adj q r X)

/-- The chosen derived counit at the image of `Y` is `(projection D).map (L.map (q.q.app (R.obj
(r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y))` followed by `(targetReplacementIso r Y).inv`. -/
theorem counit_original_inverse (Y : D) :
    (chosenAdjunction adj q r).counit.app ((projection D).obj Y) =
      (projection D).map
        (L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)) ≫
          (targetReplacementIso r Y).inv := by
  let epsilon := (chosenAdjunction adj q r).counit.app ((projection D).obj Y)
  let i := targetReplacementIso r Y
  calc
    _ = epsilon ≫ 𝟙 _ := (Category.comp_id epsilon).symm
    _ = epsilon ≫ (i.hom ≫ i.inv) := congrArg (fun k => epsilon ≫ k) i.hom_inv_id.symm
    _ = (epsilon ≫ i.hom) ≫ i.inv := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun k => k ≫ i.inv) (counit_r_original_word adj q r Y)

end HomotopicalAlgebra.ChosenReplacementCoherence
