/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenReplacementCoherence
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Original representatives of the chosen derived Hom equivalence

Every derived Hom morphism has a representative with the chosen Q source
and R target. The full forward and inverse Hom functions act by the
original adjunct functions on these representatives, retaining the original
q and r inverses. No fibrancy or cofibrancy of the original objects is needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uC uD vC vD

open CategoryTheory

namespace HomotopicalAlgebra.ChosenReplacementHomComparison

open ChosenReplacementDerivedAdjunction ChosenReplacementCoherence

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]
  (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := D))

/-- The composite `(rightComparison adj r).app (r.R.obj Y) ≫ (right adj r).map
((targetReplacementIso r Y).inv)` is the identity on the image of `Y` under `projection D ⋙
right adj r`. -/
theorem right_comparison_inverse_cancel (Y : D) :
    (rightComparison adj r).app (r.R.obj Y) ≫
        (right adj r).map ((targetReplacementIso r Y).inv) =
      𝟙 ((right adj r).obj ((projection D).obj Y)) := by
  let i := targetReplacementIso r Y
  have h : (right adj r).map i.hom = (rightComparison adj r).app (r.R.obj Y) :=
    right_map_r adj r Y
  have h₀ : (rightComparison adj r).app (r.R.obj Y) ≫ (right adj r).map i.inv =
      (right adj r).map i.hom ≫ (right adj r).map i.inv :=
    congrArg (fun k => k ≫ (right adj r).map i.inv) h.symm
  have h₁ : (right adj r).map i.hom ≫ (right adj r).map i.inv =
      (right adj r).map (i.hom ≫ i.inv) := ((right adj r).map_comp _ _).symm
  have h₂ : (right adj r).map (i.hom ≫ i.inv) = (right adj r).map (𝟙 _) :=
    congrArg (fun k => (right adj r).map k) i.hom_inv_id
  exact h₀.trans (h₁.trans (h₂.trans ((right adj r).map_id _)))

/-- For `f : L.obj (q.Q.obj X) ⟶ r.R.obj Y`, the chosen derived adjunct of `(projection D).map f
≫ (targetReplacementIso r Y).inv` is `(sourceReplacementIso q X).inv ≫ (projection C).map
(adj.homEquiv (q.Q.obj X) (r.R.obj Y) f)`. -/
theorem homEquiv_replacement_map (X : C) (Y : D)
    (f : L.obj (q.Q.obj X) ⟶ r.R.obj Y) :
    (chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y)
        ((projection D).map f ≫ (targetReplacementIso r Y).inv) =
      (sourceReplacementIso q X).inv ≫
        (projection C).map (adj.homEquiv (q.Q.obj X) (r.R.obj Y) f) := by
  let e := chosenAdjunction adj q r
  let i := sourceReplacementIso q X
  let j := targetReplacementIso r Y
  let k : (left adj q).obj ((projection C).obj X) ⟶ (projection D).obj Y :=
    (projection D).map f ≫ j.inv
  let a : (left adj q).obj ((projection C).obj (q.Q.obj X)) ⟶
      (projection D).obj (r.R.obj Y) :=
    (leftComparison adj q).app (q.Q.obj X) ≫ (projection D).map f
  let b : (projection C).obj (q.Q.obj X) ⟶ (right adj r).obj ((projection D).obj Y) :=
    (projection C).map (adj.homEquiv (q.Q.obj X) (r.R.obj Y) f)
  have hInput : (left adj q).map i.hom ≫ k = a ≫ j.inv :=
    (congrArg (fun h : (left adj q).obj ((projection C).obj (q.Q.obj X)) ⟶
        (left adj q).obj ((projection C).obj X) => h ≫ k) (left_map_q adj q X)).trans
      (Category.assoc _ _ _).symm
  have h₀ : i.hom ≫ e.homEquiv ((projection C).obj X) ((projection D).obj Y) k =
      e.homEquiv ((projection C).obj (q.Q.obj X)) ((projection D).obj Y)
        ((left adj q).map i.hom ≫ k) := (e.homEquiv_naturality_left i.hom k).symm
  have h₁ : e.homEquiv ((projection C).obj (q.Q.obj X)) ((projection D).obj Y)
        ((left adj q).map i.hom ≫ k) =
      e.homEquiv ((projection C).obj (q.Q.obj X)) ((projection D).obj Y) (a ≫ j.inv) :=
    congrArg (e.homEquiv ((projection C).obj (q.Q.obj X)) ((projection D).obj Y)) hInput
  have h₂ : e.homEquiv ((projection C).obj (q.Q.obj X)) ((projection D).obj Y)
        (a ≫ j.inv) =
      e.homEquiv ((projection C).obj (q.Q.obj X)) ((projection D).obj (r.R.obj Y)) a ≫
        (right adj r).map j.inv := e.homEquiv_naturality_right a j.inv
  have h₃ :
      e.homEquiv ((projection C).obj (q.Q.obj X)) ((projection D).obj (r.R.obj Y)) a ≫
          (right adj r).map j.inv =
        (b ≫ (rightComparison adj r).app (r.R.obj Y)) ≫ (right adj r).map j.inv :=
    congrArg (fun h => h ≫ (right adj r).map j.inv)
      (homEquiv_source_map adj q r (q.Q.obj X) (r.R.obj Y) f)
  have h₄ : (b ≫ (rightComparison adj r).app (r.R.obj Y)) ≫
        (right adj r).map j.inv = b :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun h => b ≫ h) (right_comparison_inverse_cancel adj r Y)).trans
        (Category.comp_id b))
  have h : i.hom ≫ e.homEquiv ((projection C).obj X) ((projection D).obj Y) k = b :=
    h₀.trans (h₁.trans (h₂.trans (h₃.trans h₄)))
  have hi : e.homEquiv ((projection C).obj X) ((projection D).obj Y) k =
      (i.inv ≫ i.hom) ≫ e.homEquiv ((projection C).obj X) ((projection D).obj Y) k :=
    (Category.id_comp _).symm.trans
      (congrArg (fun z => z ≫ e.homEquiv ((projection C).obj X) ((projection D).obj Y) k)
        i.inv_hom_id.symm)
  exact hi.trans ((Category.assoc _ _ _).trans (congrArg (fun z => i.inv ≫ z) h))

/-- For `g : q.Q.obj X ⟶ R.obj (r.R.obj Y)`, the inverse chosen derived adjunct of
`(sourceReplacementIso q X).inv ≫ (projection C).map g` is `(projection D).map ((adj.homEquiv
(q.Q.obj X) (r.R.obj Y)).symm g) ≫ (targetReplacementIso r Y).inv`. -/
theorem homEquiv_replacement_map_symm (X : C) (Y : D)
    (g : q.Q.obj X ⟶ R.obj (r.R.obj Y)) :
    ((chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y)).symm
        ((sourceReplacementIso q X).inv ≫ (projection C).map g) =
      (projection D).map ((adj.homEquiv (q.Q.obj X) (r.R.obj Y)).symm g) ≫
        (targetReplacementIso r Y).inv := by
  let e := (chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y)
  apply e.injective
  have h := homEquiv_replacement_map adj q r X Y
    ((adj.homEquiv (q.Q.obj X) (r.R.obj Y)).symm g)
  have hg := congrArg (fun z => (sourceReplacementIso q X).inv ≫ (projection C).map z)
    ((adj.homEquiv (q.Q.obj X) (r.R.obj Y)).apply_symm_apply g)
  exact (e.apply_symm_apply _).trans (h.trans hg).symm

/-- Every `k : (left adj q).obj ((projection C).obj X) ⟶ (projection D).obj Y` equals
`(projection D).map f ≫ (targetReplacementIso r Y).inv` for some `f : L.obj (q.Q.obj X) ⟶
r.R.obj Y`. -/
theorem left_morphism_represented (X : C) (Y : D)
    (k : (left adj q).obj ((projection C).obj X) ⟶ (projection D).obj Y) :
    ∃ f : L.obj (q.Q.obj X) ⟶ r.R.obj Y,
      k = (projection D).map f ≫ (targetReplacementIso r Y).inv := by
  let : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let : IsCofibrant (L.obj (q.Q.obj X)) :=
    Adjunction.IsQuillenAdjunction.preservesCofibrantObjects (adj := adj) inferInstance
  let : IsFibrant (r.R.obj Y) := r.r_fibrant Y
  let i := targetReplacementIso r Y
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (projection D)
    (L.obj (q.Q.obj X)) (r.R.obj Y) (k ≫ i.hom)
  refine ⟨f, ?_⟩
  have h₀ : (projection D).map f ≫ i.inv = (k ≫ i.hom) ≫ i.inv :=
    congrArg (fun h => h ≫ i.inv) hf
  have h₁ : (k ≫ i.hom) ≫ i.inv = k :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun h => k ≫ h) i.hom_inv_id).trans (Category.comp_id k))
  exact (h₀.trans h₁).symm

/-- Every `k : (projection C).obj X ⟶ (right adj r).obj ((projection D).obj Y)` equals
`(sourceReplacementIso q X).inv ≫ (projection C).map g` for some `g : q.Q.obj X ⟶ R.obj (r.R.obj
Y)`. -/
theorem right_morphism_represented (X : C) (Y : D)
    (k : (projection C).obj X ⟶ (right adj r).obj ((projection D).obj Y)) :
    ∃ g : q.Q.obj X ⟶ R.obj (r.R.obj Y),
      k = (sourceReplacementIso q X).inv ≫ (projection C).map g := by
  let : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let : IsFibrant (r.R.obj Y) := r.r_fibrant Y
  let : IsFibrant (R.obj (r.R.obj Y)) :=
    Adjunction.IsQuillenAdjunction.preservesFibrantObjects (adj := adj) inferInstance
  let i := sourceReplacementIso q X
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (projection C)
    (q.Q.obj X) (R.obj (r.R.obj Y)) (i.hom ≫ k)
  refine ⟨g, ?_⟩
  have h₀ : i.inv ≫ (projection C).map g = i.inv ≫ (i.hom ≫ k) :=
    congrArg (fun h => i.inv ≫ h) hg
  have h₁ : i.inv ≫ (i.hom ≫ k) = k :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun h => h ≫ k) i.inv_hom_id).trans (Category.id_comp k))
  exact (h₀.trans h₁).symm

/-- For every left derived Hom arrow `k` at the images of `X` and `Y`, there is `f : L.obj
(q.Q.obj X) ⟶ r.R.obj Y` with `k = (projection D).map f ≫ (targetReplacementIso r Y).inv`. Its
chosen derived adjunct equals `(sourceReplacementIso q X).inv ≫ (projection C).map (adj.homEquiv
(q.Q.obj X) (r.R.obj Y) f)`. -/
theorem homEquiv_all_left (X : C) (Y : D)
    (k : (left adj q).obj ((projection C).obj X) ⟶ (projection D).obj Y) :
    ∃ f : L.obj (q.Q.obj X) ⟶ r.R.obj Y,
      k = (projection D).map f ≫ (targetReplacementIso r Y).inv ∧
        (chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y) k =
          (sourceReplacementIso q X).inv ≫
            (projection C).map (adj.homEquiv (q.Q.obj X) (r.R.obj Y) f) := by
  obtain ⟨f, hf⟩ := left_morphism_represented adj q r X Y k
  exact ⟨f, hf, (congrArg ((chosenAdjunction adj q r).homEquiv
      ((projection C).obj X) ((projection D).obj Y))
    hf).trans (homEquiv_replacement_map adj q r X Y f)⟩

/-- For every right derived Hom arrow `k` at the images of `X` and `Y`, there is `g : q.Q.obj X
⟶ R.obj (r.R.obj Y)` with `k = (sourceReplacementIso q X).inv ≫ (projection C).map g`. Its
inverse chosen derived adjunct equals `(projection D).map ((adj.homEquiv (q.Q.obj X) (r.R.obj
Y)).symm g) ≫ (targetReplacementIso r Y).inv`. -/
theorem homEquiv_all_right (X : C) (Y : D)
    (k : (projection C).obj X ⟶ (right adj r).obj ((projection D).obj Y)) :
    ∃ g : q.Q.obj X ⟶ R.obj (r.R.obj Y),
      k = (sourceReplacementIso q X).inv ≫ (projection C).map g ∧
        ((chosenAdjunction adj q r).homEquiv
            ((projection C).obj X) ((projection D).obj Y)).symm k =
          (projection D).map ((adj.homEquiv (q.Q.obj X) (r.R.obj Y)).symm g) ≫
            (targetReplacementIso r Y).inv := by
  obtain ⟨g, hg⟩ := right_morphism_represented adj q r X Y k
  exact ⟨g, hg, (congrArg ((chosenAdjunction adj q r).homEquiv
      ((projection C).obj X) ((projection D).obj Y)).symm
    hg).trans (homEquiv_replacement_map_symm adj q r X Y g)⟩

end HomotopicalAlgebra.ChosenReplacementHomComparison
