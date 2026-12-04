/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.ChosenDerivedEnrichedComposition
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceIso
import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementComparisons
import MathlibExt.CategoryTheory.Enriched.HomTransport

/-!
# Chosen derived Hom and replacement comparison clients

These combined imports exercise the generic Hom transport and replacement comparison APIs
alongside the derived mapping bifunctor. The tests use the actual tensor and cotensor data,
check both generators of the localized bifunctor, and trace an original identity point
through the two weak paths defining the replacement comparison.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory Opposite HomotopicalAlgebra
open ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso EnrichedHomClassesFromAdjunctions
open CofibrantReplacementData FibrantReplacementData ReplacementEnrichedHomMap
open CategoryTheory.Enriched.BivariantHomChange

namespace MathlibExtTest.DerivedEnrichedHom

universe uV vV uC vC

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)
local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)

variable (d : PointsetData (V := V) (C := C))
  (q₁ q₂ : CofibrantReplacementData (C := C)) (r₁ r₂ : FibrantReplacementData (C := C))

local notation "h" => compatibility d

example {X X' : C} (f : X ⟶ X') (Y : C) :
    ((derived q₁ r₁ h).map ((γC).map f).op).app ((γC).obj Y) ≫ (valueIso q₁ r₁ h X Y).hom =
      (valueIso q₁ r₁ h X' Y).hom ≫ (γV).map (eHomWhiskerRight V (q₁.Q.map f) (r₁.R.obj Y)) :=
  valueIso_source q₁ r₁ h f Y

example (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    ((derived q₁ r₁ h).obj (op ((γC).obj X))).map ((γC).map g) ≫ (valueIso q₁ r₁ h X Y').hom =
      (valueIso q₁ r₁ h X Y).hom ≫ (γV).map (eHomWhiskerLeft V (q₁.Q.obj X) (r₁.R.map g)) :=
  valueIso_target q₁ r₁ h X g

example (X Y : C) : ((firstPath q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y =
    (γV).map (eHomWhiskerRight V (q₂.q.app (q₁.Q.obj X)) (r₁.R.obj Y) ≫
      eHomWhiskerLeft V (q₂.Q.obj (q₁.Q.obj X)) (r₂.r.app (r₁.R.obj Y))) :=
  firstPath_app q₁ q₂ r₁ r₂ h X Y

example (X Y : C) : ((secondPath q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y =
    (γV).map (eHomWhiskerRight V (q₂.Q.map (q₁.q.app X)) (r₂.R.obj Y) ≫
      eHomWhiskerLeft V (q₂.Q.obj (q₁.Q.obj X)) (r₂.R.map (r₁.r.app Y))) :=
  secondPath_app q₁ q₂ r₁ r₂ h X Y

private theorem rawComparison (X Y : C) :
    (γV).map (homMap q₁.q r₁.r X Y) ≫ ((rawChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y =
      (γV).map (homMap q₂.q r₂.r X Y) := by
  let first : (γV).obj (q₁.Q.obj X ⟶[V] r₁.R.obj Y) ≅
      (γV).obj (q₂.Q.obj (q₁.Q.obj X) ⟶[V] r₂.R.obj (r₁.R.obj Y)) :=
    ((firstPath q₁ q₂ r₁ r₂ h).app (op X)).app Y
  let second : (γV).obj (q₂.Q.obj X ⟶[V] r₂.R.obj Y) ≅
      (γV).obj (q₂.Q.obj (q₁.Q.obj X) ⟶[V] r₂.R.obj (r₁.R.obj Y)) :=
    ((secondPath q₁ q₂ r₁ r₂ h).app (op X)).app Y
  change (γV).map (homMap q₁.q r₁.r X Y) ≫ (first.hom ≫ second.inv) = _
  rw [← Category.assoc, Iso.comp_inv_eq]
  change (γV).map (component q₁.q r₁.r X Y) ≫
      ((change (qComparisonLeft q₁ q₂) (rComparisonLeft r₁ r₂) γV).app (op X)).app Y =
    (γV).map (component q₂.q r₂.r X Y) ≫
      ((change (qComparisonRight q₁ q₂) (rComparisonRight r₁ r₂) γV).app (op X)).app Y
  rw [change_app, change_app]
  let left := component (V := V) (qComparisonLeft q₁ q₂) (rComparisonLeft r₁ r₂) X Y
  let right := component (V := V) (qComparisonRight q₁ q₂) (rComparisonRight r₁ r₂) X Y
  have square : component (V := V) q₁.q r₁.r X Y ≫ left =
      component (V := V) q₂.q r₂.r X Y ≫ right := by
    dsimp only [left, right]
    rw [component_comp, component_comp, Q_comparison_counits q₁ q₂, R_comparison_units r₁ r₂]
  exact (((γV).map_comp _ left).symm.trans (congrArg (γV).map square)).trans
    ((γV).map_comp _ right)

variable [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

private def point (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (X : C) :
    𝟙_ HV ⟶ (γV).obj (q.Q.obj X ⟶[V] r.R.obj X) :=
  Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V (q.q.app X ≫ r.r.app X))

private theorem point_eq (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (X : C) :
    point q r X = (Functor.LaxMonoidal.ε γV ≫ (γV).map (eId V X)) ≫
      (γV).map (homMap q.q r.r X X) := by
  rw [Category.assoc, ← Functor.map_comp, ← eHomEquiv_id, homMap_element]
  have hi : q.q.app X ≫ (𝟙 X ≫ r.r.app X) = q.q.app X ≫ r.r.app X :=
    congrArg (fun k : X ⟶ r.R.obj X => q.q.app X ≫ k) (Category.id_comp
      (show X ⟶ r.R.obj X from r.r.app X))
  exact congrArg (fun k : q.Q.obj X ⟶ r.R.obj X =>
    Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V k)) hi.symm

-- The expected inputs are computed from the original identity, not from either path isomorphism.
private theorem comparisonOnPoint (X : C) :
    (point q₁ r₁ X ≫ (valueIso q₁ r₁ h X X).inv) ≫
        ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op ((γC).obj X))).app ((γC).obj X) =
      point q₂ r₂ X ≫ (valueIso q₂ r₂ h X X).inv := by
  rw [Category.assoc]
  change point q₁ r₁ X ≫ (valueIso q₁ r₁ h X X).inv ≫
    ((Localization.lift₂NatTrans (γC).op γC (weakEquivalences C).op (weakEquivalences C)
      (raw (V := V) q₁ r₁) (raw q₂ r₂) (derived q₁ r₁ h) (derived q₂ r₂ h)
      (rawChoiceIso q₁ q₂ r₁ r₂ h).hom).app ((γC).op.obj (op X))).app ((γC).obj X) = _
  rw [Localization.lift₂NatTrans_app_app]
  change point q₁ r₁ X ≫ (valueIso q₁ r₁ h X X).inv ≫ (valueIso q₁ r₁ h X X).hom ≫
      ((rawChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op X)).app X ≫ (valueIso q₂ r₂ h X X).inv = _
  simp only [Iso.inv_hom_id_assoc, point_eq, Category.assoc]
  let pre := (γV).map (homMap q₁.q r₁.r X X)
  let mor : (γV).obj (q₁.Q.obj X ⟶[V] r₁.R.obj X) ⟶
      (γV).obj (q₂.Q.obj X ⟶[V] r₂.R.obj X) :=
    ((rawChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op X)).app X
  let post : (γV).obj (q₂.Q.obj X ⟶[V] r₂.R.obj X) ⟶
      ((derived q₂ r₂ h).obj (op ((γC).obj X))).obj ((γC).obj X) :=
    (valueIso q₂ r₂ h X X).inv
  exact congrArg (fun k => Functor.LaxMonoidal.ε γV ≫ (γV).map (eId V X) ≫ k)
    ((Category.assoc pre mor post).symm.trans
      (congrArg (fun k => k ≫ post) (rawComparison d q₁ q₂ r₁ r₂ X X)))

private def twistQ (q : CofibrantReplacementData (C := C)) (a : q.Q ≅ q.Q) :
    CofibrantReplacementData (C := C) where
  Q := q.Q
  q := a.hom ≫ q.q
  q_cofibrant := q.q_cofibrant
  q_trivialFibration X := by
    change trivialFibrations C (a.hom.app X ≫ q.q.app X)
    exact (trivialFibrations C).comp_mem _ _ (mem_trivialFibrations _) (q.q_trivialFibration X)

-- A changed counit yields a genuinely distinct choice, not two names for the same record.
example (a : q₁.Q ≅ q₁.Q) (X : C) (different : a.hom.app X ≫ q₁.q.app X ≠ q₁.q.app X) :
    twistQ q₁ a ≠ q₁ ∧
      (point q₁ r₁ X ≫ (valueIso q₁ r₁ h X X).inv) ≫
        ((derivedChoiceIso q₁ (twistQ q₁ a) r₁ r₁ h).hom.app (op ((γC).obj X))).app ((γC).obj X) =
      point (twistQ q₁ a) r₁ X ≫ (valueIso (twistQ q₁ a) r₁ h X X).inv := by
  refine ⟨?_, comparisonOnPoint d q₁ (twistQ q₁ a) r₁ r₁ X⟩
  intro eq
  have sameCounit : ∀ (left right : CofibrantReplacementData (C := C)),
      left = right → HEq left.q right.q := by
    intro left right he
    subst right
    rfl
  exact different (congrArg (fun t : q₁.Q ⟶ 𝟭 C => t.app X)
    (eq_of_heq (sameCounit (twistQ q₁ a) q₁ eq)))

open ChosenDerivedEnrichedComposition BifibrantEnrichedHomComparison in
example (X : HC) :
    @eId HV _ _ HC (enrichment q₁ r₁ h) X =
      Functor.LaxMonoidal.ε γV ≫ (γV).map (eId V ((q₁.Q ⋙ r₁.R).obj (sourceObject X))) ≫
        (homIso q₁ r₁ h X X).inv :=
  identity_formula q₁ r₁ h X

open ChosenDerivedEnrichedComposition in
example (X Y Z : HC) :
    @eComp HV _ _ HC (enrichment q₁ r₁ h) X Y Z =
      ((homIso q₁ r₁ h X Y).hom ⊗ₘ (homIso q₁ r₁ h Y Z).hom) ≫
        Functor.LaxMonoidal.μ γV _ _ ≫ (γV).map (eComp V
          ((q₁.Q ⋙ r₁.R).obj (sourceObject X)) ((q₁.Q ⋙ r₁.R).obj (sourceObject Y))
          ((q₁.Q ⋙ r₁.R).obj (sourceObject Z))) ≫ (homIso q₁ r₁ h X Z).inv :=
  composition_formula q₁ r₁ h X Y Z

end MathlibExtTest.DerivedEnrichedHom
