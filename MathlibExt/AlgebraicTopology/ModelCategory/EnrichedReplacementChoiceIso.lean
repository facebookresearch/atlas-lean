/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ProjectedEnrichedHomChange
public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementComparisons

/-!
# Full enriched Hom invariance under the original separate replacement choices

The original q maps compare Q₂Q₁ with Q₁ and Q₂; the original r maps compare
R₁ and R₂ with R₂R₁. The comparison maps are proved weak from the actual
replacement records. Under `HomClassCompatibility` (the fixed-object SM7
conditions), Brown's lemma makes the two full Hom paths through the common pair
invertible, and the localization universal property
constructs the comparison on both homotopy-category variables. This is a natural
isomorphism of mapping bifunctors; this construction alone does not assert compatibility
with enriched composition for independently constructed choices.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceIso

open CategoryTheory.Enriched.BivariantHomChange
open ChosenEnrichedHomLocalization CofibrantReplacementData FibrantReplacementData

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  (q₁ q₂ : CofibrantReplacementData (C := C))
  (r₁ r₂ : FibrantReplacementData (C := C))

/-- The common Q record has the composite trivial-fibration counit. -/
def commonQC : CofibrantReplacementData (C := C) where
  Q := q₁.Q ⋙ q₂.Q
  q := qComparisonLeft q₁ q₂ ≫ q₁.q
  q_cofibrant := Q_comparison_center_isCofibrant q₁ q₂
  q_trivialFibration X := by
    change trivialFibrations C ((qComparisonLeft q₁ q₂).app X ≫ q₁.q.app X)
    rw [Q_comparison_left_app]
    exact (trivialFibrations C).comp_mem _ _
      (q₂.q_trivialFibration (q₁.Q.obj X)) (q₁.q_trivialFibration X)

/-- The common R record has the composite trivial-cofibration unit. -/
def commonRC : FibrantReplacementData (C := C) where
  R := r₁.R ⋙ r₂.R
  r := r₁.r ≫ rComparisonLeft r₁ r₂
  r_fibrant := R_comparison_center_isFibrant r₁ r₂
  r_trivialCofibration Y := by
    change trivialCofibrations C (r₁.r.app Y ≫ (rComparisonLeft r₁ r₂).app Y)
    rw [R_comparison_left_app]
    exact (trivialCofibrations C).comp_mem _ _
      (r₁.r_trivialCofibration Y) (r₂.r_trivialCofibration (r₁.R.obj Y))

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  [EnrichedOrdinaryCategory V C]

/-- Assume `HomClassCompatibility` (the fixed-object SM7 conditions).
The `Q₁`/`R₁` full Hom bifunctor is isomorphic to the full Hom bifunctor of
the common pair, via the original left comparison maps in the weak
localization of `V`. -/
def firstPath (h : HomClassCompatibility (V := V) (C := C)) :
    raw (V := V) q₁ r₁ ≅ raw (commonQC q₁ q₂) (commonRC r₁ r₂) :=
  ProjectedEnrichedHomChange.iso (qComparisonLeft q₁ q₂) (rComparisonLeft r₁ r₂) h
    q₁.q_cofibrant (commonQC q₁ q₂).q_cofibrant
    r₁.r_fibrant (commonRC r₁ r₂).r_fibrant
    (Q_comparison_left_weak q₁ q₂) (R_comparison_left_weak r₁ r₂)

/-- Assume `HomClassCompatibility` (the fixed-object SM7 conditions).
The `Q₂`/`R₂` full Hom bifunctor is isomorphic to the full Hom bifunctor of
the common pair, via the original right comparison maps in the weak
localization of `V`. -/
def secondPath (h : HomClassCompatibility (V := V) (C := C)) :
    raw (V := V) q₂ r₂ ≅ raw (commonQC q₁ q₂) (commonRC r₁ r₂) :=
  ProjectedEnrichedHomChange.iso (qComparisonRight q₁ q₂) (rComparisonRight r₁ r₂) h
    q₂.q_cofibrant (commonQC q₁ q₂).q_cofibrant
    r₂.r_fibrant (commonRC r₁ r₂).r_fibrant
    (Q_comparison_right_weak q₁ q₂) (R_comparison_right_weak r₁ r₂)

/-- The first path retains q₂ at Q₁X and r₂ at R₁Y on the entire Hom object. -/
theorem firstPath_app (h : HomClassCompatibility (V := V) (C := C)) (X Y : C) :
    ((firstPath q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y =
      (weakEquivalences V).Q.map
        (eHomWhiskerRight V (q₂.q.app (q₁.Q.obj X)) (r₁.R.obj Y) ≫
          eHomWhiskerLeft V ((q₁.Q ⋙ q₂.Q).obj X) (r₂.r.app (r₁.R.obj Y))) := by
  change ((change (qComparisonLeft q₁ q₂) (rComparisonLeft r₁ r₂)
    (weakEquivalences V).Q).app (op X)).app Y = _
  rw [change_app]
  simp only [component, Q_comparison_left_app, R_comparison_left_app]
  rfl

/-- The second path retains the original Q₂(q₁) and R₂(r₁) maps on the entire Hom object. -/
theorem secondPath_app (h : HomClassCompatibility (V := V) (C := C)) (X Y : C) :
    ((secondPath q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y =
      (weakEquivalences V).Q.map
        (eHomWhiskerRight V (q₂.Q.map (q₁.q.app X)) (r₂.R.obj Y) ≫
          eHomWhiskerLeft V ((q₁.Q ⋙ q₂.Q).obj X) (r₂.R.map (r₁.r.app Y))) := by
  change ((change (qComparisonRight q₁ q₂) (rComparisonRight r₁ r₂)
    (weakEquivalences V).Q).app (op X)).app Y = _
  rw [change_app]
  simp only [component, Q_comparison_right_app, R_comparison_right_app]
  rfl

/-- The full Hom replacement-choice comparison is constructed through the common original maps. -/
def rawChoiceIso (h : HomClassCompatibility (V := V) (C := C)) :
    raw (V := V) q₁ r₁ ≅ raw q₂ r₂ :=
  firstPath q₁ q₂ r₁ r₂ h ≪≫ (secondPath q₁ q₂ r₁ r₂ h).symm

/-- The actual raw comparison commutes with the maps from the full original enriched Hom.
Both paths use the replacement counit and unit squares, before descending in either variable. -/
theorem rawChoiceIso_homMap (h : HomClassCompatibility (V := V) (C := C)) (X Y : C) :
    (weakEquivalences V).Q.map (ReplacementEnrichedHomMap.homMap q₁.q r₁.r X Y) ≫
        ((rawChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y =
      (weakEquivalences V).Q.map (ReplacementEnrichedHomMap.homMap q₂.q r₂.r X Y) := by
  let γ := (weakEquivalences V).Q
  let first : γ.obj (q₁.Q.obj X ⟶[V] r₁.R.obj Y) ≅
      γ.obj (q₂.Q.obj (q₁.Q.obj X) ⟶[V] r₂.R.obj (r₁.R.obj Y)) :=
    ((firstPath q₁ q₂ r₁ r₂ h).app (op X)).app Y
  let second : γ.obj (q₂.Q.obj X ⟶[V] r₂.R.obj Y) ≅
      γ.obj (q₂.Q.obj (q₁.Q.obj X) ⟶[V] r₂.R.obj (r₁.R.obj Y)) :=
    ((secondPath q₁ q₂ r₁ r₂ h).app (op X)).app Y
  change γ.map (component q₁.q r₁.r X Y) ≫ (first.hom ≫ second.inv) =
    γ.map (component q₂.q r₂.r X Y)
  rw [← Category.assoc, Iso.comp_inv_eq]
  let left := component (V := V) (qComparisonLeft q₁ q₂) (rComparisonLeft r₁ r₂) X Y
  let right := component (V := V) (qComparisonRight q₁ q₂) (rComparisonRight r₁ r₂) X Y
  have square : component (V := V) q₁.q r₁.r X Y ≫ left =
      component (V := V) q₂.q r₂.r X Y ≫ right := by
    dsimp only [left, right]
    rw [component_comp, component_comp, Q_comparison_counits q₁ q₂, R_comparison_units r₁ r₂]
  exact ((γ.map_comp _ left).symm.trans (congrArg γ.map square)).trans
    (γ.map_comp _ right)

/-- The replacement-choice comparison lifts naturally in both homotopy-category variables. -/
def derivedChoiceIso (h : HomClassCompatibility (V := V) (C := C)) :
    derived q₁ r₁ h ≅ derived q₂ r₂ h :=
  Localization.lift₂NatIso (weakEquivalences C).Q.op (weakEquivalences C).Q
    (weakEquivalences C).op (weakEquivalences C)
    (raw (V := V) q₁ r₁) (raw q₂ r₂)
    (derived q₁ r₁ h) (derived q₂ r₂ h) (rawChoiceIso q₁ q₂ r₁ r₂ h)

end HomotopicalAlgebra.EnrichedReplacementChoiceIso
