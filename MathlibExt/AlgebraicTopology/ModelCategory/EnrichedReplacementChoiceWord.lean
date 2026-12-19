/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceNaturality

/-!
# The two-variable full Hom word for a change of replacements

After acting on both localized generators with the first replacements, change both choices
and read in the second Hom coordinates. The result on the entire original Hom object is
precomposition by `Q₂.map f ≫ q₂` and postcomposition by `r₂ ≫ R₂.map g`. These are the actual
maps, not a comparison specified only on ordinary elements. No compatibility with composition
in independently constructed enrichments is assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceNaturality

open ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open CategoryTheory.Enriched.BivariantHomChange

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  (q₁ q₂ : CofibrantReplacementData (C := C)) (r₁ r₂ : FibrantReplacementData (C := C))
  (h : HomClassCompatibility (V := V) (C := C))

local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

/-- In the second coordinates, the simultaneous source and target actions followed by the
actual choice comparison are the literal full-Hom word in the second replacements. -/
theorem originalToDerived_choice_twoVariable_word {X₀ X Y Y₁ : C} (f : X₀ ⟶ X) (g : Y ⟶ Y₁) :
    ((originalToDerived q₁ r₁ h).app (op X)).app Y ≫
      ((derived q₁ r₁ h).map ((γC).map f).op).app ((γC).obj Y) ≫
      ((derived q₁ r₁ h).obj (op ((γC).obj X₀))).map ((γC).map g) ≫
      ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op ((γC).obj X₀))).app ((γC).obj Y₁) ≫
      (valueIso q₂ r₂ h X₀ Y₁).hom =
    (γV).map (eHomWhiskerRight V (q₂.Q.map f ≫ q₂.q.app X) Y ≫
      eHomWhiskerLeft V (q₂.Q.obj X₀) (r₂.r.app Y ≫ r₂.R.map g)) := by
  let N := originalToDerived q₁ r₁ h
  let start : (γV).obj (X ⟶[V] Y) ⟶
      ((derived q₁ r₁ h).obj (op ((γC).obj X))).obj ((γC).obj Y) := (N.app (op X)).app Y
  let finish₁ : (γV).obj (X₀ ⟶[V] Y₁) ⟶
      ((derived q₁ r₁ h).obj (op ((γC).obj X₀))).obj ((γC).obj Y₁) := (N.app (op X₀)).app Y₁
  let finish₂ : (γV).obj (X₀ ⟶[V] Y₁) ⟶
      ((derived q₂ r₂ h).obj (op ((γC).obj X₀))).obj ((γC).obj Y₁) :=
    ((originalToDerived q₂ r₂ h).app (op X₀)).app Y₁
  let pre := eHomWhiskerRight V f Y
  let post := eHomWhiskerLeft V X₀ g
  let source := ((derived q₁ r₁ h).map ((γC).map f).op).app ((γC).obj Y)
  let target := ((derived q₁ r₁ h).obj (op ((γC).obj X₀))).map ((γC).map g)
  let compare :=
    ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op ((γC).obj X₀))).app ((γC).obj Y₁)
  let coord := valueIso q₂ r₂ h X₀ Y₁
  let replace := component (V := V) q₂.q r₂.r X₀ Y₁
  let pair : ((op X, Y) : Cᵒᵖ × C) ⟶ (op X₀, Y₁) := (f.op, g)
  have move : ((γV).map pre ≫ (γV).map post) ≫ finish₁ = start ≫ (source ≫ target) :=
    (uncurry.map N).naturality pair
  have choose : finish₁ ≫ compare = finish₂ := congrArg (fun t => (t.app (op X₀)).app Y₁)
    (originalToDerived_choice q₁ q₂ r₁ r₂ h)
  have readback : finish₂ ≫ coord.hom = (γV).map replace := by
    change ((γV).map replace ≫ coord.inv) ≫ coord.hom = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k => (γV).map replace ≫ k) coord.inv_hom_id).trans (Category.comp_id _))
  let qAt : q₂.Q.obj X₀ ⟶ X₀ := q₂.q.app X₀
  let rAt : Y₁ ⟶ r₂.R.obj Y₁ := r₂.r.app Y₁
  have qs : q₂.Q.map f ≫ q₂.q.app X = qAt ≫ f := q₂.q.naturality f
  have rt : g ≫ rAt = r₂.r.app Y ≫ r₂.R.map g := r₂.r.naturality g
  have word : (pre ≫ post) ≫ replace =
      eHomWhiskerRight V (q₂.Q.map f ≫ q₂.q.app X) Y ≫
        eHomWhiskerLeft V (q₂.Q.obj X₀) (r₂.r.app Y ≫ r₂.R.map g) := by
    change (eHomWhiskerRight V f Y ≫ eHomWhiskerLeft V X₀ g) ≫
      (eHomWhiskerRight V qAt Y₁ ≫ eHomWhiskerLeft V (q₂.Q.obj X₀) rAt) = _
    rw [Category.assoc, eHom_whisker_exchange_assoc V qAt g,
      ← eHomWhiskerRight_comp_assoc V qAt f Y,
      ← eHomWhiskerLeft_comp V (q₂.Q.obj X₀) g rAt, ← qs, rt]
  change start ≫ source ≫ target ≫ compare ≫ coord.hom = _
  calc
    _ = (start ≫ (source ≫ target)) ≫ compare ≫ coord.hom := by simp only [Category.assoc]
    _ = (((γV).map pre ≫ (γV).map post) ≫ finish₁) ≫ compare ≫ coord.hom :=
      congrArg (fun k => k ≫ compare ≫ coord.hom) move.symm
    _ = ((γV).map pre ≫ (γV).map post) ≫ (finish₁ ≫ compare) ≫ coord.hom := by
      simp only [Category.assoc]
    _ = ((γV).map pre ≫ (γV).map post) ≫ (finish₂ ≫ coord.hom) :=
      congrArg (fun k => ((γV).map pre ≫ (γV).map post) ≫ k ≫ coord.hom) choose
    _ = ((γV).map pre ≫ (γV).map post) ≫ (γV).map replace :=
      congrArg (fun k => ((γV).map pre ≫ (γV).map post) ≫ k) readback
    _ = (γV).map ((pre ≫ post) ≫ replace) :=
      (congrArg (fun k => k ≫ (γV).map replace) ((γV).map_comp pre post).symm).trans
        ((γV).map_comp (pre ≫ post) replace).symm
    _ = _ := congrArg (γV).map word

end HomotopicalAlgebra.EnrichedReplacementChoiceNaturality
