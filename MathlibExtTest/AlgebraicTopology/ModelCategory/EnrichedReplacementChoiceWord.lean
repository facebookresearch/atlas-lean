/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceWord
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions

/-!
# Full two-variable replacement word clients

The first test changes the actual counit and unit independently and inspects the entire Hom map.
The second test applies both localized generators to an arbitrary original arrow and checks
the result in the second coordinates against the literal counit/arrow/unit word.
-/

set_option autoImplicit false

noncomputable section

universe u v uC vC

open CategoryTheory MonoidalCategory Opposite HomotopicalAlgebra
open ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality
open EnrichedHomClassesFromAdjunctions ReplacementEnrichedHomMap

namespace MathlibExtTest.EnrichedReplacementChoiceWord

section General

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (d : PointsetData (V := V) (C := C)) (q₁ q₂ : CofibrantReplacementData (C := C))
  (r₁ r₂ : FibrantReplacementData (C := C))

local notation "h" => compatibility d

-- The test builds the full path in its actual order, rather than naming the expected word.
private def route {X₀ X Y Y₁ : C} (f : X₀ ⟶ X) (g : Y ⟶ Y₁) :
    (γV).obj (X ⟶[V] Y) ⟶ (γV).obj (q₂.Q.obj X₀ ⟶[V] r₂.R.obj Y₁) :=
  ((originalToDerived q₁ r₁ h).app (op X)).app Y ≫
    ((derived q₁ r₁ h).map ((γC).map f).op).app ((γC).obj Y) ≫
    ((derived q₁ r₁ h).obj (op ((γC).obj X₀))).map ((γC).map g) ≫
    ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op ((γC).obj X₀))).app ((γC).obj Y₁) ≫
    (valueIso q₂ r₂ h X₀ Y₁).hom

private theorem route_literal {X₀ X Y Y₁ : C} (f : X₀ ⟶ X) (g : Y ⟶ Y₁) :
    route d q₁ q₂ r₁ r₂ f g =
      (γV).map (eHomWhiskerRight V (q₂.q.app X₀ ≫ f) Y ≫
        eHomWhiskerLeft V (q₂.Q.obj X₀) (g ≫ r₂.r.app Y₁)) := by
  have source : q₂.Q.map f ≫ q₂.q.app X = q₂.q.app X₀ ≫ f := q₂.q.naturality f
  have target : r₂.r.app Y ≫ r₂.R.map g = g ≫ r₂.r.app Y₁ := (r₂.r.naturality g).symm
  refine (originalToDerived_choice_twoVariable_word q₁ q₂ r₁ r₂ h f g).trans ?_
  exact congrArg (γV).map (congrArg₂ (· ≫ ·)
    (congrArg (fun k : q₂.Q.obj X₀ ⟶ X => eHomWhiskerRight V k Y) source)
    (congrArg (fun k : Y ⟶ r₂.R.obj Y₁ => eHomWhiskerLeft V (q₂.Q.obj X₀) k) target))

private def twistQ (a : q₁.Q ≅ q₁.Q) : CofibrantReplacementData (C := C) where
  Q := q₁.Q
  q := a.hom ≫ q₁.q
  q_cofibrant := q₁.q_cofibrant
  q_trivialFibration X := by
    change trivialFibrations C (a.hom.app X ≫ q₁.q.app X)
    exact (trivialFibrations C).comp_mem _ _ (mem_trivialFibrations _) (q₁.q_trivialFibration X)

private def twistR (b : r₁.R ≅ r₁.R) : FibrantReplacementData (C := C) where
  R := r₁.R
  r := r₁.r ≫ b.hom
  r_fibrant := r₁.r_fibrant
  r_trivialCofibration Y := by
    change trivialCofibrations C (r₁.r.app Y ≫ b.hom.app Y)
    exact (trivialCofibrations C).comp_mem _ _ (r₁.r_trivialCofibration Y)
      (mem_trivialCofibrations _)

-- Each of the two independent twists is witnessed to change its actual replacement map.
example (a : q₁.Q ≅ q₁.Q) (b : r₁.R ≅ r₁.R) {X₀ X Y Y₁ : C}
    (f : X₀ ⟶ X) (g : Y ⟶ Y₁)
    (differentQ : a.hom.app X₀ ≫ q₁.q.app X₀ ≠ q₁.q.app X₀)
    (differentR : r₁.r.app Y₁ ≫ b.hom.app Y₁ ≠ r₁.r.app Y₁) :
    twistQ q₁ a ≠ q₁ ∧ twistR r₁ b ≠ r₁ ∧
    route d q₁ (twistQ q₁ a) r₁ (twistR r₁ b) f g =
      (γV).map (eHomWhiskerRight V (a.hom.app X₀ ≫ q₁.q.app X₀ ≫ f) Y ≫
        eHomWhiskerLeft V (q₁.Q.obj X₀) (g ≫ r₁.r.app Y₁ ≫ b.hom.app Y₁)) := by
  refine ⟨?_, ?_, (route_literal d q₁ (twistQ q₁ a) r₁ (twistR r₁ b) f g).trans ?_⟩
  · intro eq
    have same : ∀ (l r : CofibrantReplacementData (C := C)), l = r → HEq l.q r.q := by
      intro lhs rhs he
      subst rhs
      rfl
    exact differentQ (congrArg (fun t : q₁.Q ⟶ 𝟭 C => t.app X₀)
      (eq_of_heq (same (twistQ q₁ a) q₁ eq)))
  · intro eq
    have same : ∀ (l r : FibrantReplacementData (C := C)), l = r → HEq l.r r.r := by
      intro lhs rhs he
      subst rhs
      rfl
    exact differentR (congrArg (fun t : 𝟭 C ⟶ r₁.R => t.app Y₁)
      (eq_of_heq (same (twistR r₁ b) r₁ eq)))
  · change (γV).map (eHomWhiskerRight V ((a.hom.app X₀ ≫ q₁.q.app X₀) ≫ f) Y ≫
      eHomWhiskerLeft V (q₁.Q.obj X₀) (g ≫ r₁.r.app Y₁ ≫ b.hom.app Y₁)) = _
    exact congrArg (fun k : q₁.Q.obj X₀ ⟶ X => (γV).map (eHomWhiskerRight V k Y ≫
      eHomWhiskerLeft V (q₁.Q.obj X₀) (g ≫ r₁.r.app Y₁ ≫ b.hom.app Y₁))) (Category.assoc _ _ _)

example {X₀ X Y Y₁ : C} (f : X₀ ⟶ X) (m : X ⟶ Y) (g : Y ⟶ Y₁) :
    (γV).map (eHomEquiv V m) ≫ route d q₁ q₂ r₁ r₂ f g =
      (γV).map (eHomEquiv V (q₂.q.app X₀ ≫ (f ≫ m ≫ g) ≫ r₂.r.app Y₁)) := by
  let pre : q₂.Q.obj X₀ ⟶ X := q₂.q.app X₀ ≫ f
  let post : Y ⟶ r₂.R.obj Y₁ := g ≫ r₂.r.app Y₁
  let fullWord := eHomWhiskerRight V pre Y ≫ eHomWhiskerLeft V (q₂.Q.obj X₀) post
  have readback : eHomEquiv V m ≫ fullWord =
      eHomEquiv V (q₂.q.app X₀ ≫ (f ≫ m ≫ g) ≫ r₂.r.app Y₁) := by
    dsimp only [fullWord]
    rw [← Category.assoc, element_whiskerRight, element_whiskerLeft]
    change eHomEquiv V (((q₂.q.app X₀ ≫ f) ≫ m) ≫ (g ≫ r₂.r.app Y₁)) = _
    let qAt : q₂.Q.obj X₀ ⟶ X₀ := q₂.q.app X₀
    let rAt : Y₁ ⟶ r₂.R.obj Y₁ := r₂.r.app Y₁
    change eHomEquiv V (((qAt ≫ f) ≫ m) ≫ (g ≫ rAt)) =
      eHomEquiv V (qAt ≫ (f ≫ m ≫ g) ≫ rAt)
    simp only [Category.assoc]
  exact (congrArg (fun k => (γV).map (eHomEquiv V m) ≫ k)
    (route_literal d q₁ q₂ r₁ r₂ f g)).trans
    (((γV).map_comp _ _).symm.trans (congrArg (γV).map readback))

end General

#print axioms EnrichedReplacementChoiceNaturality.originalToDerived_choice_twoVariable_word

end MathlibExtTest.EnrichedReplacementChoiceWord
