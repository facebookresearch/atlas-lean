/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementOuterComposition
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions

/-!
# The actual weak middle span on generalized elements

Without a cofibrancy or fibrancy assumption on the middle object, apply its chosen
counit to one input, compose in the first enrichment, and change choices. The result
is also computed by the literal two legs of `Y ← QY → R(QY)` in the second enrichment,
including the inverse of the earned middle precomposition isomorphism.
-/

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory MonoidalCategory Opposite HomotopicalAlgebra
open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open EnrichedReplacementChoiceNaturality EnrichedHomClassesFromAdjunctions

namespace MathlibExtTest.EnrichedReplacementArbitraryMiddle

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)

variable (d : PointsetData (V := V) (C := C))
  (q q₂ : CofibrantReplacementData (C := C)) (r r₂ : FibrantReplacementData (C := C))

local notation "h" => compatibility d

private abbrev value (X Y : C) : HV := ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y)
private abbrev post (X : C) {Y Y' : C} (f : Y ⟶ Y') :=
  ((derived q r h).obj (op ((γC).obj X))).map ((γC).map f)
private abbrev pre {Y Y' : C} (f : Y ⟶ Y') (Z : C) :=
  ((derived q r h).map ((γC).map f).op).app ((γC).obj Z)
private abbrev chosen (X Y Z : C) :=
  @eComp HV _ _ HC (enrichment q r h) ((γC).obj X) ((γC).obj Y) ((γC).obj Z)
private abbrev cmp (X Z : C) :=
  ((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj X))).app ((γC).obj Z)

private abbrev middleReplacement (Y : C) := (BifibrantEnrichedHomComparison.bifibrant q r).obj Y

private def cornerPre (Y Z : C) :
    value d q₂ r₂ (middleReplacement q r Y) Z ≅ value d q₂ r₂ (q.Q.obj Y) Z := by
  let f : q.Q.obj Y ⟶ middleReplacement q r Y := r.r.app (q.Q.obj Y)
  let : IsIso ((γC).map f) := Localization.inverts γC (weakEquivalences C) f
    (r.r_trivialCofibration (q.Q.obj Y)).2
  let : IsIso (pre d q₂ r₂ f Z) := by dsimp only [pre]; infer_instance
  exact asIso (pre d q₂ r₂ f Z)

private theorem middle_inputs (X Z : C) {Y Y' : C} (f : Y ⟶ Y') {M N : HV}
    (a : M ⟶ value d q r X Y) (b : N ⟶ value d q r Y' Z) :
    ((a ≫ post d q r X f) ⊗ₘ b) ≫ chosen d q r X Y' Z =
      (a ⊗ₘ (b ≫ pre d q r f Z)) ≫ chosen d q r X Y Z := by
  simpa only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id] using
    congrArg (fun k => (a ⊗ₘ b) ≫ k) (chosenComposition_middle q r h X Z f)

-- The right-hand side is the actual q/r-coordinate readback, not another abstract comp law.
example (X Y Z : C) {M N : HV}
    (a : M ⟶ value d q r X (q.Q.obj Y)) (b : N ⟶ value d q r Y Z) :
    ((a ≫ post d q r X (q.q.app Y)) ⊗ₘ b) ≫ chosen d q r X Y Z ≫ cmp d q q₂ r r₂ X Z =
      ((a ≫ cmp d q q₂ r r₂ X (q.Q.obj Y) ≫ post d q₂ r₂ X (r.r.app (q.Q.obj Y))) ⊗ₘ
        (b ≫ cmp d q q₂ r r₂ Y Z ≫ pre d q₂ r₂ (q.q.app Y) Z ≫
          (cornerPre d q q₂ r r₂ Y Z).inv)) ≫ chosen d q₂ r₂ X (middleReplacement q r Y) Z := by
  let Yc := q.Q.obj Y
  let Yb := middleReplacement q r Y
  let p : Yc ⟶ Y := q.q.app Y
  let i : Yc ⟶ Yb := r.r.app Yc
  let θ := cmp d q q₂ r r₂
  let pc₁ := post d q r X p
  let pc₂ := post d q₂ r₂ X p
  let toCorner := post d q₂ r₂ X i
  let qRead := pre d q₂ r₂ p Z
  let iRead := pre d q₂ r₂ i Z
  let corner := cornerPre d q q₂ r r₂ Y Z
  let lhs := a ≫ θ X Yc
  let rhs := b ≫ θ Y Z
  let atBase := (rhs ≫ qRead) ≫ corner.inv
  have θ_p : pc₁ ≫ θ X Y = θ X Yc ≫ pc₂ :=
    ((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj X))).naturality ((γC).map p)
  have joined : atBase ≫ iRead = rhs ≫ qRead := by
    change ((rhs ≫ qRead) ≫ corner.inv) ≫ corner.hom = _
    exact (Category.assoc _ _ _).trans ((congrArg ((rhs ≫ qRead) ≫ ·) corner.inv_hom_id).trans
      (Category.comp_id _))
  have comparison := derivedChoiceIso_map_comp q r h q₂ r₂
    ((γC).obj X) ((γC).obj Y) ((γC).obj Z)
  change ((a ≫ pc₁) ⊗ₘ b) ≫ chosen d q r X Y Z ≫ θ X Z = _
  calc
    _ = ((a ≫ pc₁) ⊗ₘ b) ≫ (θ X Y ⊗ₘ θ Y Z) ≫ chosen d q₂ r₂ X Y Z :=
      congrArg (((a ≫ pc₁) ⊗ₘ b) ≫ ·) comparison
    _ = ((lhs ≫ pc₂) ⊗ₘ rhs) ≫ chosen d q₂ r₂ X Y Z := by
      rw [tensorHom_comp_tensorHom_assoc, Category.assoc a, θ_p, ← Category.assoc a]
    _ = (lhs ⊗ₘ (rhs ≫ qRead)) ≫ chosen d q₂ r₂ X Yc Z :=
      middle_inputs d q₂ r₂ X Z p lhs rhs
    _ = (lhs ⊗ₘ (atBase ≫ iRead)) ≫ chosen d q₂ r₂ X Yc Z := by rw [joined]
    _ = ((lhs ≫ toCorner) ⊗ₘ atBase) ≫ chosen d q₂ r₂ X Yb Z :=
      (middle_inputs d q₂ r₂ X Z i lhs atBase).symm
    _ = _ := by
      dsimp only [lhs, atBase, rhs, toCorner, qRead, corner]
      simp only [Category.assoc]
      rfl

#print axioms EnrichedReplacementChoiceNaturality.chosenComposition_middle
#print axioms EnrichedReplacementChoiceNaturality.derivedChoiceIso_map_comp

end MathlibExtTest.EnrichedReplacementArbitraryMiddle
