/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveBoundaryPoints
public import MathlibExt.CategoryTheory.Monoidal.ComonSkewPrimitiveEquation

/-!
# The pointed differential coalgebra

The integral cochain object has square-zero differential with d(x) = e.
Its coproduct makes g group-like and y, z and e primitive, while the
primitive-equation map sends x to y ⊗ z. The coproduct is the sum of
the two unit insertions, minus the counit times g ⊗ g, plus the
x-coordinate functional times y ⊗ z. These are cochain maps satisfying
the counit and coassociativity identities.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample

local notation "U" => unitComplex
local notation "K" => object

private def point₂ {A B : CochainComplex (ModuleCat.{0} ℤ) ℤ}
    (a : U ⟶ A) (b : U ⟶ B) : U ⟶ A ⊗ B := (λ_ U).inv ≫ (a ⊗ₘ b)
private def rightLeg : K ⟶ K ⊗ K := ComonObj.SkewPrimitives.rightInsertion g
private def leftLeg : K ⟶ K ⊗ K := ComonObj.SkewPrimitives.leftInsertion g
private def groupLeg : K ⟶ K ⊗ K := counit ≫ point₂ g g
private def wordLeg : K ⟶ K ⊗ K := wordFunctional ≫ point₂ y z

/-- The coproduct formed from the two unit insertions and the counit and x-coordinate
corrections. -/
def coproduct : K ⟶ K ⊗ K := rightLeg + leftLeg - groupLeg + wordLeg

private theorem g_coproduct : g ≫ coproduct = point₂ g g := by
  simp only [coproduct, rightLeg, leftLeg, groupLeg, wordLeg,
    Preadditive.comp_add, Preadditive.comp_sub, Category.assoc]
  rw [ComonObj.SkewPrimitives.point_rightInsertion,
    ComonObj.SkewPrimitives.point_leftInsertion,
    ← Category.assoc, g_counit, Category.id_comp,
    ← Category.assoc, g_word, zero_comp]
  dsimp only [point₂]
  abel

private theorem y_coproduct : y ≫ coproduct = point₂ y g + point₂ g y := by
  simp only [coproduct, rightLeg, leftLeg, groupLeg, wordLeg,
    Preadditive.comp_add, Preadditive.comp_sub, Category.assoc]
  rw [ComonObj.SkewPrimitives.point_rightInsertion,
    ComonObj.SkewPrimitives.point_leftInsertion,
    ← Category.assoc, y_counit, zero_comp,
    ← Category.assoc, y_word, zero_comp]
  simp only [sub_zero, add_zero]
  rfl

private theorem z_coproduct : z ≫ coproduct = point₂ z g + point₂ g z := by
  simp only [coproduct, rightLeg, leftLeg, groupLeg, wordLeg,
    Preadditive.comp_add, Preadditive.comp_sub, Category.assoc]
  rw [ComonObj.SkewPrimitives.point_rightInsertion,
    ComonObj.SkewPrimitives.point_leftInsertion,
    ← Category.assoc, z_counit, zero_comp,
    ← Category.assoc, z_word, zero_comp]
  simp only [sub_zero, add_zero]
  rfl

private theorem left_counit : coproduct ≫ counit ▷ K = (λ_ K).inv := by
  have hR : rightLeg ≫ counit ▷ K = counit ≫ point₂ (𝟙 U) g := by
    dsimp [rightLeg, ComonObj.SkewPrimitives.rightInsertion, point₂]
    rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    monoidal
  have hL : leftLeg ≫ counit ▷ K = (λ_ K).inv := by
    dsimp [leftLeg, ComonObj.SkewPrimitives.leftInsertion]
    rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, g_counit, Category.id_comp]
    simp
  have hG : groupLeg ≫ counit ▷ K = counit ≫ point₂ (𝟙 U) g := by
    dsimp [groupLeg, point₂]
    rw [Category.assoc, Category.assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom, g_counit, Category.comp_id]
  have hY : wordLeg ≫ counit ▷ K = 0 := by
    dsimp [wordLeg, point₂]
    rw [Category.assoc, Category.assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom, y_counit, Category.comp_id,
      MonoidalPreadditive.zero_tensor, comp_zero, comp_zero]
  simp only [coproduct, Preadditive.add_comp, Preadditive.sub_comp, hR, hL, hG, hY]
  abel

private theorem right_counit : coproduct ≫ K ◁ counit = (ρ_ K).inv := by
  have hR : rightLeg ≫ K ◁ counit = (ρ_ K).inv := by
    dsimp [rightLeg, ComonObj.SkewPrimitives.rightInsertion]
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, g_counit]
    simp
  have hL : leftLeg ≫ K ◁ counit = counit ≫ point₂ g (𝟙 U) := by
    dsimp [leftLeg, ComonObj.SkewPrimitives.leftInsertion, point₂]
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    monoidal
  have hG : groupLeg ≫ K ◁ counit = counit ≫ point₂ g (𝟙 U) := by
    dsimp [groupLeg, point₂]
    rw [Category.assoc, Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, g_counit]
  have hY : wordLeg ≫ K ◁ counit = 0 := by
    dsimp [wordLeg, point₂]
    rw [Category.assoc, Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, z_counit,
      MonoidalPreadditive.tensor_zero, comp_zero, comp_zero]
  simp only [coproduct, Preadditive.add_comp, Preadditive.sub_comp, hR, hL, hG, hY]
  abel

private def point₃ (a b d : U ⟶ K) : U ⟶ K ⊗ (K ⊗ K) :=
  (λ_ U).inv ≫ U ◁ (λ_ U).inv ≫ (a ⊗ₘ (b ⊗ₘ d))
private def tripleLeft : K ⟶ K ⊗ (K ⊗ K) :=
  (λ_ K).inv ≫ U ◁ (λ_ K).inv ≫ (g ⊗ₘ (g ⊗ₘ 𝟙 K))
private def tripleMiddle : K ⟶ K ⊗ (K ⊗ K) :=
  (λ_ K).inv ≫ U ◁ (ρ_ K).inv ≫ (g ⊗ₘ (𝟙 K ⊗ₘ g))
private def tripleRight : K ⟶ K ⊗ (K ⊗ K) :=
  (ρ_ K).inv ≫ K ◁ (λ_ U).inv ≫ (𝟙 K ⊗ₘ (g ⊗ₘ g))
private def tripleGroup : K ⟶ K ⊗ (K ⊗ K) := counit ≫ point₃ g g g
private def tripleWord₁ : K ⟶ K ⊗ (K ⊗ K) := wordFunctional ≫ point₃ g y z
private def tripleWord₂ : K ⟶ K ⊗ (K ⊗ K) := wordFunctional ≫ point₃ y g z
private def tripleWord₃ : K ⟶ K ⊗ (K ⊗ K) := wordFunctional ≫ point₃ y z g

private theorem whiskerLeft_coproduct :
    K ◁ coproduct = K ◁ rightLeg + K ◁ leftLeg - K ◁ groupLeg + K ◁ wordLeg := by
  change (tensorLeft K).map (rightLeg + leftLeg - groupLeg + wordLeg) = _
  rw [Functor.map_add, Functor.map_sub, Functor.map_add]

private theorem coproduct_whiskerRight :
    coproduct ▷ K = rightLeg ▷ K + leftLeg ▷ K - groupLeg ▷ K + wordLeg ▷ K := by
  change (tensorRight K).map (rightLeg + leftLeg - groupLeg + wordLeg) = _
  rw [Functor.map_add, Functor.map_sub, Functor.map_add]

private theorem rightLeg_left_comul : rightLeg ≫ K ◁ coproduct = tripleRight := by
  dsimp [rightLeg, ComonObj.SkewPrimitives.rightInsertion]
  rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, g_coproduct]
  dsimp [tripleRight, point₂]
  monoidal

private theorem leftLeg_left_comul : leftLeg ≫ K ◁ coproduct =
    tripleMiddle + tripleLeft - tripleGroup + tripleWord₁ := by
  have hR : leftLeg ≫ K ◁ rightLeg = tripleMiddle := by
    dsimp [leftLeg, rightLeg, ComonObj.SkewPrimitives.leftInsertion,
      ComonObj.SkewPrimitives.rightInsertion, tripleMiddle]; monoidal
  have hL : leftLeg ≫ K ◁ leftLeg = tripleLeft := by
    dsimp [leftLeg, ComonObj.SkewPrimitives.leftInsertion, tripleLeft]; monoidal
  have hG : leftLeg ≫ K ◁ groupLeg = tripleGroup := by
    dsimp [leftLeg, ComonObj.SkewPrimitives.leftInsertion, groupLeg, point₂, tripleGroup, point₃]
    monoidal
  have hY : leftLeg ≫ K ◁ wordLeg = tripleWord₁ := by
    dsimp [leftLeg, ComonObj.SkewPrimitives.leftInsertion, wordLeg, point₂, tripleWord₁, point₃]
    monoidal
  simp only [whiskerLeft_coproduct, Preadditive.comp_add, Preadditive.comp_sub, hR, hL, hG, hY]

private theorem groupLeg_left_comul : groupLeg ≫ K ◁ coproduct = tripleGroup := by
  dsimp [groupLeg, point₂]
  rw [Category.assoc, Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, g_coproduct]
  dsimp [tripleGroup, point₃, point₂]
  monoidal

private theorem wordLeg_left_comul : wordLeg ≫ K ◁ coproduct = tripleWord₃ + tripleWord₂ := by
  dsimp [wordLeg, point₂]
  rw [Category.assoc, Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, z_coproduct,
    MonoidalPreadditive.tensor_add, Preadditive.comp_add, Preadditive.comp_add]
  congr 1 <;> dsimp [tripleWord₂, tripleWord₃, point₃, point₂] <;> monoidal

private theorem rightLeg_right_comul : rightLeg ≫ coproduct ▷ K ≫ (α_ K K K).hom =
    tripleRight + tripleMiddle - tripleGroup + tripleWord₃ := by
  have hR : rightLeg ≫ rightLeg ▷ K ≫ (α_ K K K).hom = tripleRight := by
    dsimp [rightLeg, ComonObj.SkewPrimitives.rightInsertion, tripleRight]; monoidal
  have hL : rightLeg ≫ leftLeg ▷ K ≫ (α_ K K K).hom = tripleMiddle := by
    dsimp [rightLeg, leftLeg, ComonObj.SkewPrimitives.rightInsertion,
      ComonObj.SkewPrimitives.leftInsertion, tripleMiddle]; monoidal
  have hG : rightLeg ≫ groupLeg ▷ K ≫ (α_ K K K).hom = tripleGroup := by
    dsimp [rightLeg, ComonObj.SkewPrimitives.rightInsertion, groupLeg, point₂, tripleGroup, point₃]
    monoidal
  have hY : rightLeg ≫ wordLeg ▷ K ≫ (α_ K K K).hom = tripleWord₃ := by
    dsimp [rightLeg, ComonObj.SkewPrimitives.rightInsertion, wordLeg, point₂, tripleWord₃, point₃]
    monoidal
  simp only [coproduct_whiskerRight, Preadditive.add_comp, Preadditive.sub_comp,
    Preadditive.comp_add, Preadditive.comp_sub, Category.assoc, hR, hL, hG, hY]

private theorem leftLeg_right_comul : leftLeg ≫ coproduct ▷ K ≫ (α_ K K K).hom = tripleLeft := by
  dsimp [leftLeg, ComonObj.SkewPrimitives.leftInsertion]
  rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    g_coproduct, Category.comp_id]
  dsimp [tripleLeft, point₂]
  monoidal

private theorem groupLeg_right_comul : groupLeg ≫ coproduct ▷ K ≫ (α_ K K K).hom = tripleGroup := by
  dsimp [groupLeg, point₂]
  rw [Category.assoc, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    g_coproduct, Category.comp_id]
  dsimp [tripleGroup, point₃, point₂]
  monoidal

private theorem wordLeg_right_comul : wordLeg ≫ coproduct ▷ K ≫ (α_ K K K).hom =
    tripleWord₂ + tripleWord₁ := by
  dsimp [wordLeg, point₂]
  rw [Category.assoc, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    y_coproduct, Category.comp_id, MonoidalPreadditive.add_tensor]
  simp only [Preadditive.add_comp, Preadditive.comp_add]
  congr 1 <;> dsimp [tripleWord₁, tripleWord₂, point₃, point₂] <;> monoidal

private theorem coassociative : coproduct ≫ K ◁ coproduct =
    coproduct ≫ coproduct ▷ K ≫ (α_ K K K).hom := by
  have hl : coproduct ≫ K ◁ coproduct = tripleLeft + tripleMiddle + tripleRight -
      tripleGroup - tripleGroup + tripleWord₁ + tripleWord₂ + tripleWord₃ := by
    change (rightLeg + leftLeg - groupLeg + wordLeg) ≫ K ◁ coproduct = _
    simp only [Preadditive.add_comp, Preadditive.sub_comp]
    rw [rightLeg_left_comul, leftLeg_left_comul, groupLeg_left_comul, wordLeg_left_comul]
    abel
  have hr : coproduct ≫ coproduct ▷ K ≫ (α_ K K K).hom =
      tripleLeft + tripleMiddle + tripleRight - tripleGroup - tripleGroup +
        tripleWord₁ + tripleWord₂ + tripleWord₃ := by
    change (rightLeg + leftLeg - groupLeg + wordLeg) ≫ coproduct ▷ K ≫ (α_ K K K).hom = _
    simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc]
    rw [rightLeg_right_comul, leftLeg_right_comul, groupLeg_right_comul, wordLeg_right_comul]
    abel
  exact hl.trans hr.symm

/-- The counit and coproduct define a dg comonoid. -/
instance comonoid : ComonObj K where
  counit := counit
  comul := coproduct
  counit_comul := left_counit
  comul_counit := right_counit
  comul_assoc := coassociative

attribute [local instance] ComonObj.instTensorUnit

/-- The point g is group-like in this dg coalgebra. -/
instance g_isComonHom : IsComonHom g where
  hom_counit := g_counit
  hom_comul := g_coproduct

/-- The primitive-equation map is the sum of its two rank-one correction maps. -/
theorem primitiveEquation : ComonObj.primitiveEquation K g =
    -(counit ≫ (λ_ U).inv ≫ (g ⊗ₘ g)) +
      wordFunctional ≫ (λ_ U).inv ≫ (y ⊗ₘ z) := by
  change (rightLeg + leftLeg - groupLeg + wordLeg) - (rightLeg + leftLeg) = _
  dsimp only [groupLeg, wordLeg, point₂]
  abel

/-- The epimorphic two-coordinate quotient (-counit, x-coordinate) through which δ factors. -/
def equationQuotient : K ⟶ U ⊞ U := biprod.lift (-counit) wordFunctional

/-- The tensor-image map with components g ⊗ g and y ⊗ z. -/
def equationImage : U ⊞ U ⟶ K ⊗ K := biprod.desc (point₂ g g) (point₂ y z)

/-- The primitive-equation map factors through the two-coordinate quotient and its tensor-image
inclusion. -/
theorem primitiveEquation_factor : ComonObj.primitiveEquation K g = equationQuotient ≫ equationImage := by
  rw [primitiveEquation, equationQuotient, equationImage, biprod.lift_desc,
    Preadditive.neg_comp]
  dsimp only [point₂]
  rfl

end HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample
