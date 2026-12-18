/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleCoefficientNaturality

/-!
# Earned mixed squares for original operators and category coefficients

An original operator-intertwining map `u` and a natural transformation
`α : F ⟶ G` give the actual coefficient `F.map u ≫ α.app Y`. Its two
operator squares are earned from the original squares and native `α`
naturality. The actual mixed double maps factor along these two operations
and commute with the native coefficient comparisons. No mixed square or
result isomorphism is an additional hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.Limits.CommutingOperators

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  {X Y : C}

/-- The actual mixed kernel map uses the original source-first coefficient. -/
def doubleKernelMixedMap (α : F ⟶ G)
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleKernel (F.map b) (F.map c) (mapOperatorCommutes F b c h) ⟶
      doubleKernel (G.map b') (G.map c') (mapOperatorCommutes G b' c' h') :=
  doubleKernelMap _ _ _ _ _ _ (F.map u ≫ α.app Y)
    (operatorSquare_comp _ _ _ (F.map u) (α.app Y)
      (mapOperatorSquare F b b' u hb) (α.naturality b'))
    (operatorSquare_comp _ _ _ (F.map u) (α.app Y)
      (mapOperatorSquare F c c' u hc) (α.naturality c'))

/-- The actual mixed cokernel map uses the same original coefficient order. -/
def doubleCokernelMixedMap (α : F ⟶ G)
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleCokernel (F.map b) (F.map c) (mapOperatorCommutes F b c h) ⟶
      doubleCokernel (G.map b') (G.map c') (mapOperatorCommutes G b' c' h') :=
  doubleCokernelMap _ _ _ _ _ _ (F.map u ≫ α.app Y)
    (operatorSquare_comp _ _ _ (F.map u) (α.app Y)
      (mapOperatorSquare F b b' u hb) (α.naturality b'))
    (operatorSquare_comp _ _ _ (F.map u) (α.app Y)
      (mapOperatorSquare F c c' u hc) (α.naturality c'))

/-- The mixed kernel map is the actual composite of the two earned coefficient maps. -/
theorem doubleKernelMixedMap_factor (α : F ⟶ G)
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleKernelMixedMap F G α b c h b' c' h' u hb hc =
      doubleKernelMap (F.map b) (F.map c) (mapOperatorCommutes F b c h)
          (F.map b') (F.map c') (mapOperatorCommutes F b' c' h') (F.map u)
          (mapOperatorSquare F b b' u hb) (mapOperatorSquare F c c' u hc) ≫
        doubleKernelMap (F.map b') (F.map c') (mapOperatorCommutes F b' c' h')
          (G.map b') (G.map c') (mapOperatorCommutes G b' c' h') (α.app Y)
          (α.naturality b') (α.naturality c') := by
  exact doubleKernelMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The mixed cokernel map is the actual composite in that same coefficient order. -/
theorem doubleCokernelMixedMap_factor (α : F ⟶ G)
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleCokernelMixedMap F G α b c h b' c' h' u hb hc =
      doubleCokernelMap (F.map b) (F.map c) (mapOperatorCommutes F b c h)
          (F.map b') (F.map c') (mapOperatorCommutes F b' c' h') (F.map u)
          (mapOperatorSquare F b b' u hb) (mapOperatorSquare F c c' u hc) ≫
        doubleCokernelMap (F.map b') (F.map c') (mapOperatorCommutes F b' c' h')
          (G.map b') (G.map c') (mapOperatorCommutes G b' c' h') (α.app Y)
          (α.naturality b') (α.naturality c') := by
  exact doubleCokernelMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The original mixed kernel square is earned from its two separate naturalities. -/
theorem doubleKernelComparison_mixed (α : F ⟶ G)
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    F.map (doubleKernelMap b c h b' c' h' u hb hc) ≫
        α.app (doubleKernel b' c' h') ≫ doubleKernelComparison G b' c' h' =
      doubleKernelComparison F b c h ≫
        doubleKernelMixedMap F G α b c h b' c' h' u hb hc := by
  let k := doubleKernelMap b c h b' c' h' u hb hc
  let p := doubleKernelMap (F.map b) (F.map c) (mapOperatorCommutes F b c h)
    (F.map b') (F.map c') (mapOperatorCommutes F b' c' h') (F.map u)
    (mapOperatorSquare F b b' u hb) (mapOperatorSquare F c c' u hc)
  let q := doubleKernelMap (F.map b') (F.map c') (mapOperatorCommutes F b' c' h')
    (G.map b') (G.map c') (mapOperatorCommutes G b' c' h') (α.app Y)
    (α.naturality b') (α.naturality c')
  have hα : α.app (doubleKernel b' c' h') ≫ doubleKernelComparison G b' c' h' =
      doubleKernelComparison F b' c' h' ≫ q :=
    doubleKernelComparison_coefficient F G α b' c' h'
  have hu : F.map k ≫ doubleKernelComparison F b' c' h' =
      doubleKernelComparison F b c h ≫ p :=
    doubleKernelComparison_naturality F b c h b' c' h' u hb hc
  have hf : doubleKernelMixedMap F G α b c h b' c' h' u hb hc = p ≫ q :=
    doubleKernelMixedMap_factor F G α b c h b' c' h' u hb hc
  change F.map k ≫ (α.app (doubleKernel b' c' h') ≫
      doubleKernelComparison G b' c' h') = _
  calc
    F.map k ≫ (α.app (doubleKernel b' c' h') ≫ doubleKernelComparison G b' c' h') =
        F.map k ≫ (doubleKernelComparison F b' c' h' ≫ q) := by rw [hα]
    _ = (F.map k ≫ doubleKernelComparison F b' c' h') ≫ q :=
      (Category.assoc _ _ _).symm
    _ = (doubleKernelComparison F b c h ≫ p) ≫ q := by rw [hu]
    _ = doubleKernelComparison F b c h ≫ (p ≫ q) := Category.assoc _ _ _
    _ = doubleKernelComparison F b c h ≫
        doubleKernelMixedMap F G α b c h b' c' h' u hb hc := by rw [hf]

/-- The original mixed cokernel square is earned without a coefficient exactness premise. -/
theorem doubleCokernelComparison_mixed (α : F ⟶ G)
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleCokernelMixedMap F G α b c h b' c' h' u hb hc ≫
        doubleCokernelComparison G b' c' h' =
      doubleCokernelComparison F b c h ≫
        F.map (doubleCokernelMap b c h b' c' h' u hb hc) ≫
          α.app (doubleCokernel b' c' h') := by
  rw [doubleCokernelMixedMap_factor, Category.assoc,
    doubleCokernelComparison_coefficient F G α b' c' h', ← Category.assoc,
    doubleCokernelComparison_naturality F b c h b' c' h' u hb hc, Category.assoc]

/-- The kernel mixed map keeps the coefficient-first formula by original native naturality. -/
theorem doubleKernelMixedMap_coefficient_first (α : F ⟶ G)
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleKernelMixedMap F G α b c h b' c' h' u hb hc =
      doubleKernelMap (F.map b) (F.map c) (mapOperatorCommutes F b c h)
        (G.map b') (G.map c') (mapOperatorCommutes G b' c' h') (α.app X ≫ G.map u)
        (operatorSquare_comp _ _ _ (α.app X) (G.map u)
          (α.naturality b) (mapOperatorSquare G b b' u hb))
        (operatorSquare_comp _ _ _ (α.app X) (G.map u)
          (α.naturality c) (mapOperatorSquare G c c' u hc)) := by
  apply doubleKernel_hom_ext _ _ _
  simp only [doubleKernelMixedMap, doubleKernelMap_ι, α.naturality u]

/-- The cokernel mixed map retains the same actual coefficient-first formula. -/
theorem doubleCokernelMixedMap_coefficient_first (α : F ⟶ G)
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleCokernelMixedMap F G α b c h b' c' h' u hb hc =
      doubleCokernelMap (F.map b) (F.map c) (mapOperatorCommutes F b c h)
        (G.map b') (G.map c') (mapOperatorCommutes G b' c' h') (α.app X ≫ G.map u)
        (operatorSquare_comp _ _ _ (α.app X) (G.map u)
          (α.naturality b) (mapOperatorSquare G b b' u hb))
        (operatorSquare_comp _ _ _ (α.app X) (G.map u)
          (α.naturality c) (mapOperatorSquare G c c' u hc)) := by
  apply doubleCokernel_hom_ext _ _ _
  simp only [doubleCokernelMixedMap, doubleCokernelπ_map, α.naturality u]

end CategoryTheory.Limits.CommutingOperators
