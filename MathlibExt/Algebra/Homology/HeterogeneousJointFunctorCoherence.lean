/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointFunctorComparison

/-!
# Mixed coefficient and functor coherence for heterogeneous joint equations

The actual zero-preserving comparisons retain three independent original
coefficient maps. Their native directions also give identity, composition,
and natural-transformation coherence between independent category universes.
These laws do not require preservation of products, coproducts, or kernels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.Limits.JointEquations

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D] [HasBinaryProducts D] [HasBinaryCoproducts D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  [HasKernels E] [HasCokernels E] [HasBinaryProducts E] [HasBinaryCoproducts E]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y Z X' Y' Z' : C}

/-- A zero-preserving functor retains each original heterogeneous coefficient square. -/
theorem mapJointSquare (b : X ⟶ Y) (b' : X' ⟶ Y') (u : X ⟶ X') (v : Y ⟶ Y')
    (h : b ≫ v = u ≫ b') : F.map b ≫ F.map v = F.map u ≫ F.map b' := by
  rw [← F.map_comp, ← F.map_comp, h]

/-- Three original coefficient squares commute with the actual joint-kernel comparison. -/
theorem jointKernelComparison_naturality
    (b : X ⟶ Y) (c : X ⟶ Z) (b' : X' ⟶ Y') (c' : X' ⟶ Z')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') :
    F.map (jointKernelMap b c b' c' u v w hb hc) ≫ jointKernelComparison F b' c' =
      jointKernelComparison F b c ≫
        jointKernelMap (F.map b) (F.map c) (F.map b') (F.map c')
          (F.map u) (F.map v) (F.map w)
          (mapJointSquare F b b' u v hb) (mapJointSquare F c c' u w hc) := by
  apply jointKernel_hom_ext (F.map b') (F.map c')
  calc
    (F.map (jointKernelMap b c b' c' u v w hb hc) ≫
        jointKernelComparison F b' c') ≫ jointKernelι (F.map b') (F.map c') =
      F.map (jointKernelMap b c b' c' u v w hb hc ≫ jointKernelι b' c') := by
        rw [Category.assoc, jointKernelComparison_ι, ← F.map_comp]
    _ = F.map (jointKernelι b c) ≫ F.map u := by
        rw [jointKernelMap_ι, F.map_comp]
    _ = (jointKernelComparison F b c ≫
        jointKernelMap (F.map b) (F.map c) (F.map b') (F.map c')
          (F.map u) (F.map v) (F.map w)
          (mapJointSquare F b b' u v hb) (mapJointSquare F c c' u w hc)) ≫
            jointKernelι (F.map b') (F.map c') := by
        rw [Category.assoc, jointKernelMap_ι, ← Category.assoc, jointKernelComparison_ι]

/-- Three original image coefficient squares commute with the native-direction cokernel map. -/
theorem jointCokernelComparison_naturality
    (b : Y ⟶ X) (c : Z ⟶ X) (b' : Y' ⟶ X') (c' : Z' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') :
    jointCokernelMap (F.map b) (F.map c) (F.map b') (F.map c')
        (F.map u) (F.map v) (F.map w)
        (mapJointSquare F b b' v u hb) (mapJointSquare F c c' w u hc) ≫
      jointCokernelComparison F b' c' =
        jointCokernelComparison F b c ≫ F.map (jointCokernelMap b c b' c' u v w hb hc) := by
  apply jointCokernel_hom_ext (F.map b) (F.map c)
  calc
    jointCokernelπ (F.map b) (F.map c) ≫
        (jointCokernelMap (F.map b) (F.map c) (F.map b') (F.map c')
          (F.map u) (F.map v) (F.map w)
          (mapJointSquare F b b' v u hb) (mapJointSquare F c c' w u hc) ≫
            jointCokernelComparison F b' c') = F.map (u ≫ jointCokernelπ b' c') := by
      rw [← Category.assoc, jointCokernelπ_map, Category.assoc,
        jointCokernelπ_comparison, ← F.map_comp]
    _ = F.map (jointCokernelπ b c) ≫ F.map (jointCokernelMap b c b' c' u v w hb hc) := by
      rw [← jointCokernelπ_map b c b' c' u v w hb hc, F.map_comp]
    _ = jointCokernelπ (F.map b) (F.map c) ≫
        (jointCokernelComparison F b c ≫
          F.map (jointCokernelMap b c b' c' u v w hb hc)) := by
      rw [← Category.assoc, jointCokernelπ_comparison]

/-- The original identity coefficient functor gives the actual identity joint-kernel comparison. -/
theorem jointKernelComparison_id (b : X ⟶ Y) (c : X ⟶ Z) :
    jointKernelComparison (𝟭 C) b c = 𝟙 (jointKernel b c) := by
  apply jointKernel_hom_ext b c
  simp only [jointKernelComparison_ι, Functor.id_map, Category.id_comp]

/-- The original identity coefficient functor gives the actual identity cokernel comparison. -/
theorem jointCokernelComparison_id (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernelComparison (𝟭 C) b c = 𝟙 (jointCokernel b c) := by
  apply jointCokernel_hom_ext b c
  simp only [jointCokernelπ_comparison, Functor.id_map, Category.comp_id]

/-- Two zero-preserving coefficients compose in the actual joint-kernel direction. -/
theorem jointKernelComparison_comp (G : D ⥤ E) [G.PreservesZeroMorphisms]
    (b : X ⟶ Y) (c : X ⟶ Z) :
    jointKernelComparison (F ⋙ G) b c =
      G.map (jointKernelComparison F b c) ≫ jointKernelComparison G (F.map b) (F.map c) := by
  apply jointKernel_hom_ext (G.map (F.map b)) (G.map (F.map c))
  simp only [Category.assoc, jointKernelComparison_ι, ← G.map_comp, Functor.comp_map]

/-- Two zero-preserving coefficients compose in the reversed native cokernel direction. -/
theorem jointCokernelComparison_comp (G : D ⥤ E) [G.PreservesZeroMorphisms]
    (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernelComparison (F ⋙ G) b c =
      jointCokernelComparison G (F.map b) (F.map c) ≫
        G.map (jointCokernelComparison F b c) := by
  apply jointCokernel_hom_ext (G.map (F.map b)) (G.map (F.map c))
  simp only [← Category.assoc, jointCokernelπ_comparison, ← G.map_comp, Functor.comp_map]

/-- An original functor transformation earns the mixed joint-kernel coefficient square. -/
theorem jointKernelComparison_transformation
    (G : C ⥤ D) [G.PreservesZeroMorphisms] (α : F ⟶ G)
    (b : X ⟶ Y) (c : X ⟶ Z) :
    jointKernelComparison F b c ≫
        jointKernelMap (F.map b) (F.map c) (G.map b) (G.map c)
          (α.app X) (α.app Y) (α.app Z) (α.naturality b) (α.naturality c) =
      α.app (jointKernel b c) ≫ jointKernelComparison G b c := by
  apply jointKernel_hom_ext (G.map b) (G.map c)
  simpa only [Category.assoc, jointKernelMap_ι, jointKernelComparison_ι,
    jointKernelComparison_ι_assoc] using α.naturality (jointKernelι b c)

/-- An original functor transformation earns the mixed joint-cokernel coefficient square. -/
theorem jointCokernelComparison_transformation
    (G : C ⥤ D) [G.PreservesZeroMorphisms] (α : F ⟶ G)
    (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernelMap (F.map b) (F.map c) (G.map b) (G.map c)
        (α.app X) (α.app Y) (α.app Z) (α.naturality b) (α.naturality c) ≫
      jointCokernelComparison G b c = jointCokernelComparison F b c ≫
        α.app (jointCokernel b c) := by
  apply jointCokernel_hom_ext (F.map b) (F.map c)
  simpa only [← Category.assoc, jointCokernelπ_map, jointCokernelπ_comparison,
    jointCokernelπ_comparison_assoc] using (α.naturality (jointCokernelπ b c)).symm

end CategoryTheory.Limits.JointEquations
