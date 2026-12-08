/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.NormalizedSkewComparison

/-!
# Monoidal components on normalized skew quotients

The actual general comonoid component preserves both transported points,
so native kernel and cokernel maps give its normalized quotient component.
This component is defined for a noninvertible monoidal transformation.
Invertibility at the one actual carrier earns its quotient isomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.ComonObj.LaxImage

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [MonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [F.LaxMonoidal] [G.LaxMonoidal] [IsIso (ε F)] [IsIso (ε G)]
  [HasKernels C] [HasKernels D] [HasCokernels C] [HasCokernels D]
  (X : C) [ComonObj X] [IsIso (μ F X X)] [IsIso (μ F X (X ⊗ X))]
  [IsIso (μ G X X)] [IsIso (μ G X (X ⊗ X))]
  (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- The actual comonoid component induces the map of the transported skew kernels. -/
def skewComponent (g h : 𝟙_ C ⟶ X) :
    SkewPrimitives.object
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) ⟶
    SkewPrimitives.object
      (show 𝟙_ D ⟶ (coalgebra G X).X from Bimon.LocalImage.skewPoint G g)
      (show 𝟙_ D ⟶ (coalgebra G X).X from Bimon.LocalImage.skewPoint G h) :=
  SkewPrimitives.map _ _ _ _ (component F X G τ).hom
    (component_point F X G τ g) (component_point F X G τ h)

attribute [local instance] ComonObj.instTensorUnit

variable (g h : 𝟙_ C ⟶ X) [IsComonHom g] [IsComonHom h]

/-- Native cokernel descent gives the normalized quotient component. -/
def normalizedComponent :
    SkewPrimitives.normalized
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) ⟶
    SkewPrimitives.normalized
      (show 𝟙_ D ⟶ (coalgebra G X).X from Bimon.LocalImage.skewPoint G g)
      (show 𝟙_ D ⟶ (coalgebra G X).X from Bimon.LocalImage.skewPoint G h) :=
  SkewPrimitives.normalizedMap _ _ _ _ (component F X G τ).hom
    (component_point F X G τ g) (component_point F X G τ h)

/-- The normalized component retains the induced actual skew-kernel map. -/
@[reassoc (attr := simp)]
theorem π_normalizedComponent :
    SkewPrimitives.π
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) ≫
        normalizedComponent F G X τ g h =
    skewComponent F G X τ g h ≫
      SkewPrimitives.π
        (show 𝟙_ D ⟶ (coalgebra G X).X from Bimon.LocalImage.skewPoint G g)
        (show 𝟙_ D ⟶ (coalgebra G X).X from Bimon.LocalImage.skewPoint G h) :=
  SkewPrimitives.π_normalizedMap _ _ _ _ _ _ _

/-- Carrier invertibility earns skew-kernel invertibility through native kernel maps. -/
theorem skewComponent_isIso [IsIso (τ.app X)] : IsIso (skewComponent F G X τ g h) := by
  letI : IsIso ((component F X G τ).hom) := by change IsIso (τ.app X); infer_instance
  unfold skewComponent SkewPrimitives.map
  infer_instance

/-- The actual carrier-isomorphism locus gives an actual normalized quotient isomorphism. -/
theorem normalizedComponent_isIso [IsIso (τ.app X)] :
    IsIso (normalizedComponent F G X τ g h) := by
  letI : IsIso (skewComponent F G X τ g h) := skewComponent_isIso F G X τ g h
  unfold normalizedComponent SkewPrimitives.normalizedMap
  change IsIso (cokernel.map _ _ _ (skewComponent F G X τ g h) _)
  infer_instance

/-- The actual source-transformation component gives the unconditional skew comparison square. -/
@[reassoc]
theorem skewComparison_component :
    τ.app (SkewPrimitives.object g h) ≫ skewComparison G X g h =
      skewComparison F X g h ≫ skewComponent F G X τ g h := by
  apply SkewPrimitives.hom_ext
    (show 𝟙_ D ⟶ (coalgebra G X).X from Bimon.LocalImage.skewPoint G g)
    (show 𝟙_ D ⟶ (coalgebra G X).X from Bimon.LocalImage.skewPoint G h)
  rw [Category.assoc, skewComparison_ι, Category.assoc]
  simp only [skewComponent]
  rw [SkewPrimitives.map_ι, ← Category.assoc, skewComparison_ι]
  exact (τ.naturality (SkewPrimitives.ι g h)).symm

variable [PreservesColimit (parallelPair (SkewPrimitives.difference g h) 0) F]
  [PreservesColimit (parallelPair (SkewPrimitives.difference g h) 0) G]

private instance mappedSourceProjection_epi : Epi (F.map (SkewPrimitives.π g h)) := by
  rw [← π_comp_cokernelComparison (SkewPrimitives.difference g h) F]
  infer_instance

/-- Actual selected cokernel preservation gives the monoidal normalized-comparison square. -/
@[reassoc]
theorem normalizedComparison_component :
    τ.app (SkewPrimitives.normalized g h) ≫ normalizedComparison G X g h =
      normalizedComparison F X g h ≫ normalizedComponent F G X τ g h := by
  apply (cancel_epi (F.map (SkewPrimitives.π g h))).mp
  rw [← Category.assoc, τ.naturality, Category.assoc, map_π_normalizedComparison,
    ← Category.assoc, skewComparison_component]
  rw [Category.assoc, map_π_normalizedComparison, Category.assoc, π_normalizedComponent]

end CategoryTheory.ComonObj.LaxImage
