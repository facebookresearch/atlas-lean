/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ColimitPostcompositionMatrix
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Kernels and cokernels of the canonical derived-colimit comparison

The actual comparison for an arbitrary additive source functor is an Arrow
functor on input diagrams. Native kernels and cokernels therefore retain all
input and coefficient maps. Exact targets preserving the same indexing colimits
transport these two functors through the proved comparison matrix, with the
original inclusion/projection equations and arbitrary target transformations.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [HasColimitsOfShape J C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasColimitsOfShape J D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasColimitsOfShape J E]

/-- The original comparison, functorial in every actual input diagram. -/
def rightDerivedColimitComparisonArrow (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (J ⥤ C) ⥤ Arrow D where
  obj X := Arrow.mk ((F.rightDerivedColimitComparison n).app X)
  map {X Y} σ := Arrow.homMk
    (((whiskeringRight J C D).obj (F.rightDerived n) ⋙ colim).map σ)
    ((colim ⋙ F.rightDerived n).map σ)
    ((F.rightDerivedColimitComparison n).naturality σ)
  map_id X := by apply Arrow.hom_ext <;> simp
  map_comp σ τ := by apply Arrow.hom_ext <;> simp [Functor.map_comp]

/-- The actual coefficient square gives a transformation of comparison arrows. -/
def rightDerivedColimitComparisonArrowMap (F F' : C ⥤ D)
    [F.Additive] [F'.Additive] (α : F ⟶ F') (n : ℕ) :
    rightDerivedColimitComparisonArrow F n ⟶ rightDerivedColimitComparisonArrow F' n where
  app X := Arrow.homMk
    ((whiskerRight ((whiskeringRight J C D).map (NatTrans.rightDerived α n)) colim).app X)
    ((whiskerLeft colim (NatTrans.rightDerived α n)).app X)
    (NatTrans.congr_app (F.rightDerivedColimitComparison_coefficient_naturality F' α n) X)
  naturality X Y σ := by
    apply Arrow.hom_ext
    · exact (whiskerRight
        ((whiskeringRight J C D).map (NatTrans.rightDerived α n)) colim).naturality σ
    · exact (whiskerLeft colim (NatTrans.rightDerived α n)).naturality σ

/-- The actual kernel functor of the comparison morphism, with native input maps. -/
abbrev rightDerivedColimitComparisonKernel (F : C ⥤ D) [F.Additive] (n : ℕ) :=
  rightDerivedColimitComparisonArrow F n ⋙ ker (C := D)

/-- The actual cokernel functor of the comparison morphism. -/
abbrev rightDerivedColimitComparisonCokernel (F : C ⥤ D) [F.Additive] (n : ℕ) :=
  rightDerivedColimitComparisonArrow F n ⋙ coker (C := D)

/-- Coefficients act by the native kernel functor on the original square. -/
def rightDerivedColimitComparisonKernelMap (F F' : C ⥤ D)
    [F.Additive] [F'.Additive] (α : F ⟶ F') (n : ℕ) :=
  whiskerRight (rightDerivedColimitComparisonArrowMap F F' α n) (ker (C := D))

/-- Coefficients act by the native cokernel functor on that same square. -/
def rightDerivedColimitComparisonCokernelMap (F F' : C ⥤ D)
    [F.Additive] [F'.Additive] (α : F ⟶ F') (n : ℕ) :=
  whiskerRight (rightDerivedColimitComparisonArrowMap F F' α n) (coker (C := D))

/-- The original kernel inclusion detects the actual coefficient map. -/
@[reassoc]
theorem rightDerivedColimitComparisonKernelMap_ι (F F' : C ⥤ D)
    [F.Additive] [F'.Additive] (α : F ⟶ F') (n : ℕ) (X : J ⥤ C) :
    (rightDerivedColimitComparisonKernelMap F F' α n).app X ≫
        kernel.ι ((F'.rightDerivedColimitComparison n).app X) =
      kernel.ι ((F.rightDerivedColimitComparison n).app X) ≫
        colim.map (whiskerLeft X (NatTrans.rightDerived α n)) :=
  (ker.ι D).naturality ((rightDerivedColimitComparisonArrowMap F F' α n).app X)

/-- The original cokernel projection retains the coefficient map on the target. -/
@[reassoc]
theorem rightDerivedColimitComparisonCokernelMap_π (F F' : C ⥤ D)
    [F.Additive] [F'.Additive] (α : F ⟶ F') (n : ℕ) (X : J ⥤ C) :
    cokernel.π ((F.rightDerivedColimitComparison n).app X) ≫
        (rightDerivedColimitComparisonCokernelMap F F' α n).app X =
      (NatTrans.rightDerived α n).app (colimit X) ≫
        cokernel.π ((F'.rightDerivedColimitComparison n).app X) :=
  ((coker.π D).naturality
    ((rightDerivedColimitComparisonArrowMap F F' α n).app X)).symm

section ExactTarget

variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesColimitsOfShape J G]

/-- The proved matrix is an actual Arrow Iso, natural in the input diagram. -/
def rightDerivedColimitComparisonArrowPostcompositionIso (n : ℕ) :
    rightDerivedColimitComparisonArrow (F ⋙ G) n ≅
      rightDerivedColimitComparisonArrow F n ⋙ G.mapArrow :=
  NatIso.ofComponents (fun X => Arrow.isoMk
    ((F.rightDerivedColimitPostcompositionIso G n).app X)
    ((F.rightDerivedCompIso G n).app (colimit X))
    (NatTrans.congr_app (F.rightDerivedColimitComparison_postcomposition G n) X).symm)
    (by
      intro X Y σ
      apply Arrow.hom_ext
      · exact (F.rightDerivedColimitPostcompositionIso G n).hom.naturality σ
      · exact (F.rightDerivedCompIso G n).hom.naturality (colim.map σ))

/-- Exact target transport of the comparison kernel uses native kernel preservation. -/
def rightDerivedColimitComparisonKernelPostcompositionIso (n : ℕ) :
    rightDerivedColimitComparisonKernel (F ⋙ G) n ≅
      rightDerivedColimitComparisonKernel F n ⋙ G :=
  isoWhiskerRight (rightDerivedColimitComparisonArrowPostcompositionIso F G n)
      (ker (C := E)) ≪≫
    NatIso.ofComponents (fun X =>
      (PreservesKernel.iso G ((F.rightDerivedColimitComparison n).app X)).symm) (by
        intro X Y σ
        exact kernel_map_comp_preserves_kernel_iso_inv (G := G)
          (f := (F.rightDerivedColimitComparison n).app X)
          ((F.rightDerivedColimitComparison n).app Y)
          ((rightDerivedColimitComparisonArrow F n).map σ).left
          ((rightDerivedColimitComparisonArrow F n).map σ).right
          (Arrow.w ((rightDerivedColimitComparisonArrow F n).map σ)).symm)

/-- Exact target transport of the comparison cokernel uses native cokernel preservation. -/
def rightDerivedColimitComparisonCokernelPostcompositionIso (n : ℕ) :
    rightDerivedColimitComparisonCokernel (F ⋙ G) n ≅
      rightDerivedColimitComparisonCokernel F n ⋙ G :=
  isoWhiskerRight (rightDerivedColimitComparisonArrowPostcompositionIso F G n)
      (coker (C := E)) ≪≫
    NatIso.ofComponents (fun X =>
      (PreservesCokernel.iso G ((F.rightDerivedColimitComparison n).app X)).symm) (by
        intro X Y σ
        simpa only [PreservesCokernel.iso_inv] using
          cokernel_map_comp_cokernelComparison
            (f := (F.rightDerivedColimitComparison n).app X) (G := G)
            ((F.rightDerivedColimitComparison n).app Y)
            ((rightDerivedColimitComparisonArrow F n).map σ).left
            ((rightDerivedColimitComparisonArrow F n).map σ).right
            (Arrow.w ((rightDerivedColimitComparisonArrow F n).map σ)).symm)

/-- The exact-target Iso retains the literal original kernel-inclusion equation. -/
@[reassoc]
theorem rightDerivedColimitComparisonKernelPostcompositionIso_ι (n : ℕ) (X : J ⥤ C) :
    (rightDerivedColimitComparisonKernelPostcompositionIso F G n).hom.app X ≫
        G.map (kernel.ι ((F.rightDerivedColimitComparison n).app X)) =
      kernel.ι (((F ⋙ G).rightDerivedColimitComparison n).app X) ≫
        (F.rightDerivedColimitPostcompositionIso G n).hom.app X := by
  change ((ker (C := E)).map
      ((rightDerivedColimitComparisonArrowPostcompositionIso F G n).hom.app X) ≫
    (PreservesKernel.iso G ((F.rightDerivedColimitComparison n).app X)).inv) ≫ _ = _
  rw [Category.assoc, PreservesKernel.iso_inv_ι]
  exact (ker.ι E).naturality
    ((rightDerivedColimitComparisonArrowPostcompositionIso F G n).hom.app X)

/-- The exact-target Iso retains the literal original cokernel-projection equation. -/
@[reassoc]
theorem rightDerivedColimitComparisonCokernelPostcompositionIso_π (n : ℕ) (X : J ⥤ C) :
    cokernel.π (((F ⋙ G).rightDerivedColimitComparison n).app X) ≫
        (rightDerivedColimitComparisonCokernelPostcompositionIso F G n).hom.app X =
      (F.rightDerivedCompIso G n).hom.app (colimit X) ≫
        G.map (cokernel.π ((F.rightDerivedColimitComparison n).app X)) := by
  change _ ≫ ((coker (C := E)).map
      ((rightDerivedColimitComparisonArrowPostcompositionIso F G n).hom.app X) ≫
    (PreservesCokernel.iso G ((F.rightDerivedColimitComparison n).app X)).inv) = _
  rw [← Category.assoc, ← (coker.π E).naturality
    ((rightDerivedColimitComparisonArrowPostcompositionIso F G n).hom.app X),
    Category.assoc, PreservesCokernel.iso_inv, π_comp_cokernelComparison]

variable (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesColimitsOfShape J H] (β : G ⟶ H)

/-- Arbitrary exact-target transformations act on the same original comparison kernels. -/
theorem rightDerivedColimitComparisonKernelPostcompositionIso_naturality_target (n : ℕ) :
    rightDerivedColimitComparisonKernelMap (F ⋙ G) (F ⋙ H) (whiskerLeft F β) n ≫
        (rightDerivedColimitComparisonKernelPostcompositionIso F H n).hom =
      (rightDerivedColimitComparisonKernelPostcompositionIso F G n).hom ≫
        whiskerLeft (rightDerivedColimitComparisonKernel F n) β := by
  apply NatTrans.ext
  funext X
  apply (cancel_mono (H.map (kernel.ι ((F.rightDerivedColimitComparison n).app X)))).mp
  calc
    _ = kernel.ι (((F ⋙ G).rightDerivedColimitComparison n).app X) ≫
        (colim.map (whiskerLeft X (NatTrans.rightDerived (whiskerLeft F β) n)) ≫
          (F.rightDerivedColimitPostcompositionIso H n).hom.app X) := by
      rw [Category.assoc, rightDerivedColimitComparisonKernelPostcompositionIso_ι,
        ← Category.assoc, rightDerivedColimitComparisonKernelMap_ι, Category.assoc]
    _ = kernel.ι (((F ⋙ G).rightDerivedColimitComparison n).app X) ≫
        ((F.rightDerivedColimitPostcompositionIso G n).hom.app X ≫ β.app _) := by
      rw [NatTrans.congr_app
        (F.rightDerivedColimitPostcompositionIso_target_naturality G H β n) X]
    _ = (kernel.ι (((F ⋙ G).rightDerivedColimitComparison n).app X) ≫
        (F.rightDerivedColimitPostcompositionIso G n).hom.app X) ≫ β.app _ :=
      (Category.assoc _ _ _).symm
    _ = ((rightDerivedColimitComparisonKernelPostcompositionIso F G n).hom.app X ≫
        G.map (kernel.ι ((F.rightDerivedColimitComparison n).app X))) ≫ β.app _ :=
      congrArg (fun t => t ≫ β.app _)
        (rightDerivedColimitComparisonKernelPostcompositionIso_ι F G n X).symm
    _ = (rightDerivedColimitComparisonKernelPostcompositionIso F G n).hom.app X ≫
        (β.app _ ≫ H.map (kernel.ι ((F.rightDerivedColimitComparison n).app X))) := by
      rw [Category.assoc, β.naturality]
    _ = _ := (Category.assoc _ _ _).symm

/-- The same target transformation retains the original comparison cokernel projections. -/
theorem rightDerivedColimitComparisonCokernelPostcompositionIso_naturality_target (n : ℕ) :
    rightDerivedColimitComparisonCokernelMap (F ⋙ G) (F ⋙ H) (whiskerLeft F β) n ≫
        (rightDerivedColimitComparisonCokernelPostcompositionIso F H n).hom =
      (rightDerivedColimitComparisonCokernelPostcompositionIso F G n).hom ≫
        whiskerLeft (rightDerivedColimitComparisonCokernel F n) β := by
  apply NatTrans.ext
  funext X
  apply (cancel_epi (cokernel.π (((F ⋙ G).rightDerivedColimitComparison n).app X))).mp
  calc
    _ = (NatTrans.rightDerived (whiskerLeft F β) n).app (colimit X) ≫
        (cokernel.π (((F ⋙ H).rightDerivedColimitComparison n).app X) ≫
          (rightDerivedColimitComparisonCokernelPostcompositionIso F H n).hom.app X) := by
      rw [← Category.assoc, rightDerivedColimitComparisonCokernelMap_π, Category.assoc]
    _ = (NatTrans.rightDerived (whiskerLeft F β) n).app (colimit X) ≫
        ((F.rightDerivedCompIso H n).hom.app (colimit X) ≫
          H.map (cokernel.π ((F.rightDerivedColimitComparison n).app X))) := by
      rw [rightDerivedColimitComparisonCokernelPostcompositionIso_π]
    _ = (F.rightDerivedCompIso G n).hom.app (colimit X) ≫
        (β.app _ ≫ H.map (cokernel.π ((F.rightDerivedColimitComparison n).app X))) := by
      rw [← Category.assoc, rightDerivedCompIso_hom_naturality_target_app, Category.assoc]
    _ = (F.rightDerivedCompIso G n).hom.app (colimit X) ≫
        (G.map (cokernel.π ((F.rightDerivedColimitComparison n).app X)) ≫ β.app _) :=
      congrArg (fun t => (F.rightDerivedCompIso G n).hom.app (colimit X) ≫ t)
        (β.naturality (cokernel.π ((F.rightDerivedColimitComparison n).app X))).symm
    _ = ((F.rightDerivedCompIso G n).hom.app (colimit X) ≫
        G.map (cokernel.π ((F.rightDerivedColimitComparison n).app X))) ≫ β.app _ :=
      (Category.assoc _ _ _).symm
    _ = (cokernel.π (((F ⋙ G).rightDerivedColimitComparison n).app X) ≫
        (rightDerivedColimitComparisonCokernelPostcompositionIso F G n).hom.app X) ≫ β.app _ :=
      congrArg (fun t => t ≫ β.app _)
        (rightDerivedColimitComparisonCokernelPostcompositionIso_π F G n X).symm
    _ = _ := Category.assoc _ _ _

end ExactTarget

end CategoryTheory.Functor
