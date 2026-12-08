/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowNormalizedSkew
public import MathlibExt.Algebra.Homology.ShortComplex.SplittingPreservesSelected
public import MathlibExt.CategoryTheory.Preadditive.PreservesKernelSplitMono
public import MathlibExt.CategoryTheory.Monoidal.NormalizedSkewComparison

/-!
# Earned preservation of the finite-arrow quotient

The actual vertex-sum sequence and point-difference sequence are split by
their finite coordinates. Native mapped splittings earn the selected
kernel and cokernel preservation. The split tensor-coordinate inclusion
transfers kernel preservation to the original skew equation. Consequently
actual local monoidal images have a normalized quotient isomorphic to
their tensor unit, without a global exactness or flatness premise.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.ComonObj Functor.LaxMonoidal
open scoped ComonObj

universe u uD vD

namespace ModuleCat.ArrowCoalgebra

variable (R : Type u) [CommRing R]

/-- The actual skew inclusion and vertex-sum sequence. -/
def counitSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (skewι R) (ModuleCat.ofHom (counitLinear R)) (skewι_counit R)

/-- Original finite coordinates earn this native source splitting. -/
def counitSplitting : (counitSequence R).Splitting where
  r := skewRetraction R
  s := rightPoint R
  f_r := skewι_retraction R
  s_g := by simpa using IsComonHom.hom_counit (rightPoint R)
  id := by
    change skewRetraction R ≫ skewι R +
      ModuleCat.ofHom (counitLinear R) ≫ rightPoint R = 𝟙 (carrier R)
    rw [skewRetraction_ι]
    ext x i
    fin_cases i <;> simp [retractionLinear, counitLinear, rightPoint, e] <;> ring

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasKernels D] [HasCokernels D] (F : ModuleCat.{u} R ⥤ D) [F.Additive]

/-- The actual vertex-coordinate splitting earns preservation of the counit kernel. -/
theorem preserves_counit :
    PreservesLimit (parallelPair (ModuleCat.ofHom (counitLinear R)) 0) F :=
  (counitSplitting R).preservesSelectedKernel F

/-- Split tensor-coordinate detection earns preservation of the actual skew kernel. -/
theorem preserves_skewEquation :
    PreservesLimit (parallelPair (SkewPrimitives.equation (leftPoint R) (rightPoint R)) 0) F := by
  letI := preserves_counit R F
  rw [equation_factor]
  exact preservesKernel_comp_splitMono F (ModuleCat.ofHom (counitLinear R))
    (tensorVertex R) (tensorVertexSplitMono R)

/-- The actual normalized coordinate splitting earns preservation of the point-difference cokernel. -/
theorem preserves_difference :
    PreservesColimit (parallelPair (SkewPrimitives.difference (leftPoint R) (rightPoint R)) 0) F :=
  (differenceSplitting R).preservesSelectedCokernel F

variable [MonoidalCategory D] [F.LaxMonoidal] [IsIso (ε F)]
  [IsIso (μ F (carrier R) (carrier R))]
  [IsIso (μ F (carrier R) (carrier R ⊗ carrier R))]

local instance selectedSkewKernel :
    PreservesLimit (parallelPair (SkewPrimitives.equation (leftPoint R) (rightPoint R)) 0) F :=
  preserves_skewEquation R F
local instance selectedDifferenceCokernel :
    PreservesColimit (parallelPair (SkewPrimitives.difference (leftPoint R) (rightPoint R)) 0) F :=
  preserves_difference R F

/-- The actual target quotient is the tensor unit through the earned native comparisons. -/
def targetNormalizedIso :
    SkewPrimitives.normalized
      (show 𝟙_ D ⟶ (LaxImage.coalgebra F (carrier R)).X from Bimon.LocalImage.skewPoint F (leftPoint R))
      (show 𝟙_ D ⟶ (LaxImage.coalgebra F (carrier R)).X from Bimon.LocalImage.skewPoint F (rightPoint R)) ≅
    𝟙_ D :=
  (LaxImage.normalizedIso F (carrier R) (leftPoint R) (rightPoint R)).symm ≪≫
    F.mapIso (normalizedIso R) ≪≫ (asIso (ε F)).symm

/-- The actual target arrow class uses the actual lax unit and normalized comparison. -/
def targetArrowClass : 𝟙_ D ⟶
    SkewPrimitives.normalized
      (show 𝟙_ D ⟶ (LaxImage.coalgebra F (carrier R)).X from Bimon.LocalImage.skewPoint F (leftPoint R))
      (show 𝟙_ D ⟶ (LaxImage.coalgebra F (carrier R)).X from Bimon.LocalImage.skewPoint F (rightPoint R)) :=
  ε F ≫ F.map (arrowClass R) ≫
    LaxImage.normalizedComparison F (carrier R) (leftPoint R) (rightPoint R)

/-- The earned inverse is exactly the original target arrow class. -/
theorem targetNormalizedIso_inv : (targetNormalizedIso R F).inv = targetArrowClass R F := rfl

end ModuleCat.ArrowCoalgebra
