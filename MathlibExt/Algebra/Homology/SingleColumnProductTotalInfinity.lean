/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SingleColumnProductTotalFiltration
public import MathlibExt.Algebra.Homology.SpectralSequence.FiniteFirstIntervalInfinity

/-!
# Native weak convergence of an actual single-column product total

The actual first-page single-column support makes the native infinite
cycle/boundary quotient equal to the first page. Its zeroth column is
cohomology of the actual original total, read through the original adjacent
tail quotient. The existing actual image filtration therefore gives every
native infinite-page term as its graded cokernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows HomologicalComplex
open CategoryTheory.Abelian.SpectralObject

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hColumn : ∀ i r : ℤ, r ≠ 0 → IsZero ((M.X i).X r))

local notation "hneg" => fun i r hr => hColumn i r (ne_of_lt hr)
local notation "K" => M.dualResolutionTotal
local notation "S" => productTotalKernelSpectralSequence M hneg

/-- The actual zeroth E₁ interval is cohomology of the same original total. -/
def singleColumnKernelE1TotalIso (q : ℤ) : (S.page 1).X (0, q) ≅ K.homology q := by
  let F := productTotalNativeEIntTailFunctor M hneg
  let f := F.map (homOfLE
    (show ((-1 : ℤ) : EInt) ≤ ((0 : ℤ) : EInt) by simp))
  have hf : f = 0 := by
    change (productTotalNativeIncreasingTailFunctor M hneg).map
      (homOfLE (show (-1 : ℤ) ≤ 0 by omega)) = 0
    exact singleColumnTailOneMap_zero M hColumn
  let e : cokernel f ≅ K :=
    eqToIso (congrArg (fun t => cokernel t) hf) ≪≫
      cokernelZeroIsoTarget ≪≫ singleColumnTailZeroIso M hColumn
  exact (productTotalKernelSpectralObject M hneg).spectralSequenceFirstPageXIso
      coreE₁DecreasingCohomological (0, q) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt)
      (by simp [coreE₁DecreasingCohomological, skeletalPageCore])
      (by simp [coreE₁DecreasingCohomological, skeletalPageCore]) q
      (by simp [coreE₁DecreasingCohomological, skeletalPageCore]) ≪≫
    (HomologicalComplex.homologyFunctor C (.up ℤ) q).mapIso e

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The actual native infinite subquotient reads original total cohomology at column zero. -/
def singleColumnNativeInfinityTotalIso (q : ℤ) :
    SpectralSequence.initialPageInfinity S (0, q) ≅ K.homology q :=
  S.firstIntervalInfinityIsoAt 0 0 (singleColumnKernelFirstInterval M hColumn)
      (0, q) 1 le_rfl (by omega) ≪≫
    singleColumnKernelE1TotalIso M hColumn q

/-- Every native infinite-page term is the actual graded cokernel of
the original product-tail image filtration on original total homology. -/
def singleColumnNativeInfinityGradedIso (p q : ℤ) :
    SpectralSequence.initialPageInfinity S (p, q) ≅
      cokernel (productTotalHomologyStep M hneg p (p + q)) := by
  by_cases hp : p = 0
  · subst p
    simpa only [zero_add] using
      singleColumnNativeInfinityTotalIso M hColumn q ≪≫
        (singleColumnHomologyGradedZeroIso M hColumn q).symm
  · have hI := S.firstIntervalInfinity_isZero 0 0
      (singleColumnKernelFirstInterval M hColumn) p q (by omega)
    have hG := singleColumnHomologyGraded_isZero M hColumn p (p + q) hp
    exact hI.iso hG

/-- The native weak-convergence data are supplied by the actual original
tail-image filtration, with no filtration or infinite-page reader premise. -/
theorem singleColumnProductTotal_weaklyConverges :
    ∃ G : ∀ n : ℤ, Filtration (K.homology n) (OrderDual ℤ),
      ∀ p q : ℤ, Nonempty
        (SpectralSequence.initialPageInfinity S (p, q) ≅
          cokernel ((G (p + q)).diagram.map (productTotalHomologyStepIndex p))) := by
  refine ⟨productTotalHomologyFiltration M hneg, ?_⟩
  intro p q
  exact ⟨singleColumnNativeInfinityGradedIso M hColumn p q⟩

end HomologicalComplex₂
