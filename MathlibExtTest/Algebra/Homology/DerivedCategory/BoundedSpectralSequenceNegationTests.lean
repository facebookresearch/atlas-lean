/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusConvergence
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.EdgeFiltration
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Tactic.NormNum

/-!
# A nonidentity endomorphism of the bounded hypercohomology sequence

The rational module in degree zero has nonzero bounded right-derived total
cohomology in degree zero. Negation of its derived singleton is a genuinely
nonidentity endomorphism. Its actual second-page, stable finite-page,
restriction-kernel, graded and limiting maps are all negation, as follows
from the original comparison-map naturality equations.

These clients use the same constructed sequence and its actual maps. No
page or convergence isomorphism is supplied, and no total-derived model or
additional spectral-sequence engine is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace BoundedSpectralSequenceNegationTests

abbrev C := ModuleCat ℚ

variable [HasDerivedCategory.{w} C]

abbrev V : C := ModuleCat.of ℚ ℚ
abbrev K : DerivedCategory.Plus C := (DerivedCategory.Plus.singleFunctor C 0).obj V
abbrev F : C ⥤ C := 𝟭 C

/-- The actual cohomology of the bounded right-derived rational singleton. -/
def totalZeroCohomologyIso :
    (DerivedCategory.Plus.homologyFunctor C 0).obj (F.rightDerivedFunctorPlus.obj K) ≅ V :=
  (F.rightDerivedFunctorPlusSingleIso 0).app V ≪≫ F.rightDerivedZeroIsoSelf.app V

/-- This total cohomology is nonzero, from the ordinary degree-zero coefficient comparison. -/
theorem totalZeroCohomology_nonzero :
    ¬ IsZero ((DerivedCategory.Plus.homologyFunctor C 0).obj (F.rightDerivedFunctorPlus.obj K)) := by
  intro h
  have hV : IsZero V := totalZeroCohomologyIso.isZero_iff.1 h
  letI := ModuleCat.subsingleton_of_isZero hV
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The actual total map induced by negation is negation. -/
theorem totalNegationClient (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor C n).map
        (F.rightDerivedFunctorPlus.map (-(𝟙 K))) = -(𝟙 _) := by
  simp only [Functor.map_neg, Functor.map_id]

/-- Negation on the nonzero rational total is genuinely nonidentity. -/
theorem totalNegationNonidentityClient :
    (DerivedCategory.Plus.homologyFunctor C 0).map
        (F.rightDerivedFunctorPlus.map (-(𝟙 K))) ≠ 𝟙 _ := by
  rw [totalNegationClient]
  intro h
  have hV : -(𝟙 V) = 𝟙 V := by
    simpa only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
      Category.comp_id, Category.id_comp, Iso.inv_hom_id] using
      congrArg (fun f => totalZeroCohomologyIso.inv ≫ f ≫ totalZeroCohomologyIso.hom) h
  have hOne : (-1 : ℚ) = 1 := by
    simpa using congrArg (fun f : V ⟶ V => f (1 : ℚ)) hV
  norm_num at hOne

/-- The original E₂ component map is negation under its ordinary-derived identification. -/
theorem pageTwoNegationClient (p : ℕ) (q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap (-(𝟙 K)) 2 le_rfl).f (p, q) = -(𝟙 _) := by
  apply (cancel_mono (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K p q).hom).1
  rw [F.rightDerivedFunctorPlusSpectralSequenceE2Iso_naturality]
  simp only [Functor.map_neg, Functor.map_id, Preadditive.comp_neg,
    Preadditive.neg_comp, Category.comp_id, Category.id_comp]

/-- The actual restriction-kernel map of negation is negation on every filtration step. -/
theorem filtrationNegationClient (n p : ℤ) :
    F.rightDerivedFunctorPlusFiltrationMap (-(𝟙 K)) n p = -(𝟙 _) := by
  apply (cancel_mono (F.rightDerivedFunctorPlusFiltration K n p).arrow).1
  rw [F.rightDerivedFunctorPlusFiltrationMap_arrow]
  simp only [Functor.map_neg, Functor.map_id, Preadditive.comp_neg,
    Preadditive.neg_comp, Category.comp_id, Category.id_comp]

/-- The same negation is induced on the actual associated-graded cokernel. -/
theorem gradedNegationClient (n p : ℤ) :
    F.rightDerivedFunctorPlusGradedMap (-(𝟙 K)) n p = -(𝟙 _) := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE _ _
    (F.rightDerivedFunctorPlusFiltration_antitone K n (show p ≤ p + 1 by omega))))).1
  rw [F.rightDerivedFunctorPlusGradedMap_π, filtrationNegationClient]
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]

/-- Every actual stable finite-page component is negation, using the earned interval bounds. -/
theorem stablePageNegationClient (r : ℤ) (hr : 2 ≤ r) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap (-(𝟙 K)) r hr).f (0, 0) = -(𝟙 _) := by
  apply (cancel_mono (F.rightDerivedFunctorPlusPageGradedIso K 0 r hr 0 0
    (by omega) (by omega)).hom).1
  rw [F.rightDerivedFunctorPlusPageGradedIso_naturality (-(𝟙 K)) 0 r hr 0 0 (by omega) (by omega),
    gradedNegationClient]
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]

/-- The original limiting-page map is also negation through its actual graded comparison. -/
theorem infinityNegationClient (p q : ℤ) :
    F.rightDerivedFunctorPlusPageInfinityMap (-(𝟙 K)) 0 p q = -(𝟙 _) := by
  apply (cancel_mono (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 p q).hom).1
  rw [F.rightDerivedFunctorPlusPageInfinityGradedIso_naturality, gradedNegationClient]
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]

/-- The limiting map uses the same page/graded naturality square on every bidegree. -/
theorem infinityGradedCompatibilityClient (p q : ℤ) :
    F.rightDerivedFunctorPlusPageInfinityMap (-(𝟙 K)) 0 p q ≫
        (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 p q).hom =
      (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 p q).hom ≫
        F.rightDerivedFunctorPlusGradedMap (-(𝟙 K)) (p + q) p :=
  F.rightDerivedFunctorPlusPageInfinityGradedIso_naturality (-(𝟙 K)) 0 p q

end BoundedSpectralSequenceNegationTests
