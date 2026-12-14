/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailInfinityGrade
public import Mathlib.Algebra.Homology.Additive

/-!
# Finite resolution columns and the genuine infinity grade

A uniform upper bound on the actual second-index cells makes every sufficiently
high resolution-product tail zero. One of the original finite-quotient
projections is then an isomorphism. Its homology map is a coordinate of the
finite comparison, so that comparison is monic. Cancelling it kills the
restricted connecting map and gives the canonical infinity-grade isomorphism.

The original integer first index remains unrestricted. The bound is on the
actual resolution columns, not on a desired infinity comparison or its image.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

/-- Above a uniform resolution-column bound, every degree of the actual
chosen product tail is zero by its original coordinate universal property. -/
theorem dualResolutionTail_degree_isZero_of_upper_support (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((K.X i).X j))
    (a n : ℤ) (ha : b ≤ a) : IsZero ((K.dualResolutionTail a).X n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply K.dualResolutionTailDegree_hom_ext a n
  intro i j hij
  by_cases hj : a ≤ j
  · have ht : IsZero (Opposite.unop ((K.X i).X j)) := (hupper i j (ha.trans hj)).unop
    exact ht.eq_of_tgt _ _
  · rw [K.dualResolutionTailDegreeProjection_eq_zero a i j n hij (by omega),
      comp_zero, comp_zero]

/-- A sufficiently high actual resolution-product tail is the zero cochain
complex, with no assumption about the original first-index support. -/
theorem dualResolutionTail_isZero_of_upper_support (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((K.X i).X j))
    (a : ℤ) (ha : b ≤ a) : IsZero (K.dualResolutionTail a) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  ext n
  change 𝟙 ((K.dualResolutionTail a).X n) = 0
  exact (dualResolutionTail_degree_isZero_of_upper_support K b hupper a n ha).eq_zero_of_src _

variable [HasCountableProducts D]

/-- The original finite-comparison map is monic under actual finite-column
support: a sufficiently long quotient has zero kernel tail and is an isomorphism. -/
theorem finiteComparison_mono_of_upper_support (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((K.X i).X j)) (p n : ℤ) :
    Mono (finiteComparison K p n) := by
  let r := (b - (p + 1)).toNat
  have hr : b ≤ p + 1 + (r : ℤ) := by dsimp only [r]; omega
  have hz := dualResolutionTail_isZero_of_upper_support K b hupper
    (p + 1 + (r : ℤ)) hr
  let f := K.dualResolutionTailMap p (p + 1 + (r : ℤ)) (by omega)
  have hf : f = 0 := hz.eq_zero_of_src f
  letI : IsIso (cokernel.π f) := cokernel.π_of_zero hf
  letI : IsIso (homologyMap (cokernel.π f) n) := inferInstance
  exact mono_of_mono_fac (finiteComparison_π K p n r)

/-- Actual finite resolution support kills the restricted connecting map
by the kernel condition and the earned monicity of the finite comparison. -/
theorem restrictedConnecting_original_zero_of_upper_support (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((K.X i).X j)) (p n : ℤ) :
    kernel.ι (inverseConnecting K p n) ≫ connecting K p n = 0 := by
  letI : Mono (finiteComparison K (p + 1) (n + 1)) :=
    finiteComparison_mono_of_upper_support K b hupper (p + 1) (n + 1)
  apply (cancel_mono (finiteComparison K (p + 1) (n + 1))).1
  rw [Category.assoc, kernel.condition, zero_comp]

variable [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D]
  (hz : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))

/-- The actual total-homology grade comparison is an isomorphism under a
uniform upper bound on the mapped resolution columns. -/
theorem gradeToInitialInfinity_isIso_of_upper_support (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((K.X i).X j)) (p q : ℤ) :
    IsIso (gradeToInitialInfinity K hz p q) :=
  (gradeToInitialInfinity_isIso_iff K hz p q).mpr
    (restrictedConnecting_original_zero_of_upper_support K b hupper p (p + q))

/-- The genuine initial infinity quotient is the original total-homology
image grade when the actual resolution columns have a uniform upper bound. -/
def initialInfinityGradeIsoOfUpperSupport (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((K.X i).X j)) (p q : ℤ) :
    initialPageInfinity K.dualResolutionTailSpectralSequence (p, q) ≅ grade K p (p + q) := by
  letI : IsIso (gradeToInitialInfinity K hz p q) :=
    gradeToInitialInfinity_isIso_of_upper_support K hz b hupper p q
  exact (asIso (gradeToInitialInfinity K hz p q)).symm

/-- The inverse of the finite-column grade isomorphism is the same
original grade-to-infinity comparison, not a separately chosen map. -/
@[simp]
theorem initialInfinityGradeIsoOfUpperSupport_inv (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((K.X i).X j)) (p q : ℤ) :
    (initialInfinityGradeIsoOfUpperSupport K hz b hupper p q).inv =
      gradeToInitialInfinity K hz p q := rfl

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
