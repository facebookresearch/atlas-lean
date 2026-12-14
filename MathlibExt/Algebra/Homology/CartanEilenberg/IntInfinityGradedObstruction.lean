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

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyDerivedComparison
public import MathlibExt.Algebra.Homology.ResolutionProductTailFiniteColumns

/-!
# Ordinary CE second pages and the genuine infinity-grade obstruction

Let `Q` be an integer injective Cartan–Eilenberg resolution of an arbitrary
unbounded cochain complex `A`, and let `F` be additive between independent
abelian categories. The native second-family sequence is formed from
`F.op.mapBicomplexInt Q.bicomplex`. Its ordinary second page is
`RᵖF(HᑫA)`, through the stored homology injective resolution and native phase
untwisting. Its genuine infinity quotient belongs to the exact sequence from
the original chosen product-total homology grade to the restricted connecting
image.

The constructed grade map is an isomorphism exactly when the connecting map
vanishes on its finite-detected kernel. A separate uniform bound on the actual
mapped resolution columns earns that vanishing and the canonical grade
isomorphism. The original integer cohomology degree remains unrestricted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  (F : C ⥤ D) [F.Additive]

local notation "K" => F.op.mapBicomplexInt Q.bicomplex

/-- The original CE resolution field gives the actual negative-column
vanishing after the additive coefficient functor. -/
theorem secondFamilyMappedNegativeSupport :
    ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j) := by
  intro i j hj
  change IsZero (F.op.obj ((Q.bicomplex.X i).X j))
  exact F.op.map_isZero (Q.vanishes i j hj)

variable [K.HasTotal (.down ℤ)] [HasCountableProducts D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D]

/-- The original total-homology grade maps to the genuine infinity term of
the same native second-family spectral sequence. -/
def secondFamilyGradeToInfinity (p q : ℤ) : grade K p (p + q) ⟶
    initialPageInfinity K.dualResolutionTailSpectralSequence (p, q) :=
  gradeToInitialInfinity K (Q.secondFamilyMappedNegativeSupport F) p q

/-- The actual CE infinity page belongs to the original homology-grade and
restricted-connecting short complex. -/
def secondFamilyInfinityGradeSequence (p q : ℤ) : ShortComplex D :=
  initialInfinityGradeSequence K (Q.secondFamilyMappedNegativeSupport F) p q

/-- This CE sequence is short exact without a vanishing or compatible-lift
assumption; its end objects are the original grade and connecting image. -/
theorem secondFamilyInfinityGradeSequence_shortExact (p q : ℤ) :
    (Q.secondFamilyInfinityGradeSequence F p q).ShortExact :=
  initialInfinityGradeSequence_shortExact K (Q.secondFamilyMappedNegativeSupport F) p q

/-- The canonical CE grade comparison is an isomorphism precisely when
the original first-layer connecting map kills its finite-detected kernel. -/
theorem secondFamilyGradeToInfinity_isIso_iff (p q : ℤ) :
    IsIso (Q.secondFamilyGradeToInfinity F p q) ↔
      kernel.ι (inverseConnecting K p (p + q)) ≫ connecting K p (p + q) = 0 :=
  gradeToInitialInfinity_isIso_iff K (Q.secondFamilyMappedNegativeSupport F) p q

section OrdinarySecondPage

variable [HasInjectiveResolutions C]

/-- The same native sequence has its ordinary second-page computation and
its genuine infinity-grade obstruction sequence, with no additional outcome
isomorphism supplied to either construction. -/
theorem secondFamily_ordinaryPageTwo_and_infinityGrade (p : ℕ) (q : ℤ) :
    Nonempty ((K.dualResolutionTailSpectralSequence.page 2).X ((p : ℤ), q) ≅
      (F.rightDerived p).obj (A.homology q)) ∧
    (Q.secondFamilyInfinityGradeSequence F (p : ℤ) q).ShortExact ∧
    (IsIso (Q.secondFamilyGradeToInfinity F (p : ℤ) q) ↔
      kernel.ι (inverseConnecting K (p : ℤ) ((p : ℤ) + q)) ≫
        connecting K (p : ℤ) ((p : ℤ) + q) = 0) :=
  ⟨⟨Q.secondFamilyPageTwoDerivedIso F p q⟩,
    Q.secondFamilyInfinityGradeSequence_shortExact F (p : ℤ) q,
    Q.secondFamilyGradeToInfinity_isIso_iff F (p : ℤ) q⟩

end OrdinarySecondPage

/-- Actual finite mapped resolution columns earn the canonical CE infinity
grade isomorphism, without a bound on the original complex degree. -/
def secondFamilyInfinityGradeIsoOfFiniteColumns (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((K.X i).X j)) (p q : ℤ) :
    initialPageInfinity K.dualResolutionTailSpectralSequence (p, q) ≅ grade K p (p + q) :=
  initialInfinityGradeIsoOfUpperSupport K (Q.secondFamilyMappedNegativeSupport F) b hupper p q

/-- The finite-column grade isomorphism retains the actual original
grade-to-infinity morphism as its inverse. -/
@[simp]
theorem secondFamilyInfinityGradeIsoOfFiniteColumns_inv (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((K.X i).X j)) (p q : ℤ) :
    (Q.secondFamilyInfinityGradeIsoOfFiniteColumns F b hupper p q).inv =
      Q.secondFamilyGradeToInfinity F p q :=
  initialInfinityGradeIsoOfUpperSupport_inv K (Q.secondFamilyMappedNegativeSupport F) b hupper p q

/-- A finite upper bound on the supplied CE resolution columns remains an
actual upper bound after the additive coefficient functor. -/
theorem secondFamilyMappedUpperSupport (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((Q.bicomplex.X i).X j)) :
    ∀ i j : ℤ, b ≤ j → IsZero ((K.X i).X j) := by
  intro i j hj
  change IsZero (F.op.obj ((Q.bicomplex.X i).X j))
  exact F.op.map_isZero (hupper i j hj)

/-- A genuinely finite-column CE resolution gives the canonical infinity
grade of its original coefficient product total, even when `A` is unbounded. -/
def secondFamilyInfinityGradeIsoOfFiniteResolution (b : ℤ)
    (hupper : ∀ i j : ℤ, b ≤ j → IsZero ((Q.bicomplex.X i).X j)) (p q : ℤ) :
    initialPageInfinity K.dualResolutionTailSpectralSequence (p, q) ≅ grade K p (p + q) :=
  Q.secondFamilyInfinityGradeIsoOfFiniteColumns F b
    (Q.secondFamilyMappedUpperSupport F b hupper) p q

end CochainComplex.InjectiveCartanEilenbergResolutionInt
