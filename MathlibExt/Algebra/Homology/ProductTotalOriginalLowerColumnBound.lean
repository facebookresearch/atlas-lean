/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailInfinityQuotient
public import MathlibExt.Algebra.Homology.ResolutionProductTailGradedObstruction
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
meta import Lean.Elab.Tactic.Omega

/-!
# Bounded original-tail images and their genuine infinity quotient

Original lower-column support makes one finite-window homology
projection invertible and earns finite-comparison monicity. The existing
finite-detected grade map followed by the inverse of the genuine
infinity-quotient comparison gives the canonical grade reader. Its
invertibility follows from the existing restricted-connecting criterion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (b : ℤ) (hbelow : ∀ i r : ℤ, i < b → IsZero ((M.X i).X r))

include hbelow

/-- The actual tail is zero in degree n when its cutoff exceeds n-b. -/
theorem dualResolutionTail_degree_isZero_of_lower_columns
    (cut n : ℤ) (hcut : n - b < cut) : IsZero ((M.dualResolutionTail cut).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply (M.dualResolutionTailDegreeFanIsLimit cut n).hom_ext
  intro j
  have hz := (hbelow (n - (cut + (j.as : ℤ))) (cut + (j.as : ℤ)) (by omega)).unop
  exact hz.eq_of_tgt _ _

/-- Original finite-window homology is an Iso when the later tail vanishes in two degrees. -/
theorem dualResolutionTail_window_homology_isIso_of_lower_columns
    (a cut n : ℤ) (hacut : a ≤ cut) (hcut : n + 1 - b < cut) :
    IsIso (homologyMap (cokernel.π (M.dualResolutionTailMap a cut hacut)) n) := by
  let S := ShortComplex.cokernelSequence (M.dualResolutionTailMap a cut hacut)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := by infer_instance
      epi_g := by infer_instance }
  have hX : IsZero (S.X₁.X n) :=
    dualResolutionTail_degree_isZero_of_lower_columns M b hbelow cut n (by omega)
  have hX' : IsZero (S.X₁.X (n + 1)) :=
    dualResolutionTail_degree_isZero_of_lower_columns M b hbelow cut (n + 1) hcut
  have hH : IsZero (S.X₁.homology n) :=
    IsZero.of_epi (S.X₁.homologyπ n) (IsZero.of_mono (S.X₁.iCycles n) hX)
  have hH' : IsZero (S.X₁.homology (n + 1)) :=
    IsZero.of_epi (S.X₁.homologyπ (n + 1))
      (IsZero.of_mono (S.X₁.iCycles (n + 1)) hX')
  haveI : Mono (homologyMap S.g n) :=
    (hS.homology_exact₂ n).mono_g (hH.eq_of_src _ _)
  haveI : Epi (homologyMap S.g n) :=
    (hS.homology_exact₃ n (n + 1) (by rfl)).epi_f (hH'.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (homologyMap S.g n)

section FiniteDetection

variable [HasCountableProducts C]

/-- One sufficiently long original window makes the full finite-detector map monic. -/
theorem finiteComparison_mono_of_lower_columns (a n : ℤ) :
    Mono (finiteComparison M a n) := by
  let r := (n - b - a).toNat + 1
  have hcut : n + 1 - b < a + 1 + (r : ℤ) := by
    dsimp only [r]
    omega
  haveI : IsIso (homologyMap (cokernel.π
      (M.dualResolutionTailMap a (a + 1 + (r : ℤ)) (by omega))) n) :=
    dualResolutionTail_window_homology_isIso_of_lower_columns M b hbelow
      a (a + 1 + (r : ℤ)) n (by omega) hcut
  exact mono_of_mono_fac (finiteComparison_π M a n r)

/-- The restricted connecting class is zero by the earned monic detector comparison. -/
theorem productTotal_restrictedConnecting_zero_of_lower_columns (p q : ℤ) :
    kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q) = 0 := by
  haveI : Mono (finiteComparison M (p + 1) (p + q + 1)) :=
    finiteComparison_mono_of_lower_columns M b hbelow (p + 1) (p + q + 1)
  apply (cancel_mono (finiteComparison M (p + 1) (p + q + 1))).1
  simpa only [inverseConnecting, Category.assoc, zero_comp] using
    kernel.condition (inverseConnecting M p (p + q))

section GenuineInfinity

variable [LocallySmall.{v} C] [WellPowered.{v} C]
    [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

/-- Current genuine infinity reads the ORIGINAL homology-image grade under actual lower support. -/
theorem productTotalOriginalGradeToInfinity_isIso_of_lower_columns (p q : ℤ) :
    IsIso (gradeToFiniteDetectedQuotient M p (p + q) ≫
      (originalInitialInfinityDetectedIsoAll M hneg p q).inv) := by
  letI : IsIso (gradeToFiniteDetectedQuotient M p (p + q)) :=
    (gradeToFiniteDetectedQuotient_isIso_iff M p (p + q)).2
      (productTotal_restrictedConnecting_zero_of_lower_columns M b hbelow p q)
  infer_instance

/-- The current direct reader identifies SAME-sequence infinity with the ORIGINAL image grade. -/
def productTotalOriginalLowerColumnInfinityGradeIso (p q : ℤ) :
    CategoryTheory.SpectralSequence.initialPageInfinity M.dualResolutionTailSpectralSequence
        (p, q) ≅ grade M p (p + q) := by
  letI := productTotalOriginalGradeToInfinity_isIso_of_lower_columns M b hbelow hneg p q
  exact (asIso (gradeToFiniteDetectedQuotient M p (p + q) ≫
    (originalInitialInfinityDetectedIsoAll M hneg p q).inv)).symm

/-- Its inverse is exactly the original direct grade reader. -/
theorem productTotalOriginalLowerColumnInfinityGradeIso_inv (p q : ℤ) :
    (productTotalOriginalLowerColumnInfinityGradeIso M b hbelow hneg p q).inv =
      gradeToFiniteDetectedQuotient M p (p + q) ≫
        (originalInitialInfinityDetectedIsoAll M hneg p q).inv := rfl

/-- Lower support gives an actual zero endpoint for the original image filtration. -/
theorem productTotalOriginalImage_isZero_of_lower_columns (p n : ℤ) (hp : n - b < p) :
    IsZero (imagePiece M p n) := by
  have hx := dualResolutionTail_degree_isZero_of_lower_columns M b hbelow p n hp
  have hc := IsZero.of_mono ((M.dualResolutionTail p).iCycles n) hx
  have hh := IsZero.of_epi ((M.dualResolutionTail p).homologyπ n) hc
  exact IsZero.of_epi (factorThruImage (toTotal M p n)) hh

end GenuineInfinity
end FiniteDetection
end HomologicalComplex₂
