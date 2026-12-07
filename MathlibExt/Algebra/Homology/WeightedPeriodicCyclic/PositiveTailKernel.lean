/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.NegativeColumnComparison
public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.SBI

/-!
# The positive-tail kernel of the Laurent-to-cyclic quotient

The quotient from the Laurent complex to the cyclic complex kills precisely
the exponents j ≥ 1. Natural-number column i of the weight-(p+1) negative
model, shifted by -2, is the same factor at j=i+1. This gives the actual
kernel sequence NC(p+1)[-2] → P(p) → CY(p).

This sequence is distinct from the first/S sequence: the latter retains
G(p) as its kernel. Neither sequence requires a comparison between
homology and an inverse limit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u w

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.PositiveTailKernel

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

/-- The actual positive-tail factor is negative column i at Laurent exponent i+1. -/
def factorIso (i : ℕ) :
    (G.weight ((p + 1) + (i : ℤ))).X ((n - 2) - 2 * (i : ℤ)) ≅
      factors G p n ((i : ℤ) + 1) :=
  eqToIso (by dsimp [factors]; congr 2 <;> omega)

/-- Insert the shifted negative coefficients into the actual positive Laurent tail. -/
def insert : GradedMixedCochainModels.term G (p + 1) (n - 2) ⟶
    LaurentProduct.laurent (factors G p n) := ModuleCat.ofHom
  { toFun x := ⟨fun j => if hj : 1 ≤ j then
      let i := (j - 1).toNat
      ((factorIso G p n i).hom ≫
        eqToHom (show factors G p n ((i : ℤ) + 1) = factors G p n j by
          have hi : (i : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
          rw [hi]; congr 1; omega)) (x i)
      else 0, ⟨0, fun j hj => by simp [show ¬ 1 ≤ j by omega]⟩⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      funext j
      by_cases hj : 1 ≤ j <;> simp [hj, map_add]
    map_smul' := by
      intro r x
      apply Subtype.ext
      funext j
      by_cases hj : 1 ≤ j <;> simp [hj, map_smul] }

/-- The insertion retains the original coefficient at the actual exponent i+1. -/
@[simp]
theorem insert_apply (i : ℕ)
    (x : GradedMixedCochainModels.term G (p + 1) (n - 2)) :
    (insert G p n x).val ((i : ℤ) + 1) = (factorIso G p n i).hom (x i) := by
  have hi : (((i : ℤ) + 1 - 1).toNat) = i := by simp
  simp [insert, show 1 ≤ (i : ℤ) + 1 by omega, hi]

/-- The insertion has zero coefficients throughout the nonpositive part. -/
@[simp]
theorem insert_apply_nonpos (j : ℤ) (hj : j ≤ 0)
    (x : GradedMixedCochainModels.term G (p + 1) (n - 2)) :
    (insert G p n x).val j = 0 := by
  simp [insert, show ¬ 1 ≤ j by omega]

/-- Read the actual positive Laurent coefficients as a shifted negative product. -/
def read : LaurentProduct.laurent (factors G p n) ⟶
    GradedMixedCochainModels.term G (p + 1) (n - 2) := ModuleCat.ofHom
  { toFun x i := (factorIso G p n i).inv (x.val ((i : ℤ) + 1))
    map_add' := by intro x y; funext i; exact map_add _ _ _
    map_smul' := by intro r x; funext i; exact map_smul _ _ _ }

/-- The positive-tail readout is an actual degreewise retraction of insertion. -/
@[reassoc (attr := simp)]
theorem insert_read : insert G p n ≫ read G p n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  intro x
  funext i
  change (factorIso G p n i).inv ((insert G p n x).val ((i : ℤ) + 1)) = x i
  rw [insert_apply]
  exact ConcreteCategory.congr_hom (factorIso G p n i).hom_inv_id (x i)

/-- The actual cyclic quotient kills exactly the inserted positive part. -/
@[reassoc]
theorem insert_project : insert G p n ≫ CyclicQuotient.project G p n = 0 := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hj : j ≤ 0
  · simp [CyclicQuotient.project, hj, insert_apply_nonpos G p n j hj]
  · simp [CyclicQuotient.project, hj]

/-- A Laurent vector killed by the quotient is reconstructed from its actual positive coefficients. -/
theorem reconstruct (x : LaurentProduct.laurent (factors G p n))
    (hx : CyclicQuotient.project G p n x = 0) : insert G p n (read G p n x) = x := by
  apply Subtype.ext
  funext j
  by_cases hj : j ≤ 0
  · have h := congrArg (fun y : CyclicQuotient.term G p n => y.val.val j) hx
    have hzero : x.val j = 0 := by simpa [CyclicQuotient.project, hj] using h
    rw [insert_apply_nonpos G p n j hj, hzero]
  · let i : ℕ := (j - 1).toNat
    have hi : (i : ℤ) + 1 = j := by
      have h : (i : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
      omega
    rw [← hi, insert_apply]
    exact ConcreteCategory.congr_hom (factorIso G p n i).inv_hom_id (x.val ((i : ℤ) + 1))

/-- The actual positive-tail coefficient short complex. -/
def termSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (insert G p n) (CyclicQuotient.project G p n) (insert_project G p n)

/-- The Laurent-to-cyclic quotient has precisely the shifted negative product as its degreewise kernel. -/
theorem termSequence_shortExact : (termSequence G p n).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact ⟨read G p n x, reconstruct G p n x hx⟩
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    have h := congrArg (read G p n) hxy
    have hx := ConcreteCategory.congr_hom (insert_read G p n) x
    have hy := ConcreteCategory.congr_hom (insert_read G p n) y
    exact hx.symm.trans (h.trans hy)
  epi_g := inferInstance

variable {G} (M : ∀ q : ℤ, NegativeCyclicModel G q)

/-- The original negative complex includes into its weight's exponent-zero Laurent stage. -/
def nonnegativeInclusion (p : ℤ) : (M p).complex ⟶ LaurentDifferential.complex M p :=
  (CategoryTheory.shiftFunctorZero (CochainComplex (ModuleCat.{u} R) ℤ) ℤ).inv.app _ ≫
    NegativeColumnComparison.inclusion M p 0

/-- Normalize the actual weight-(p+1) Laurent shift to its literal weight-p target. -/
def shiftedPeriodicity (p : ℤ) : LaurentDifferential.complex M (p + 1) ⟶
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj
      (LaurentDifferential.complex M p) :=
  (Periodicity.iso M (p + 1)).hom ≫
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map
      (eqToHom (show LaurentDifferential.complex M (p + 1 - 1) =
        LaurentDifferential.complex M p by congr 1; omega))

/-- The actual positive-tail cochain map uses the existing negative-stage inclusion and Laurent shift. -/
def map (p : ℤ) :
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-2 : ℤ)).obj (M (p + 1)).complex ⟶
      LaurentDifferential.complex M p :=
  (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-2 : ℤ)).map
      (nonnegativeInclusion M (p + 1) ≫ shiftedPeriodicity M p) ≫
    (CategoryTheory.shiftFunctorAdd' (CochainComplex (ModuleCat.{u} R) ℤ)
      2 (-2) 0 (by omega)).inv.app _ ≫
    (CategoryTheory.shiftFunctorZero (CochainComplex (ModuleCat.{u} R) ℤ) ℤ).hom.app _

/-- The actual positive-tail cochain map has its shifted normalized negative coefficients. -/
theorem map_f (p n : ℤ) : (map M p).f n =
    ((M (p + 1)).complex.shiftFunctorObjXIso (-2) n (n - 2) (by omega)).hom ≫
      ((M (p + 1)).termIso (n - 2)).hom ≫ insert G p n := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  funext j
  by_cases hj : j ≤ 0
  · have hj' : ¬ (0 : ℤ) ≤ j - 1 := by omega
    simp [map, nonnegativeInclusion, shiftedPeriodicity, NegativeColumnComparison.inclusion,
      NegativeColumnComparison.stageIso, NegativeColumnComparison.shiftedTermIso,
      LocalizedStages.embedding, LaurentProduct.embed, Periodicity.uCoeff,
      hj', insert_apply_nonpos G p n j hj]
  · let i : ℕ := (j - 1).toNat
    have hi : (i : ℤ) + 1 = j := by
      have h : (i : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
      omega
    rw [← hi]
    have hdeg : n + -2 + 2 = n := by omega
    have hw : p + 1 - 1 = p := by omega
    simp [map, nonnegativeInclusion, shiftedPeriodicity, NegativeColumnComparison.inclusion,
      NegativeColumnComparison.stageIso, NegativeColumnComparison.shiftedTermIso,
      LocalizedStages.embedding, LaurentProduct.embed, Periodicity.uCoeff,
      insert_apply, factorIso, NegativeColumnComparison.termIso_apply,
      NegativeColumnComparison.factorIso, NegativeColumnComparison.exponentEquiv,
      CochainComplex.shiftFunctorAdd'_inv_app_f',
      CochainComplex.shiftFunctorZero_inv_app_f, CochainComplex.shiftFunctorZero_hom_app_f,
      HomologicalComplex.XIsoOfEq, factors, hdeg, hw]

/-- The actual positive-tail cochain map is killed by the Laurent-to-cyclic quotient. -/
@[reassoc]
theorem map_projection (p : ℤ) : map M p ≫ CyclicQuotient.projection M p = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, map_f, Category.assoc, insert_project,
    CategoryTheory.Limits.comp_zero, HomologicalComplex.zero_f_apply]

/-- The actual localization short complex uses NC(p+1)[-2], P(p), and CY(p). -/
def sequence (p : ℤ) : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (map M p) (CyclicQuotient.projection M p) (map_projection M p)

/-- The actual positive-tail localization sequence is short exact in every degree. -/
theorem sequence_shortExact (p : ℤ) : (sequence M p).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  let e : (sequence M p).map (HomologicalComplex.eval (ModuleCat R) (.up ℤ) n) ≅
      termSequence G p n := ShortComplex.isoMk
    (((M (p + 1)).complex.shiftFunctorObjXIso (-2) n (n - 2) (by omega)) ≪≫
      (M (p + 1)).termIso (n - 2)) (Iso.refl _) (Iso.refl _)
    (by simpa [sequence, termSequence] using (map_f M p n).symm) (by rfl)
  exact ShortComplex.shortExact_of_iso e.symm (termSequence_shortExact G p n)

/-- Native uniqueness of kernels identifies the actual Laurent quotient kernel with NC(p+1)[-2]. -/
def kernelIso (p : ℤ) :
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-2 : ℤ)).obj (M (p + 1)).complex ≅
      kernel (CyclicQuotient.projection M p) :=
  (sequence_shortExact M p).fIsKernel.conePointUniqueUpToIso (kernelIsKernel _)

/-- The canonical localization boundary is the native connecting map of the earned positive-tail SES. -/
def boundary (p n : ℤ) : (CyclicQuotient.complex M p).homology n ⟶
    ((shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-2 : ℤ)).obj
      (M (p + 1)).complex).homology (n + 1) :=
  (sequence_shortExact M p).δ n (n + 1) rfl

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The positive-tail SES supplies its native localization triangle. -/
def triangle (p : ℤ) : CategoryTheory.Pretriangulated.Triangle (DerivedCategory (ModuleCat.{u} R)) :=
  DerivedCategory.triangleOfSES (sequence_shortExact M p)

/-- The actual localization triangle is distinguished by the native SES theorem. -/
theorem triangle_distinguished (p : ℤ) :
    triangle M p ∈ CategoryTheory.Pretriangulated.distTriang (DerivedCategory (ModuleCat.{u} R)) :=
  DerivedCategory.triangleOfSES_distinguished (sequence_shortExact M p)

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.PositiveTailKernel
