/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.RingTheory.Ideal.AssociatedGraded.Module
public import MathlibExt.RingTheory.Ideal.AssociatedGraded.HilbertFunction
public import Mathlib.RingTheory.Length
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Hilbert--Samuel length functions

For a finite module `M` over a Noetherian ring `R`, and an ideal `I` whose
quotient is Artinian, this file records the finite length of each associated-
graded module piece as a natural number.  Their partial sums give an elementary
Hilbert--Samuel function with a total successor recurrence.

For a maximal ideal, the already defined finrank-valued Hilbert function of
the associated graded ring agrees, after casting to `ENat`, with the
`R`-module length of the corresponding ring piece.

This file contains no ideal-of-definition predicate, total associated-graded
module, filtration-length theorem, eventual polynomiality, or dimension
result.

## Main declarations

* `Ideal.associatedGradedModuleLengthFunction`
* `Ideal.associatedGradedModuleLengthFunction_cast`
* `Ideal.hilbertSamuelFunction`
* `Ideal.hilbertSamuelFunction_zero`
* `Ideal.hilbertSamuelFunction_succ`
* `Ideal.hilbertSamuelFunction_monotone`
* `Ideal.associatedGradedHilbertFunction_cast_eq_length`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Ideal

universe u v

/-- The natural value of the extended length of the degree-`n` associated-graded
piece. Actual finite-length hypotheses are retained in the cast-back theorem. -/
def associatedGradedModuleLengthFunction
    {R : Type u} [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ :=
  (Module.length (R ⧸ I) (I.AssociatedGradedModulePiece M n)).toNat

/-- Casting the natural-valued associated-graded module length back to `ENat`
recovers the original module length. -/
theorem associatedGradedModuleLengthFunction_cast
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [IsArtinianRing (R ⧸ I)]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (n : ℕ) :
    (I.associatedGradedModuleLengthFunction M n : ENat) =
      Module.length (R ⧸ I) (I.AssociatedGradedModulePiece M n) := by
  let hfin : Module.Finite (R ⧸ I) (I.AssociatedGradedModulePiece M n) :=
    inferInstance
  have hfl : IsFiniteLength (R ⧸ I) (I.AssociatedGradedModulePiece M n) :=
    ((IsArtinianRing.tfae (R ⧸ I)
      (I.AssociatedGradedModulePiece M n)).out 1 4).mp hfin
  exact ENat.natCast_toNat_eq_self.mpr
    (Module.length_ne_top_iff.mpr hfl)

/-- The cumulative Hilbert--Samuel function, normalized as the sum of the
associated-graded piece lengths in degrees strictly below `n`. -/
def hilbertSamuelFunction
    {R : Type u} [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, I.associatedGradedModuleLengthFunction M i

@[simp]
theorem hilbertSamuelFunction_zero
    {R : Type u} [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    I.hilbertSamuelFunction M 0 = 0 := by
  simp [hilbertSamuelFunction]

@[simp]
theorem hilbertSamuelFunction_succ
    {R : Type u} [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    I.hilbertSamuelFunction M (n + 1) =
      I.hilbertSamuelFunction M n +
        I.associatedGradedModuleLengthFunction M n := by
  simp [hilbertSamuelFunction, Finset.sum_range_succ]

/-- The cumulative Hilbert--Samuel function is monotone. -/
theorem hilbertSamuelFunction_monotone
    {R : Type u} [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    Monotone (I.hilbertSamuelFunction M) := by
  intro a b hab
  unfold hilbertSamuelFunction
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    (fun _ _ _ => Nat.zero_le _)

/-- For a maximal ideal, the finrank-valued associated-graded Hilbert
function agrees with the `R`-module length of the same ring piece. -/
theorem associatedGradedHilbertFunction_cast_eq_length
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [I.IsMaximal] (n : ℕ) :
    (I.associatedGradedHilbertFunction n : ENat) =
      Module.length R (I.AssociatedGradedPiece n) := by
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  calc
    (I.associatedGradedHilbertFunction n : ENat) =
        Module.length (R ⧸ I) (I.AssociatedGradedPiece n) := by
      simp only [associatedGradedHilbertFunction,
        Module.length_eq_finrank]
    _ = Module.length R (I.AssociatedGradedPiece n) :=
      (Module.length_eq_of_surjective (S := R) (R := R ⧸ I)
        Ideal.Quotient.mk_surjective).symm

end Ideal
