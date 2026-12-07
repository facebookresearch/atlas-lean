/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicTrivialCoefficientConnecting

/-!
# Genuine square-modulus cyclic coefficient boundaries

Over R = ℤ/n², let I be the actual image of multiplication by n. The subtype
and quotient give the short-exact sequence I → R → R/I. Its odd connecting
class sends the original quotient unit to n in I, and n annihilates I by the
actual square-modulus equation. Scalar coefficient diagrams retain this class
formula without requiring the scalar map to be invertible.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup.PositiveOrder.SquareBoundary

abbrev Ring (n : ℕ) := ZMod (n * n)
abbrev Coefficient (n : ℕ) : ModuleCat (Ring n) := ModuleCat.of (Ring n) (Ring n)

def orderMap (n : ℕ) : Ring n →ₗ[Ring n] Ring n := (n : ℕ) • LinearMap.id
def orderIdeal (n : ℕ) : Submodule (Ring n) (Ring n) := (orderMap n).range

lemma orderMap_apply (n : ℕ) (x : Ring n) : orderMap n x = (n : Ring n) * x := by
  simp only [orderMap, LinearMap.smul_apply, LinearMap.id_apply, nsmul_eq_mul]

lemma orderScalar_square_zero (n : ℕ) : (n : Ring n) * (n : Ring n) = 0 := by
  simp [← Nat.cast_mul]

lemma orderScalar_mem (n : ℕ) : (n : Ring n) ∈ orderIdeal n :=
  ⟨1, by rw [orderMap_apply, mul_one]⟩

def orderElement (n : ℕ) : orderIdeal n := ⟨(n : Ring n), orderScalar_mem n⟩

lemma orderIdeal_torsion (n : ℕ) (x : orderIdeal n) : (n : ℕ) • x = 0 := by
  obtain ⟨y, hy⟩ := x.property
  apply Subtype.ext
  change (n : ℕ) • x.val = 0
  rw [← hy, orderMap_apply, nsmul_eq_mul, ← mul_assoc, orderScalar_square_zero, zero_mul]

lemma orderScalar_ne_zero (n : ℕ) (hn : 1 < n) : (n : Ring n) ≠ 0 := by
  have hn0 : 0 < n := lt_trans (by decide : 0 < 1) hn
  have hlt : n < n * n := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hn hn0
  intro hz
  have hdiv : n * n ∣ n := (ZMod.natCast_eq_zero_iff n (n * n)).mp hz
  exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd hn0 hdiv)

abbrev Sequence (n : ℕ) [NeZero n] : ShortComplex (Rep (Ring n) (Group n)) :=
  submoduleTrivialSequence n (Coefficient n) (orderIdeal n)

abbrev shortExact (n : ℕ) [NeZero n] : (Sequence n).ShortExact :=
  submoduleTrivialShortExact n (Coefficient n) (orderIdeal n)

def quotientUnitCycle (n : ℕ) [NeZero n] : oddCoefficientCycles (Sequence n).X₃ :=
  submoduleQuotientNormCycle n (Coefficient n) (orderIdeal n) 1
    (by simpa only [nsmul_eq_mul, mul_one] using orderScalar_mem n)

def quotientUnitClass (n : ℕ) [NeZero n] (i : ℕ) (hi : Odd i) :
    groupCohomology (Sequence n).X₃ i :=
  (oddClassProjection (generator n) (generator_generates n) (Sequence n).X₃ i hi).hom
    (quotientUnitCycle n)

/-- The actual quotient-unit boundary is the original coefficient n in I. -/
lemma connecting_odd_unit (n : ℕ) [NeZero n] (i : ℕ) (hi : Odd i) :
    (groupCohomology.δ (shortExact n) i (i + 1) rfl).hom (quotientUnitClass n i hi) =
      trivialEvenClass n (ModuleCat.of (Ring n) (orderIdeal n)) (i + 1)
        (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)) (orderElement n) := by
  have h := submoduleConnecting_odd n (Coefficient n) (orderIdeal n) i hi 1
    (by simpa only [nsmul_eq_mul, mul_one] using orderScalar_mem n)
  simpa only [quotientUnitClass, quotientUnitCycle, orderElement, nsmul_eq_mul, mul_one] using h

/-- Its nonzero value is earned from the actual n-torsion ideal and coefficient n ≠ 0. -/
lemma connecting_odd_unit_ne_zero (n : ℕ) [NeZero n] (hn : 1 < n) (i : ℕ) (hi : Odd i) :
    (groupCohomology.δ (shortExact n) i (i + 1) rfl).hom (quotientUnitClass n i hi) ≠ 0 := by
  rw [connecting_odd_unit]
  apply (trivialEvenClass_eq_zero_iff n (ModuleCat.of (Ring n) (orderIdeal n)) (i + 1)
    (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)) (orderElement n)).not.mpr
  rintro ⟨x, hx⟩
  have hz : orderElement n = 0 := hx.symm.trans (orderIdeal_torsion n x)
  exact orderScalar_ne_zero n hn (congrArg Subtype.val hz)

lemma connecting_even_zero (n : ℕ) [NeZero n] (i : ℕ) [NeZero i] (hi : Even i) :
    groupCohomology.δ (shortExact n) i (i + 1) rfl = 0 :=
  trivialCoefficientConnecting_even_zero n
    (ModuleCat.submoduleCoefficientShortExact (Coefficient n) (orderIdeal n)) i hi

lemma connecting_zero (n : ℕ) [NeZero n] : groupCohomology.δ (shortExact n) 0 1 rfl = 0 :=
  trivialCoefficientConnecting_zero n
    (ModuleCat.submoduleCoefficientShortExact (Coefficient n) (orderIdeal n))

def scalarCoefficientMap (n : ℕ) (s : Ring n) : Coefficient n ⟶ Coefficient n :=
  ModuleCat.ofHom (s • (LinearMap.id : Ring n →ₗ[Ring n] Ring n))

lemma scalarCoefficientMap_apply (n : ℕ) (s x : Ring n) :
    (scalarCoefficientMap n s).hom x = s * x := rfl

def scalarPreservesIdeal (n : ℕ) (s : Ring n) :
    orderIdeal n ≤ (orderIdeal n).comap (scalarCoefficientMap n s).hom := by
  intro x hx
  change s • x ∈ orderIdeal n
  exact (orderIdeal n).smul_mem s hx

/-- The actual three-component scalar diagram, including its genuine quotient factor. -/
def scalarDiagram (n : ℕ) [NeZero n] (s : Ring n) : Sequence n ⟶ Sequence n :=
  Rep.trivialSubmoduleCoefficientDiagram (scalarCoefficientMap n s) (scalarPreservesIdeal n s)

def scalarOrderElement (n : ℕ) (s : Ring n) : orderIdeal n :=
  ⟨s * (n : Ring n), (orderIdeal n).smul_mem s (orderScalar_mem n)⟩

/-- Naturality evaluates the boundary under an actual scalar coefficient diagram. -/
lemma connecting_scalar_unit (n : ℕ) [NeZero n] (s : Ring n) (i : ℕ) (hi : Odd i) :
    (groupCohomology.δ (shortExact n) i (i + 1) rfl).hom
      ((groupCohomology.map (MonoidHom.id (Group n)) (scalarDiagram n s).τ₃ i).hom
        (quotientUnitClass n i hi)) =
      trivialEvenClass n (ModuleCat.of (Ring n) (orderIdeal n)) (i + 1)
        (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)) (scalarOrderElement n s) := by
  have h := congrArg
    (fun f : groupCohomology (Sequence n).X₃ i ⟶ groupCohomology (Sequence n).X₁ (i + 1) =>
      f.hom (quotientUnitClass n i hi))
    (groupCohomology.δ_naturality (shortExact n) (shortExact n) (scalarDiagram n s) i (i + 1) rfl)
  have hcoef := trivialEvenClass_coefficient n
    (ModuleCat.submoduleCoefficientRestrictedMap (scalarCoefficientMap n s) (scalarPreservesIdeal n s))
    (i + 1) (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)) (orderElement n)
  have hpoint :
      (ModuleCat.submoduleCoefficientRestrictedMap (scalarCoefficientMap n s)
        (scalarPreservesIdeal n s)).hom (orderElement n) = scalarOrderElement n s := by
    apply Subtype.ext
    rfl
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, connecting_odd_unit,
    hcoef, hpoint] using h.symm

end Rep.FiniteCyclicGroup.PositiveOrder.SquareBoundary
