/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.DifferentRamificationForms

/-!
# Tests for the different through the ramification groups

The two integral forms of Hilbert's formula agree, the integrand of (1.54) is antitone and
integrable, the sum over `s ≠ 1` vanishes when `G_0 = 1` (take `N = 0`), and (1.54) holds for a
given generator and in the bundled statement.
-/

open IsLocalRing IsDiscreteValuationRing

section Sums

variable {A B G : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] [Group G] [Fintype G] [DecidableEq G] [MulSemiringAction G B]
  [SMulCommClass G A B] {x : B}

/-- The two integral forms of (1.53) agree. -/
example [FaithfulSMul G B] (hx : Algebra.adjoin A {x} = ⊤) :
    ∫ u in Set.Ioi (-1 : ℝ),
        ((Nat.card (Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉) : ℝ) - 1) =
      Nat.card (Ideal.ramificationGroup G (maximalIdeal B) 0) *
        ∫ v in Set.Ioi (-1 : ℝ),
          (1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) := by
  rw [← sum_iG_eq_integral_card_sub_one hx, sum_iG_eq_card_mul_integral_upper hx]

/-- The integrand `1 - |G^v|⁻¹` of (1.54) is antitone, and integrable on `(-1, ∞)`. -/
example [FaithfulSMul G B] :
    Antitone (fun v : ℝ =>
        1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) ∧
      MeasureTheory.IntegrableOn (fun v : ℝ =>
        1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹)
        (Set.Ioi (-1)) :=
  ⟨antitone_one_sub_inv_card_upperRamificationGroup G,
    integrableOn_one_sub_inv_card_upperRamificationGroup G⟩

/-- When `G_0 = 1`, every term of the sum vanishes. -/
example (hx : Algebra.adjoin A {x} = ⊤)
    (h0 : Ideal.ramificationGroup G (maximalIdeal B) ((0 : ℕ) : ℤ) = ⊥) :
    ∑ s ∈ Finset.univ.erase (1 : G), iG x s = 0 := by
  rw [sum_iG_eq_sum_card_sub_one hx h0, Finset.range_zero, Finset.sum_empty]

end Sums

/-- (1.54) for a given generator of `B` over `A`. -/
example {A K L B : Type*} [CommRing A] [Field K] [CommRing B] [Field L] [Algebra A K]
    [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A B L] [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
    [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B]
    [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    [Algebra.HasSeparableResidueFieldsAt A B (maximalIdeal A)]
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] {x : B} (hx : Algebra.adjoin A {x} = ⊤) :
    ((emultiplicity (maximalIdeal B) (differentIdeal A B)).toNat : ℝ) /
        (maximalIdeal B).ramificationIdx A =
      ∫ v in Set.Ioi (-1 : ℝ),
        (1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) :=
  toNat_emultiplicity_differentIdeal_div_eq_integral K L hx

/-- Without a given generator: (1.54) from the separability of the residue field extension. -/
example {A K L B : Type*} [CommRing A] [Field K] [CommRing B] [Field L] [Algebra A K]
    [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A B L] [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
    [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B]
    [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    [Algebra.HasSeparableResidueFieldsAt A B (maximalIdeal A)]
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    ((emultiplicity (maximalIdeal B) (differentIdeal A B)).toNat : ℝ) /
        (maximalIdeal B).ramificationIdx A =
      ∫ v in Set.Ioi (-1 : ℝ),
        (1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) := by
  obtain ⟨h, hall⟩ :=
    different_ramification_properties_of_separable_residueField (A := A) (B := B) (G := G) K L
  exact (hall h.choose h.choose_spec).2.2.2.2
