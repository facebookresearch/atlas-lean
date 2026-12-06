/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicTrivialCoefficients

/-!
# Actual modular coefficient inclusion and reduction at arbitrary cyclic order

The coefficient inclusion ℤ/n → ℤ/n² is obtained from the native additive
modular quotient and multiplication by n. Reduction is the native modular
cast. Their maps on native Cₙ cohomology are evaluated in every odd and
positive even degree. Reduction annihilates every n-torsion coefficient in
ℤ/n² by integer cancellation, without a field or characteristic-zero premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup.PositiveOrder

abbrev modularCoefficient (n : ℕ) : ModuleCat ℤ := ModuleCat.of ℤ (ZMod n)

def modularReduction (n : ℕ) : modularCoefficient (n * n) ⟶ modularCoefficient n :=
  ModuleCat.ofHom
    ((ZMod.castHom (dvd_mul_right n n) (ZMod n)).toAddMonoidHom.toIntLinearMap)

@[simp]
lemma modularReduction_intCast (n : ℕ) (a : ℤ) :
    (modularReduction n).hom (a : ZMod (n * n)) = (a : ZMod n) :=
  map_intCast _ a

private def modularInclusionLiftData (n : ℕ) :
    { f : ℤ →+ ZMod (n * n) // f n = 0 } :=
  ⟨(n : ℕ) • Int.castAddHom (ZMod (n * n)), by
    change (n : ℕ) • ((n : ℤ) : ZMod (n * n)) = 0
    simp [nsmul_eq_mul, ← Nat.cast_mul]⟩

/-- The actual noninvertible inclusion, factored through the native modular quotient. -/
def modularInclusion (n : ℕ) : modularCoefficient n ⟶ modularCoefficient (n * n) :=
  ModuleCat.ofHom ((ZMod.lift n (modularInclusionLiftData n)).toIntLinearMap)

@[simp]
lemma modularInclusion_intCast (n : ℕ) (a : ℤ) :
    (modularInclusion n).hom (a : ZMod n) =
      (n : ZMod (n * n)) * (a : ZMod (n * n)) := by
  simp [modularInclusion, modularInclusionLiftData, nsmul_eq_mul]

lemma modularInclusion_one (n : ℕ) :
    (modularInclusion n).hom (1 : ZMod n) = (n : ZMod (n * n)) := by
  simpa only [Int.cast_one, mul_one] using modularInclusion_intCast n 1

lemma modularReduction_one (n : ℕ) :
    (modularReduction n).hom (1 : ZMod (n * n)) = (1 : ZMod n) := by
  simpa only [Int.cast_one] using modularReduction_intCast n 1

lemma modularReduction_inclusion (n : ℕ) : modularInclusion n ≫ modularReduction n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  change (modularReduction n).hom ((modularInclusion n).hom (a : ZMod n)) = 0
  rw [modularInclusion_intCast]
  change (ZMod.castHom (dvd_mul_right n n) (ZMod n))
    ((n : ZMod (n * n)) * (a : ZMod (n * n))) = 0
  rw [map_mul, map_natCast, map_intCast]
  simp only [ZMod.natCast_self, zero_mul]

/-- Reduction annihilates the actual n-torsion in ℤ/n², by integer cancellation. -/
lemma modularReduction_torsion (n : ℕ) [NeZero n] (x : ZMod (n * n))
    (hx : (n : ℕ) • x = 0) : (modularReduction n).hom x = 0 := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have hcast : (((n : ℤ) * a : ℤ) : ZMod (n * n)) = 0 := by
    simpa only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] using hx
  have hdiv : ((n * n : ℕ) : ℤ) ∣ (n : ℤ) * a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) * a) (n * n)).mp hcast
  obtain ⟨b, hb⟩ := hdiv
  have hn : (n : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (NeZero.ne n)
  have ha : a = (n : ℤ) * b := by
    apply mul_left_cancel₀ hn
    simpa only [Nat.cast_mul, mul_assoc] using hb
  rw [modularReduction_intCast, ha, Int.cast_mul, Int.cast_natCast]
  simp only [ZMod.natCast_self, zero_mul]

abbrev modularReductionRep (n : ℕ) [NeZero n] :
    trivialCoefficientRep n (modularCoefficient (n * n)) ⟶
      trivialCoefficientRep n (modularCoefficient n) :=
  (Rep.trivialFunctor ℤ (Group n)).map (modularReduction n)

abbrev modularInclusionRep (n : ℕ) [NeZero n] :
    trivialCoefficientRep n (modularCoefficient n) ⟶
      trivialCoefficientRep n (modularCoefficient (n * n)) :=
  (Rep.trivialFunctor ℤ (Group n)).map (modularInclusion n)

/-- The actual reduction is zero in every odd cohomological degree. -/
lemma modularReduction_odd_zero (n : ℕ) [NeZero n] (d : ℕ) (hd : Odd d) :
    groupCohomology.map (MonoidHom.id (Group n)) (modularReductionRep n) d = 0 := by
  apply (cancel_epi (oddClassProjection (generator n) (generator_generates n)
    (trivialCoefficientRep n (modularCoefficient (n * n))) d hd)).1
  rw [oddClassProjection_naturality]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : (n : ℕ) • x.val = 0 := by
    have h := LinearMap.mem_ker.mp x.property
    simpa only [trivialNorm_apply] using h
  have hzero : (oddCoefficientCyclesMap (generator n) (modularReductionRep n)).hom x = 0 := by
    apply Subtype.ext
    simpa only [oddCoefficientCyclesMap_apply, modularReductionRep,
      Rep.trivialFunctor_map_hom] using modularReduction_torsion n x.val hx
  change (oddClassProjection (generator n) (generator_generates n)
    (trivialCoefficientRep n (modularCoefficient n)) d hd).hom
      ((oddCoefficientCyclesMap (generator n) (modularReductionRep n)).hom x) = 0
  rw [hzero, map_zero]

/-- The actual reduction sends the even coefficient unit to the even coefficient unit. -/
lemma modularReduction_even_unit (n : ℕ) [NeZero n] (d : ℕ) [NeZero d] (hd : Even d) :
    groupCohomology.map (MonoidHom.id (Group n)) (modularReductionRep n) d
        (trivialEvenClass n (modularCoefficient (n * n)) d hd (1 : ZMod (n * n))) =
      trivialEvenClass n (modularCoefficient n) d hd (1 : ZMod n) := by
  simpa only [modularReduction_one] using
    trivialEvenClass_coefficient n (modularReduction n) d hd (1 : ZMod (n * n))

/-- The actual inclusion sends the odd unit class to the odd coefficient n. -/
lemma modularInclusion_odd_unit (n : ℕ) [NeZero n] (d : ℕ) (hd : Odd d) :
    groupCohomology.map (MonoidHom.id (Group n)) (modularInclusionRep n) d
        (trivialOddClass n (modularCoefficient n) d hd (1 : ZMod n)
          (by simp [nsmul_eq_mul])) =
      trivialOddClass n (modularCoefficient (n * n)) d hd (n : ZMod (n * n))
        (by simp [nsmul_eq_mul, ← Nat.cast_mul]) := by
  simpa only [modularInclusion_one] using
    trivialOddClass_coefficient n (modularInclusion n) d hd (1 : ZMod n)
      (by simp [nsmul_eq_mul])

end Rep.FiniteCyclicGroup.PositiveOrder
