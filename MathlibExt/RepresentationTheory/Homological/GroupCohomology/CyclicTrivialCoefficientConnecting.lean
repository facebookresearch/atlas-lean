/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.TrivialSubmoduleCoefficientSequences
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicBoundaryCoordinates
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicTrivialCoefficients

/-!
# Connecting classes for trivial cyclic coefficients

Let the cyclic group have positive order n. For the coefficient sequence
I → V → V/I, a quotient class represented by z has zero norm when n • z lies
in I. The odd connecting homomorphism sends this class to the class of n • z
in I/nI. The generator difference vanishes for trivial coefficients, so the
positive even connecting maps and the degree-zero connecting map vanish.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup.PositiveOrder

variable {k : Type u} [CommRing k] (n : ℕ) [NeZero n]

/-- The submodule coefficient sequence with trivial action of the cyclic group of order n. -/
abbrev submoduleTrivialSequence (V : ModuleCat.{u} k) (I : Submodule k V) :
    ShortComplex (Rep k (Group n)) :=
  Rep.trivialSubmoduleCoefficientSequence (G := Group n) V I

/-- The trivial cyclic submodule coefficient sequence is short exact. -/
abbrev submoduleTrivialShortExact (V : ModuleCat.{u} k) (I : Submodule k V) :
    (submoduleTrivialSequence n V I).ShortExact :=
  Rep.trivialSubmoduleCoefficientShortExact V I

/-- The class of z in V/I has zero norm when n times z belongs to I. -/
def submoduleQuotientNormCycle (V : ModuleCat.{u} k) (I : Submodule k V)
    (z : V) (hz : (n : ℕ) • z ∈ I) :
    oddCoefficientCycles (submoduleTrivialSequence n V I).X₃ :=
  ⟨I.mkQ z, by
    change (coefficientNorm (trivialCoefficientRep n (ModuleCat.of k (V ⧸ I)))).hom (I.mkQ z) = 0
    rw [trivialNorm_apply, ← I.mkQ.map_nsmul z n]
    exact (Submodule.Quotient.mk_eq_zero (p := I) (x := (n : ℕ) • z)).mpr hz⟩

/-- The odd connecting map sends a quotient class to the class of its lifted n-multiple. -/
lemma submoduleConnecting_odd (V : ModuleCat.{u} k) (I : Submodule k V)
    (i : ℕ) (hi : Odd i) (z : V) (hz : (n : ℕ) • z ∈ I) :
    (groupCohomology.δ (submoduleTrivialShortExact n V I) i (i + 1) rfl).hom
        ((oddClassProjection (generator n) (generator_generates n)
          (submoduleTrivialSequence n V I).X₃ i hi).hom (submoduleQuotientNormCycle n V I z hz)) =
      trivialEvenClass n (ModuleCat.of k I) (i + 1)
        (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)) ⟨(n : ℕ) • z, hz⟩ := by
  let a : I := ⟨(n : ℕ) • z, hz⟩
  have ha : (submoduleTrivialSequence n V I).f.hom a =
      (coefficientNorm (submoduleTrivialSequence n V I).X₂).hom z :=
    (trivialNorm_apply n V z).symm
  have h := nativeConnecting_odd_class (generator n) (generator_generates n)
    (submoduleTrivialShortExact n V I) i hi (submoduleQuotientNormCycle n V I z hz) z rfl a ha
  have hcycle : normConnectingCycle (generator n) (submoduleTrivialShortExact n V I) z a ha =
      trivialEvenCycle n (ModuleCat.of k I) a := by
    apply Subtype.ext
    rfl
  simpa only [hcycle, trivialEvenClass] using h

/-- For trivial coefficients, the odd connecting class is the coefficient n-multiple. -/
lemma submoduleConnecting_odd_coefficient (V : ModuleCat.{u} k) (I : Submodule k V)
    (i : ℕ) (hi : Odd i) (z : V) (hz : (n : ℕ) • z ∈ I) :
    (groupCohomology.δ (submoduleTrivialShortExact n V I) i (i + 1) rfl).hom
      (trivialOddClass n (ModuleCat.of k (V ⧸ I)) i hi (I.mkQ z)
        (by
          rw [← I.mkQ.map_nsmul z n]
          exact (Submodule.Quotient.mk_eq_zero (p := I) (x := (n : ℕ) • z)).mpr hz)) =
      trivialEvenClass n (ModuleCat.of k I) (i + 1)
        (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)) ⟨(n : ℕ) • z, hz⟩ := by
  simpa only [trivialOddClass, trivialOddCycle, submoduleQuotientNormCycle] using
    submoduleConnecting_odd n V I i hi z hz

/-- Positive even connecting homomorphisms vanish for trivial coefficient sequences. -/
lemma trivialCoefficientConnecting_even_zero {S : ShortComplex (ModuleCat.{u} k)}
    (hS : S.ShortExact) (i : ℕ) [NeZero i] (hi : Even i) :
    groupCohomology.δ (Rep.trivialCoefficientShortExact (G := Group n) hS) i (i + 1) rfl = 0 := by
  let X := S.map (Rep.trivialFunctor k (Group n))
  let hX : X.ShortExact := Rep.trivialCoefficientShortExact hS
  apply (cancel_epi (evenClassProjection (generator n) (generator_generates n) X.X₃ i hi)).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective X.g).mp hX.epi_g z.val
  have ha : X.f.hom (0 : X.X₁) = (coefficientDifference (generator n) X.X₂).hom y := by
    rw [map_zero, coefficientDifference_of_trivial]
    rfl
  have h := nativeConnecting_even_class (generator n) (generator_generates n) hX i hi z y hy 0 ha
  have hz : differenceConnectingCycle (generator n) hX y 0 ha = 0 := by
    apply Subtype.ext
    rfl
  change (groupCohomology.δ hX i (i + 1) rfl).hom
    ((evenClassProjection (generator n) (generator_generates n) X.X₃ i hi).hom z) = 0
  simpa only [hz, map_zero] using h

/-- The degree-zero connecting homomorphism vanishes for trivial coefficient sequences. -/
lemma trivialCoefficientConnecting_zero {S : ShortComplex (ModuleCat.{u} k)}
    (hS : S.ShortExact) :
    groupCohomology.δ (Rep.trivialCoefficientShortExact (G := Group n) hS) 0 1 rfl = 0 := by
  let X := S.map (Rep.trivialFunctor k (Group n))
  let hX : X.ShortExact := Rep.trivialCoefficientShortExact hS
  apply (cancel_epi (groupCohomology.H0Iso X.X₃).inv).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective X.g).mp hX.epi_g z.val
  have hx : X.f.hom ∘ (fun _ : Group n => (0 : X.X₁)) = groupCohomology.d₀₁ X.X₂ y := by
    funext h
    change X.f.hom 0 = X.X₂.ρ h y - y
    rw [map_zero, Representation.isTrivial_apply, sub_self]
  have h := groupCohomology.δ₀_apply hX z y hy (fun _ => 0) hx
  change (groupCohomology.δ hX 0 1 rfl).hom ((groupCohomology.H0Iso X.X₃).inv.hom z) = 0
  simpa only [map_zero] using h

end Rep.FiniteCyclicGroup.PositiveOrder
