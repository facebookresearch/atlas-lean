/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.RegularLocalRing.Defs

open scoped BigOperators

namespace OpenProblem1469

universe u

/-- An ideal in a local ring is maximal-primary when it is primary and its
radical is the maximal ideal. -/
def IsMaximalPrimary (R : Type u) [CommRing R] [IsLocalRing R]
    (I : Ideal R) : Prop :=
  I.IsPrimary ∧ I.radical = IsLocalRing.maximalIdeal R

/-- In a regular local ring, a proper ideal has finite-colength quotient exactly
when it is maximal-primary. -/
theorem finiteLength_quotient_iff_isMaximalPrimary
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (I : Ideal R) (hI : I ≠ ⊤) :
    Module.length R (R ⧸ I) < ⊤ ↔ IsMaximalPrimary R I := by
  let : IsNoetherianRing (R ⧸ I) := Ideal.Quotient.isNoetherianRing I
  have hlength :
      Module.length R (R ⧸ I) = Module.length (R ⧸ I) (R ⧸ I) :=
    Module.length_eq_of_surjective (R := R ⧸ I) (M := R ⧸ I)
      Ideal.Quotient.mk_surjective
  constructor
  · intro hfinite
    have hquotFinite : IsFiniteLength (R ⧸ I) (R ⧸ I) :=
      Module.length_ne_top_iff.mp (by
        rw [← hlength]
        exact ne_of_lt hfinite)
    have hquotArtinian : IsArtinianRing (R ⧸ I) :=
      (isArtinianRing_iff_isFiniteLength (R ⧸ I)).mpr hquotFinite
    have hzero : Ring.KrullDimLE 0 (R ⧸ I) :=
      isArtinianRing_iff_krullDimLE_zero.mp hquotArtinian
    have hminimal : ∀ J ∈ I.minimalPrimes, J.IsMaximal :=
      Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mp hzero
    obtain ⟨J₀, hJ₀⟩ := I.nonempty_minimalPrimes hI
    have hradical : I.radical = IsLocalRing.maximalIdeal R := by
      rw [← Ideal.sInf_minimalPrimes]
      apply le_antisymm
      · have hm : IsLocalRing.maximalIdeal R ∈ I.minimalPrimes := by
          rw [← IsLocalRing.eq_maximalIdeal (hminimal J₀ hJ₀)]
          exact hJ₀
        exact sInf_le hm
      · refine le_sInf ?_
        intro J hJ
        rw [IsLocalRing.eq_maximalIdeal (hminimal J hJ)]
    exact ⟨Ideal.isPrimary_of_isMaximal_radical
      (hradical ▸ IsLocalRing.maximalIdeal.isMaximal R), hradical⟩
  · rintro ⟨_, hradical⟩
    have hzero : Ring.KrullDimLE 0 (R ⧸ I) :=
      Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr (by
        intro J hJ
        have hradical_le : I.radical ≤ J :=
          hJ.isPrime.radical_le_iff.mpr hJ.le
        have hmaximal_le : IsLocalRing.maximalIdeal R ≤ J := by
          rw [← hradical]
          exact hradical_le
        have hJ_le : J ≤ IsLocalRing.maximalIdeal R :=
          IsLocalRing.le_maximalIdeal hJ.isPrime.ne_top
        rw [le_antisymm hJ_le hmaximal_le]
        exact IsLocalRing.maximalIdeal.isMaximal R)
    have hquotArtinian : IsArtinianRing (R ⧸ I) :=
      isArtinianRing_iff_krullDimLE_zero.mpr hzero
    have hquotFinite : IsFiniteLength (R ⧸ I) (R ⧸ I) :=
      (isArtinianRing_iff_isFiniteLength (R ⧸ I)).mp hquotArtinian
    rw [hlength]
    exact lt_top_iff_ne_top.mpr (Module.length_ne_top_iff.mpr hquotFinite)

/-- For the sum of two prime ideals, properness is automatic in a local ring,
so the finite-length and maximal-primary proper-intersection conditions are
equivalent with no extra antecedent. -/
theorem finiteLength_quotient_sup_iff_isMaximalPrimary
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (P Q : Ideal R) (hP : P.IsPrime) (hQ : Q.IsPrime) :
    Module.length R (R ⧸ (P ⊔ Q)) < ⊤ ↔ IsMaximalPrimary R (P ⊔ Q) := by
  apply finiteLength_quotient_iff_isMaximalPrimary R
  apply ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  exact sup_le (IsLocalRing.le_maximalIdeal hP.ne_top)
    (IsLocalRing.le_maximalIdeal hQ.ne_top)

/-- The `i`-th Tor module `Tor_i^R(R ⧸ P, R ⧸ Q)`, as a type. -/
noncomputable abbrev torOfQuotients (R : Type u) [CommRing R]
    (P Q : Ideal R) (i : ℕ) : Type u :=
  (((CategoryTheory.Tor (ModuleCat.{u} R) i).obj
    (ModuleCat.of R (R ⧸ P))).obj (ModuleCat.of R (R ⧸ Q)))

/-- `HasIntersectionMultiplicity R P Q χ` says that all the Tor lengths are
finite, vanish in sufficiently high degrees, and have alternating sum `χ`. -/
def HasIntersectionMultiplicity (R : Type u) [CommRing R]
    (P Q : Ideal R) (χ : ℤ) : Prop :=
  ∃ lengths : ℕ → ℕ,
    (∀ i, Module.length R (torOfQuotients R P Q i) = (lengths i : ℕ∞)) ∧
      Set.Finite (Function.support lengths) ∧
      χ = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (lengths i : ℤ)

theorem hasIntersectionMultiplicity_iff (R : Type u) [CommRing R]
    (P Q : Ideal R) (χ : ℤ) :
    HasIntersectionMultiplicity R P Q χ ↔
      ∃ lengths : ℕ → ℕ,
        (∀ i, Module.length R (torOfQuotients R P Q i) = (lengths i : ℕ∞)) ∧
          Set.Finite (Function.support lengths) ∧
          χ = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (lengths i : ℤ) :=
  Iff.rfl

theorem hasIntersectionMultiplicity_unique (R : Type u) [CommRing R]
    (P Q : Ideal R) {χ χ' : ℤ}
    (hχ : HasIntersectionMultiplicity R P Q χ)
    (hχ' : HasIntersectionMultiplicity R P Q χ') : χ = χ' := by
  obtain ⟨lengths, hlengths, _, rfl⟩ := hχ
  obtain ⟨lengths', hlengths', _, rfl⟩ := hχ'
  have h : lengths = lengths' := by
    funext i
    exact ENat.natCast_inj.mp ((hlengths i).symm.trans (hlengths' i))
  rw [h]

/-- Serre's positivity conjecture for proper intersections of prime quotients in
a regular local ring. -/
def statement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (P Q : Ideal R),
      P.IsPrime →
      Q.IsPrime →
      Module.length R (R ⧸ (P ⊔ Q)) < ⊤ →
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R →
      ∃ χ : ℤ, HasIntersectionMultiplicity R P Q χ ∧ 0 < χ

end OpenProblem1469
