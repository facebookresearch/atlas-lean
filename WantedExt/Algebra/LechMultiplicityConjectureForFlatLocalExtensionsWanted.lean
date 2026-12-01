/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Length
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Order.LiminfLimsup
import Batteries.Util.ProofWanted

open Filter
open scoped ENNReal

namespace MathlibExt.Algebra.LechMultiplicityConjectureForFlatLocalExtensionsWanted

/-- The (finite) Krull dimension of a Noetherian local ring, as a natural number. -/
noncomputable def localKrullDimension (R : Type*) [CommRing R]
    [IsLocalRing R] : ℕ :=
  (IsLocalRing.maximalIdeal R).height.toNat

/-- The natural-number dimension recovers the extended height of the maximal ideal. -/
theorem localKrullDimension_coe_enat (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] :
    (localKrullDimension R : ℕ∞) = (IsLocalRing.maximalIdeal R).height := by
  exact ENat.natCast_toNat (Ideal.height_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top)

/-- Conversely, maximal-ideal height is recovered from the natural-number dimension. -/
theorem maximalIdeal_height_eq_localKrullDimension_coe (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    (IsLocalRing.maximalIdeal R).height = (localKrullDimension R : ℕ∞) :=
  (localKrullDimension_coe_enat R).symm

/-- The natural-number dimension also recovers the ring's Krull dimension. -/
theorem localKrullDimension_coe_withBot (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] :
    ((localKrullDimension R : ℕ∞) : WithBot ℕ∞) = ringKrullDim R := by
  rw [localKrullDimension_coe_enat,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

/-- Conversely, the ring's Krull dimension recovers the natural-number dimension. -/
theorem ringKrullDim_eq_localKrullDimension_coe (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    ringKrullDim R = ((localKrullDimension R : ℕ∞) : WithBot ℕ∞) :=
  (localKrullDimension_coe_withBot R).symm

/-- Hilbert--Samuel multiplicity at the maximal ideal, in its standard asymptotic form. -/
noncomputable def hilbertSamuelMultiplicity (R : Type*) [CommRing R]
    [IsLocalRing R] : ℝ≥0∞ :=
  limsup (fun n : ℕ =>
    (localKrullDimension R).factorial *
      (Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ n) : ℝ≥0∞) /
        (n : ℝ≥0∞) ^ localKrullDimension R) atTop

/-- Turning a commutative-ring homomorphism into an algebra structure retains its map. -/
theorem algebraMap_toAlgebra_eq (R S : Type*) [CommRing R] [CommRing S]
    (f : R →+* S) :
    @algebraMap R S _ _ f.toAlgebra = f :=
  RingHom.algebraMap_toAlgebra f

/-- Turning an algebra map back into an algebra structure retains the structure. -/
theorem toAlgebra_algebraMap_eq (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] :
    (algebraMap R S).toAlgebra = (inferInstance : Algebra R S) :=
  toAlgebra_algebraMap

/-- For local rings, `IsLocalHom` is exactly preservation of the designated maximal ideals. -/
theorem isLocalHom_iff_comap_maximalIdeal (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) :
    IsLocalHom f ↔
      (IsLocalRing.maximalIdeal S).comap f = IsLocalRing.maximalIdeal R :=
  (IsLocalRing.local_hom_TFAE f).out 1 5

/-- Lech's conjectured inequality for every flat local extension of Noetherian local rings. -/
def statement : Prop :=
  ∀ (R S : Type*) [CommRing R] [CommRing S]
      [IsNoetherianRing R] [IsNoetherianRing S]
      [IsLocalRing R] [IsLocalRing S]
      (f : R →+* S),
      letI : Algebra R S := f.toAlgebra
      Module.Flat R S → IsLocalHom f →
        hilbertSamuelMultiplicity R ≤ hilbertSamuelMultiplicity S

/--
Resolved true: Lech's multiplicity inequality is proved in all characteristics in Linquan Ma's
2026 expert exposition and direct proof (unrefereed). The Hilbert-Samuel limit matches the
registered limsup encoding. This records only the registered targets as externally resolved.
Retained companion definitions are not promoted to proved or wanted assertions; no external
proof was replayed or imported by this migration. Source: L. Ma, Lech's conjecture in all
characteristics (2026), Theorem 1.1 and Section 2 direct proof,
https://lquanma1019.github.io/Lech.pdf; Oberwolfach Report 57/2016, L. Ma, Lech's Conjecture
(definition of e(R), Conjecture 1), https://doi.org/10.4171/owr/2016/57. Moved from
`OpenConjectures/Algebra/LechMultiplicityConjectureForFlatLocalExtensions`.
-/
theorem_wanted statement_holds : statement

end MathlibExt.Algebra.LechMultiplicityConjectureForFlatLocalExtensionsWanted
