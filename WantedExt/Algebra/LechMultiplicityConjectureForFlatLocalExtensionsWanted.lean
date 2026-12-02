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

noncomputable def hilbertSamuelMultiplicity (R : Type*) [CommRing R]
    [IsLocalRing R] : ℝ≥0∞ :=
  limsup (fun n : ℕ =>
    (localKrullDimension R).factorial *
      (Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ n) : ℝ≥0∞) /
        (n : ℝ≥0∞) ^ localKrullDimension R) atTop

def statement : Prop :=
  ∀ (R S : Type*) [CommRing R] [CommRing S]
      [IsNoetherianRing R] [IsNoetherianRing S]
      [IsLocalRing R] [IsLocalRing S]
      (f : R →+* S),
      letI : Algebra R S := f.toAlgebra
      Module.Flat R S → IsLocalHom f →
        hilbertSamuelMultiplicity R ≤ hilbertSamuelMultiplicity S

/--
Claimed to hold (unrefereed): Lech's multiplicity inequality is proved in all characteristics in Linquan Ma's
2026 expert exposition and direct proof (unrefereed). The Hilbert-Samuel limit matches the
registered limsup encoding. This records only the registered targets as reported, unrefereed.
Retained companion definitions are not promoted to proved or wanted assertions; no external
proof was replayed or imported by this migration. Source: L. Ma, Lech's conjecture in all
characteristics (2026), Theorem 1.1 and Section 2 direct proof,
https://lquanma1019.github.io/Lech.pdf; Oberwolfach Report 57/2016, L. Ma, Lech's Conjecture
(definition of e(R), Conjecture 1), https://doi.org/10.4171/owr/2016/57. Moved from
`OpenConjectures/Algebra/LechMultiplicityConjectureForFlatLocalExtensions`.
-/
theorem_wanted statement_holds : statement

end MathlibExt.Algebra.LechMultiplicityConjectureForFlatLocalExtensionsWanted
