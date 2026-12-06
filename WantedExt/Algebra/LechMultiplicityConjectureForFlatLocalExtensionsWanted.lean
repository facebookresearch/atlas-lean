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

/-- Hilbert--Samuel multiplicity at the maximal ideal, in its standard asymptotic form. -/
noncomputable def hilbertSamuelMultiplicity (R : Type*) [CommRing R]
    [IsLocalRing R] : ℝ≥0∞ :=
  limsup (fun n : ℕ =>
    (localKrullDimension R).factorial *
      (Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ n) : ℝ≥0∞) /
        (n : ℝ≥0∞) ^ localKrullDimension R) atTop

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
**The statement that** for all Noetherian local rings `R` and `S` and every local ring homomorphism
`f : R →+* S` that makes `S` a flat `R`-module,
`hilbertSamuelMultiplicity R ≤ hilbertSamuelMultiplicity S`. Here `hilbertSamuelMultiplicity R` is
the `limsup`, as `n → ∞`, of `d ! * ℓ(R ⧸ 𝔪 ^ n) / n ^ d` in `ℝ≥0∞`, where `𝔪` is the maximal ideal
of `R`, `d` is the height of `𝔪` as a natural number and `ℓ` is the length of an `R`-module.

Ma (2017, abstract) writes that "Lech conjectured around 1960 that there should be a general
inequality e(R)≤e(S) on the Hilbert–Samuel multiplicities" for a flat local extension, and that
"This conjecture is known when the base ring R has dimension less than or equal to two … and remains
open in higher dimensions"; that paper proves it in dimension three when `R` has equal
characteristic. A proof in general is claimed in the unrefereed preprint OpenAI, "Lech's
multiplicity conjecture" (23 September 2026, released in the openai/math repository), Theorem 1.1,
and presented in L. Ma's unrefereed, undated note "Lech's conjecture in all characteristics",
Theorem 1.1.

Source: C. Lech, Note on multiplicities of ideals, Ark. Mat. 4(1) (1960), 63–86,
https://doi.org/10.1007/BF02591323; L. Ma, Lech's conjecture in dimension three, Adv. Math. 322
(2017), 940–970, abstract, https://doi.org/10.1016/j.aim.2017.10.032; OpenAI, Lech's multiplicity
conjecture (preprint, 23 September 2026), Theorem 1.1; L. Ma, Lech's conjecture in all
characteristics (undated note), Theorem 1.1, https://lquanma1019.github.io/Lech.pdf.
-/
theorem_wanted statement_holds : statement

end MathlibExt.Algebra.LechMultiplicityConjectureForFlatLocalExtensionsWanted
