/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Nilradical and Jacobson radical test on quotient rings
-/

@[expose] public noncomputable section

namespace WantedExt.RingTheory.JacobsonQuotientRadicalTestWanted

/--
**Nilradical and Jacobson radical test on quotient rings.** A commutative ring `R`
is Jacobson if and only if `nilradical (R ⧸ I) = Ring.jacobson (R ⧸ I)` for every
ideal `I`; in particular `nilradical R = Ring.jacobson R` when `R` is Jacobson.
Here `nilradical` is the ideal of nilpotent elements and `Ring.jacobson` is the
intersection of the maximal ideals.

Source: Allen Altman and Steven Kleiman, _A Term of Commutative Algebra_,
1 September 2013, https://web.mit.edu/18.705/www/13Ed.pdf, (15.20), p. 93,
immediately after (15.20.1); (3.1), p. 11 and (3.22), p. 14, for the two radicals.
-/
public theorem_wanted isJacobsonRing_iff_nilradical_eq_jacobson_quotient
    (R : Type*) [CommRing R] :
    IsJacobsonRing R ↔ ∀ I : Ideal R, nilradical (R ⧸ I) = Ring.jacobson (R ⧸ I)

end WantedExt.RingTheory.JacobsonQuotientRadicalTestWanted
