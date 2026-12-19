/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Unit iff in no maximal ideal
-/

@[expose] public section

namespace WantedExt.RingTheory.UnitIffNotMemMaximal

/--
**Unit iff in no maximal ideal.** Let `x` be an element of a commutative ring `R`
with identity. Then `x` is a unit (has a multiplicative inverse in `R`) if and only if
`x ∉ 𝔪` for every maximal ideal `𝔪` of `R`.

Source: Allen Altman and Steven Kleiman, _A Term of Commutative Algebra_, Worldwide Center
of Mathematics, version of September 1, 2013, Corollary (2.31), p. 10
(https://web.mit.edu/18.705/www/13Ed.pdf); its proof uses the remark in (1.4), p. 3, that
`x` is a unit exactly when the principal ideal `⟨x⟩` is `R`.
-/
public theorem_wanted isUnit_iff_forall_notMem_isMaximal
    {R : Type*} [CommRing R] (x : R) :
    IsUnit x ↔ ∀ m : Ideal R, m.IsMaximal → x ∉ m

end WantedExt.RingTheory.UnitIffNotMemMaximal
