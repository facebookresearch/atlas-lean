/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.GroupWithZero.Divisibility

@[expose] public section

namespace WantedExt.RingTheory.UniversalSideDivisorWanted

/-- An integral domain that is not a field and admits a natural-valued Euclidean function
on its nonzero elements has a universal side divisor: a nonzero nonunit `a` such that every
element is congruent modulo `a` to zero or a unit. Every nonzero nonunit minimizing the
Euclidean function among nonzero nonunits is a universal side divisor.

Source: Keith Conrad, *Remarks about Euclidean domains*, Definition 1.2, Theorem 5.18,
Remark 5.19, Example 5.20 and Remark 5.21:
https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf. -/
theorem_wanted exists_universal_side_divisor_of_euclidean_function
    (R : Type*) [CommRing R] [IsDomain R]
    (hR : ¬ IsField R) (d : {a : R // a ≠ 0} → ℕ)
    (hdiv : ∀ (x b : R) (hb : b ≠ 0),
      ∃ q r : R, x = b * q + r ∧
        (r = 0 ∨ ∃ hr : r ≠ 0, d ⟨r, hr⟩ < d ⟨b, hb⟩)) :
    let side := fun a : R => ∀ x : R, ∃ u : R, (u = 0 ∨ IsUnit u) ∧ a ∣ x - u
    (∃ a : R, a ≠ 0 ∧ ¬ IsUnit a ∧ side a) ∧
      (∀ (a : R) (ha : a ≠ 0) (ha_unit : ¬ IsUnit a)
        (hmin : ∀ (b : R) (hb : b ≠ 0), ¬ IsUnit b → d ⟨a, ha⟩ ≤ d ⟨b, hb⟩),
        side a)

end WantedExt.RingTheory.UniversalSideDivisorWanted
