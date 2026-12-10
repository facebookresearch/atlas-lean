/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Multiset
public import MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive

/-!
# The least common multiple of a weighted simplex's weights

Relate the list operation `weightLcm` to Mathlib's multiset API for least common multiples.
-/

namespace MetaMathlibExt

/-- **Least common multiple of a weight list.** The least common multiple `weightLcm q` of a
list of natural-number weights `q` equals the least common multiple of its underlying multiset. -/
public theorem weightLcm_eq_multiset_lcm (q : List ℕ) :
    weightLcm q = (q : Multiset ℕ).lcm := by
  have hlcm : (GCDMonoid.lcm : ℕ → ℕ → ℕ) = Nat.lcm :=
    funext fun a => funext fun b => lcm_eq_nat_lcm a b
  rw [weightLcm, Multiset.lcm, Multiset.coe_fold_l, hlcm]

end MetaMathlibExt
