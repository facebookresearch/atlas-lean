/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting shift–tiling pairs on the rectangular torus

For positive side lengths and a finite type of tile designs with decidable equality, the
half-turn shift sum counts the pairs of a shift and a tiling fixed by that shifted half-turn.
This gives a direct finite enumeration for an arbitrary design permutation.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35 and equations (34)–(35)
  (p. 23). <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

open scoped BigOperators

namespace MetaMathlibExt

/-- **Counting pairs of shifts and half-turn-fixed tilings.** For positive side lengths and a
finite type of tile designs with decidable equality, the torus shift sum for the half-turn and
any design permutation is the number of pairs of a shift and a tiling satisfying the fixed-point
condition for that shift. -/
public theorem torusShiftSum_cellR2_eq_card_pairs {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) :
    torusShiftSum n m (cellR2 n m) σ =
      (Finset.univ.filter fun sF : (ZMod n × ZMod m) × (ZMod n × ZMod m → T) =>
        ∀ c, sF.2 (-1 - (c.1 + sF.1.1), -1 - (c.2 + sF.1.2)) = σ (sF.2 c)).card := by
  simp only [torusShiftSum, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [fixedTilingCount, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

end MetaMathlibExt
