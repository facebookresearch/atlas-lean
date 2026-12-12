/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FiniteThickeningIsNegligible

/-!
# Tests for finite thickening

For every right Følner sequence in a countable group and every finite set, adjoining the
finite thickening makes the ratio of cardinalities tend to one. This corollary uses
`MathlibExt.GroupTheory.FiniteThickeningIsNegligibleWanted.finite_thickening_is_negligible`
and the nonemptiness required of a right Følner sequence.

## References

* T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
  [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Lemma 5.11 and its proof.
-/

open Filter
open scoped Topology Pointwise

namespace MathlibExtTest.GroupTheory.FiniteThickeningIsNegligible

open MathlibExt.GroupTheory.FiniteThickeningIsNegligibleWanted

example {G : Type*} [Group G] [Countable G] [DecidableEq G]
    (F : ℕ → Finset G) (hF : RightFolner.IsRightFolnerSequence F) (S : Finset G) :
    Tendsto (fun n ↦ ((F n ∪ F n * S).card : ℝ) / (F n).card) atTop (𝓝 1) := by
  have h := finite_thickening_is_negligible F hF S
  have h' : Tendsto
      (fun n ↦ 1 + (((F n * S) \ F n).card : ℝ) / (F n).card) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h
  refine h'.congr' (Eventually.of_forall fun n ↦ ?_)
  have hne : ((F n).card : ℝ) ≠ 0 := by
    exact_mod_cast (hF.1 n).card_ne_zero
  dsimp only
  rw [Finset.union_comm, ← Finset.card_sdiff_add_card, Nat.cast_add, add_div,
    div_self hne, add_comm]

end MathlibExtTest.GroupTheory.FiniteThickeningIsNegligible
