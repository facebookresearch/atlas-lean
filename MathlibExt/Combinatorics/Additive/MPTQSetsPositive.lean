/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MPTQSets
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Combinatorics.Additive.MPTQSetsCardFive
import MathlibExt.Combinatorics.Additive.MPTQSetsSmall
import MathlibExt.Combinatorics.Additive.SmallSumDominantRealSets

/-!
# Chu's cardinality bound for positive MPTQ sets

The natural logarithm preserves cardinality on positive reals and sends the product and quotient
sets to the sumset and difference set of the logarithms. The latter sets can have more sums than
differences only if the logarithmic image has at least eight elements.

## References

* Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*, INTEGERS 24
  (2024), Article A96, Theorem 2. https://math.colgate.edu/~integers/y96/y96.pdf
* Hùng Việt Chu, *On sets with more products than quotients*, Rocky Mountain Journal of
  Mathematics 50 (2020), 499–512, Theorem 1.4(1). https://arxiv.org/abs/1908.00057
-/

namespace MetaMathlibExt

open scoped Pointwise

/-- **Chu's bound for MPTQ sets of positive reals.** Every MPTQ set whose elements are all
positive real numbers has at least $8$ elements.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Theorem 2 (`integers-2024-A96-thm-2`). -/
public theorem eight_le_card_of_isMPTQSet_of_pos {A : Finset ℝ} (hA : IsMPTQSet A)
    (hpos : ∀ a ∈ A, 0 < a) : 8 ≤ A.card := by
  by_contra! hlt
  have hlt4 : ¬ A.card ≤ 4 := fun h => not_isMPTQSet_of_card_le_four h hA
  have hne5 : A.card ≠ 5 := fun h => not_isMPTQSet_of_card_eq_five h hA
  let S := A.image Real.log
  have hS : S.card = A.card := Finset.card_image_of_injOn (fun x hx y hy h =>
    Real.log_injOn_pos (hpos x hx) (hpos y hy) h)
  have hsmall : S.card = 6 ∨ S.card = 7 := by omega
  have hcompare :=
    AdditiveCombinatorics.SmallSumDominantSets.card_add_le_card_sub_of_card_eq_six_or_seven S hsmall
  exact not_lt_of_ge hcompare ((isMPTQSet_iff_card_log_sub_lt_card_log_add hpos).mp hA)

end MetaMathlibExt
