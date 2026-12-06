/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.NumberTheory.ShortEgyptianFractions

/-!
# Counting exact Egyptian-fraction expansions of one

For every natural number `k`, the set of strictly increasing `k`-tuples of positive integer
denominators whose reciprocals sum to one in `ℚ` is finite and has at most `k ^ (2 ^ k - 1)`
elements. The empty tuple does not sum to one, and the empty product of interval sizes is one.

## References

* OpenAI, *Short Egyptian fractions*, preprint, September 25, 2026, §6, p. 24, the upper
  bound in the proof of Corollary 1.2.
* OpenAI, [`OAI.Problem337.one_expansions_finite_and_bounded`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L64-L66),
  first conjunct (definitions on lines 25–33). The finite-box argument also appears in
  [`OAI.Problem337.finite_ncard_le_egyptian_box`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions/FiniteBox.lean#L45-L52).
-/

open scoped BigOperators

namespace EgyptianFraction

/-- **Finiteness and an upper bound for the exact expansion count.** For each natural number
$k$, the set of strictly increasing $k$-tuples of positive integer denominators whose reciprocal
sum in $\mathbb Q$ is $1$ is finite and has cardinality at most $k^{2^k-1}$. At $k=0$, the
empty reciprocal sum is $0$, so there is no expansion, and the bound is $0^0=1$.

Source: OpenAI, *Short Egyptian fractions*, §6, p. 24, upper bound in the proof of Corollary 1.2;
[`OAI.Problem337.one_expansions_finite_and_bounded`, first conjunct](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L64-L66). -/
public theorem one_expansions_finite_and_bounded (k : ℕ) :
    let E : Set (Fin k → ℕ) := {d | (∀ i, 1 ≤ d i) ∧ StrictMono d ∧ (∑ i, (1 : ℚ) / d i) = 1}
    E.Finite ∧ E.ncard ≤ k ^ (2 ^ k - 1) := by
  intro E
  let Box := ∀ i : Fin k, ↥(Finset.Icc 1 (k ^ (2 ^ i.val)))
  let embed (d : E) : Box := fun i ↦ ⟨d.val i, Finset.mem_Icc.mpr
    ⟨d.property.1 i, denominator_le_pow_in_expansion_one d.property.1 d.property.2.1
      d.property.2.2 i⟩⟩
  have hinj : Function.Injective embed := fun _ _ h ↦
    Subtype.ext (funext fun i ↦ congrArg (fun f : Box ↦ (f i).val) h)
  refine ⟨@Set.toFinite _ E (Finite.of_injective embed hinj), ?_⟩
  calc
    E.ncard = Nat.card E := (Nat.card_coe_set_eq E).symm
    _ ≤ Nat.card Box := Nat.card_le_card_of_injective embed hinj
    _ = ∏ i : Fin k, k ^ (2 ^ i.val) := by
      rw [Nat.card_eq_fintype_card]
      change Fintype.card (∀ i : Fin k, ↥(Finset.Icc 1 (k ^ (2 ^ i.val)))) = _
      simp only [Fintype.card_pi, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
    _ = k ^ (2 ^ k - 1) := by
      rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range]
      simp only [Nat.geomSum_eq (m := 2) (by decide : 2 ≤ 2), Nat.reduceSub, Nat.div_one]

end EgyptianFraction
