/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing
import Mathlib.Data.Fin.VecNotation

/-! # Tests and exercises for graph vertex pricing

Every computed value below runs the actual algorithm of
`MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing` on exact rationals.

Exercises, in order: compute the returned prices on a multigraph with singletons (Exercise 1)
and the expected revenue (Exercise 2); prove that a price above every value earns nothing
(Exercise 3) and that markets of singletons alone give factor 2 (Exercise 4); refute a
per-cut guarantee (Exercise 5), a welfare guarantee (Exercise 6) and truthfulness when prices
are computed from reports (Exercise 7). Each exercise is followed by its checked solution.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.GraphVertexPricing

open Finset
open MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing

/-! ### A multigraph with a duplicate edge and two singletons

Items `0, 1, 2`. Customers: two on the edge `{0, 1}` with values `4` and `2`, one on `{1, 2}`
with value `3`, a singleton at `0` with value `1`, and a singleton at `2` with value `0`. -/

private def market : List (Customer (Fin 3) ℚ) :=
  [⟨.pair 0 1 (by decide), 4⟩, ⟨.pair 0 1 (by decide), 2⟩, ⟨.pair 1 2 (by decide), 3⟩,
    ⟨.single 0, 1⟩, ⟨.single 2, 0⟩]

-- Bundles are one or two items.
example : (Demand.pair (0 : Fin 3) 1 (by decide)).items = {0, 1} := rfl

/-! #### Exercise 1 (compute). For the cut `S = {0}`, list the values local to each vertex,
the candidate price chosen at `0`, both orientations' prices and revenues, and the returned
prices.

Solution. At `0` the local customers are both copies of `{0, 1}` and the singleton, values
`[4, 2, 1]`; prices `4` and `2` both earn `4`, and the scan keeps the earlier `4`. The other
side `{1, 2}` sees at `1` the two `{0, 1}` customers (values `4, 2`, price `4`) and at `2` only
the zero-value singleton (the edge `{1, 2}` lies inside the side). Both orientations earn `4`;
the tie returns `S`'s prices. -/

example : localValues market {0} 0 = [4, 2, 1] := by decide +kernel
example : itemRevenue ([4, 2, 1] : List ℚ) 4 = 4 ∧ itemRevenue ([4, 2, 1] : List ℚ) 2 = 4 ∧
    itemRevenue ([4, 2, 1] : List ℚ) 1 = 3 := by decide +kernel
example : bestPrice ([4, 2, 1] : List ℚ) = 4 := by decide +kernel
-- Ties keep the earlier candidate.
example : bestPrice ([2, 4] : List ℚ) = 2 := by decide +kernel
example : sidePrices market {0} = ![4, 0, 0] := by decide +kernel
example : localValues market {1, 2} 1 = [4, 2] ∧ localValues market {1, 2} 2 = [0] := by
  decide +kernel
example : sidePrices market {1, 2} = ![0, 4, 0] := by decide +kernel
example : revenue market (sidePrices market {0}) = 4 ∧
    revenue market (sidePrices market {1, 2}) = 4 := by decide +kernel
example : chosenPrices market {0} = ![4, 0, 0] := by decide +kernel
-- The complement of `{0}` is `{1, 2}`.
example : ({0}ᶜ : Finset (Fin 3)) = {1, 2} := by decide

-- An edge with both ends priced is not local to either end, but it still pays: on the side
-- `{0, 1}` only the singleton at `0` and the edge `{1, 2}` are local.
example : localValues market {0, 1} 0 = [1] ∧ localValues market {0, 1} 1 = [3] := by
  decide +kernel

-- Buying at equality: the value-4 customer buys at total price exactly 4.
example : payment ![4, 0, 0] (⟨.pair 0 1 (by decide), 4⟩ : Customer (Fin 3) ℚ) = 4 := by
  decide +kernel

-- A zero price is accepted by a zero-value customer, who pays zero.
example : (Demand.single (2 : Fin 3)).price (![4, 0, 0] : Fin 3 → ℚ) ≤ 0 ∧
    payment ![4, 0, 0] (⟨.single 2, 0⟩ : Customer (Fin 3) ℚ) = 0 := by decide +kernel

/-! #### Exercise 2 (compute). Find the expected revenue of `market` over the eight cuts and
compare it with the item prices `(1, 1, 2)`.

Solution. The cuts `∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}` earn
`3, 4, 7, 8, 8, 7, 4, 3`, so the average is `44/8 = 11/2`. The prices `(1, 1, 2)` sell both
`{0, 1}` customers (`2` each), `{1, 2}` (`3`) and the singleton at `0` (`1`): revenue `8`. The
theorem promises only `8 ≤ 4 * 11/2`; this instance does better than the worst case. -/

example : cutRevenue market ∅ = 3 ∧ cutRevenue market {0} = 4 ∧ cutRevenue market {1} = 7 ∧
    cutRevenue market {2} = 8 ∧ cutRevenue market {0, 1} = 8 ∧ cutRevenue market {0, 2} = 7 ∧
    cutRevenue market {1, 2} = 4 ∧ cutRevenue market univ = 3 := by decide +kernel
example : expectedRevenue market = 11 / 2 := by decide +kernel
example : revenue market ![1, 1, 2] = 8 := by decide +kernel
example : revenue market ![1, 1, 2] ≤ 4 * expectedRevenue market :=
  revenue_le_four_mul_expectedRevenue market (by decide)

/-! #### Choosing the orientation

Items `0, 1`; a singleton at `1` with value `10` and an edge `{0, 1}` with value `1`. On the cut
`{0}` the priced side earns `1`, the other side `10`, and the algorithm returns the other side. -/

private def lopsided : List (Customer (Fin 2) ℚ) :=
  [⟨.single 1, 10⟩, ⟨.pair 0 1 (by decide), 1⟩]

example : revenue lopsided (sidePrices lopsided {0}) = 1 ∧
    revenue lopsided (sidePrices lopsided {1}) = 10 := by decide +kernel
example : chosenPrices lopsided {0} = ![0, 10] ∧ cutRevenue lopsided {0} = 10 := by
  decide +kernel

/-! #### Exercise 3 (prove). A price above every value earns nothing, so candidates above the
largest value can be skipped. -/

theorem itemRevenue_eq_zero_of_forall_lt (vs : List ℚ) (x : ℚ) (h : ∀ v ∈ vs, v < x) :
    itemRevenue vs x = 0 := by
  unfold itemRevenue
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : ¬x ≤ v := not_le.2 (h v (by simp))
    simp only [List.map_cons, List.sum_cons, itemPayment, hv, ↓reduceIte, zero_add]
    exact ih fun w hw ↦ h w (by simp [hw])

example : itemRevenue ([4, 2, 1] : List ℚ) 5 = 0 := itemRevenue_eq_zero_of_forall_lt _ _ (by decide)

/-! #### Exercise 4 (prove). If every customer wants a single item, the same algorithm earns at
least half the revenue of any price vector in expectation; here no sign condition is needed.

Solution. A singleton at `x` is credited exactly what it pays under `q` when `x ∈ S`, which
happens on half the cuts; reuse the per-orientation bound, which holds for every `q`, and the
counting lemma. With edges the factor-4 proof needs `q ≥ 0` to split an edge's payment between
its endpoints. -/

theorem revenue_le_two_mul_expectedRevenue_of_singletons {V : Type*} [DecidableEq V]
    [Fintype V] (I : List (Customer V ℚ)) (hI : ∀ c ∈ I, ∃ x, c.demand = .single x)
    (q : V → ℚ) : revenue I q ≤ 2 * expectedRevenue I := by
  have hc : ∀ c ∈ I, 2 ^ Fintype.card V * payment q c ≤
      2 * ∑ S : Finset V, localShare S q c := by
    intro c hcI
    obtain ⟨x, hx⟩ := hI c hcI
    obtain ⟨d, v⟩ := c
    simp only at hx
    subst hx
    simp only [localShare_single, sum_univ_ite_mem]
    have hcard : (#(univ.filter fun S : Finset V ↦ x ∈ S) : ℚ) * 2 = 2 ^ Fintype.card V := by
      exact_mod_cast card_filter_mem_mul_two (V := V) x
    have hpay : payment q ⟨.single x, v⟩ = itemPayment (q x) v := rfl
    rw [hpay, ← hcard]
    ring_nf
    rfl
  have hsum : 2 ^ Fintype.card V * revenue I q ≤ 2 * ∑ S : Finset V, cutRevenue I S := by
    calc 2 ^ Fintype.card V * revenue I q
        = (I.map fun c ↦ 2 ^ Fintype.card V * payment q c).sum := by
          rw [revenue, List.sum_map_mul_left]
      _ ≤ (I.map fun c ↦ 2 * ∑ S : Finset V, localShare S q c).sum := list_sum_map_le hc
      _ = 2 * ∑ S : Finset V, (I.map (localShare S q)).sum := by
          rw [List.sum_map_mul_left, finset_sum_list_comm]
      _ ≤ 2 * ∑ S : Finset V, cutRevenue I S := by
          gcongr with S
          exact (sum_localShare_le_revenue_sidePrices I S q).trans
            (revenue_sidePrices_le_cutRevenue I S)
  have hpos : (0 : ℚ) < 2 ^ Fintype.card V := by positivity
  unfold expectedRevenue
  rw [mul_div_assoc', le_div_iff₀ hpos]
  linarith

/-! #### Exercise 5 (refute). The guarantee holds in expectation, not on every cut.

Solution. One edge `{0, 1}` with value `1`. On the cut `∅` neither orientation has a local
customer (the edge lies inside `univ`), so every price is `0` and revenue is `0`, while the
prices `(1, 0)` earn `1`. Averaged, the algorithm earns `1/2`: on this instance the ratio is `2`,
not `4`. -/

private def oneEdge : List (Customer (Fin 2) ℚ) := [⟨.pair 0 1 (by decide), 1⟩]

example : cutRevenue oneEdge ∅ = 0 ∧ revenue oneEdge ![1, 0] = 1 := by decide +kernel

example : ¬∀ S : Finset (Fin 2), revenue oneEdge ![1, 0] ≤ 4 * cutRevenue oneEdge S := by
  intro h
  have h0 := h ∅
  have hc : cutRevenue oneEdge ∅ = 0 ∧ revenue oneEdge ![1, 0] = 1 := by decide +kernel
  rw [hc.1, hc.2] at h0
  norm_num at h0

example : expectedRevenue oneEdge = 1 / 2 := by decide +kernel

/-! #### Exercise 6 (refute). The guarantee is about revenue, not welfare.

Solution. Thirty-one singleton customers at one item with values `1, 1/2, …, 1/31`. Every price
`1/k` sells to exactly `k` of them and earns `1`, so the expected revenue is `1`, while the total
value `H_31` exceeds `4`. -/

private def harmonic : List (Customer (Fin 1) ℚ) :=
  (List.range 31).map fun i ↦ ⟨.single 0, 1 / (i + 1 : ℚ)⟩

example : expectedRevenue harmonic = 1 := by decide +kernel
example : 4 * expectedRevenue harmonic < (harmonic.map Customer.value).sum := by decide +kernel

/-! #### Exercise 7 (refute). Prices computed from reported values are not truthful.

Utility of a customer with true value `v` who faces a price vector chosen before it acts, and
buys exactly when buying is weakly profitable: `max (v - price) 0`.

Solution. Against a fixed price vector, buying when the price is at most the value is optimal
(the fixed-menu case). But if the single customer at item `0` with true value `5` reports `5`,
every cut prices the item at `5` (utility `0`); reporting `1` makes every cut price it at `1`
(utility `4`). -/

private def utility (p : Fin 1 → ℚ) (v : ℚ) : ℚ := max (v - (Demand.single 0).price p) 0

-- Fixed menu: deciding by the true value is optimal against report-independent prices.
example (p : Fin 1 → ℚ) (v : ℚ) (buy : Bool) :
    (if buy then v - (Demand.single 0).price p else 0) ≤ utility p v := by
  unfold utility
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

private def report (b : ℚ) : List (Customer (Fin 1) ℚ) := [⟨.single 0, b⟩]

example : ∀ S : Finset (Fin 1), chosenPrices (report 5) S = ![5] := by decide +kernel
example : ∀ S : Finset (Fin 1), chosenPrices (report 1) S = ![1] := by decide +kernel
example : ∀ S : Finset (Fin 1),
    utility (chosenPrices (report 5) S) 5 = 0 ∧ utility (chosenPrices (report 1) S) 5 = 4 := by
  decide +kernel

end MathlibExtTest.GameTheory.MechanismDesign.GraphVertexPricing
