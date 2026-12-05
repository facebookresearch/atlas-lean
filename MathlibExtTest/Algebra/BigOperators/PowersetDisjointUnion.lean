/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.BigOperators.PowersetDisjointUnion
import Mathlib.Tactic

/-! Tests for the expansion of a product of sums over the subsets of disjoint sets:

* the sets `{0}` and `{1, 2}` with weights `2 ^ #E`: both sides are `3 * 9 = 27`, computed
  directly and through the lemma;
* the lemma for singletons `S b = {b}`, expanding `∏_b (1 + x_b)`.
-/

open Finset

namespace MathlibExtTest.Algebra.BigOperators.PowersetDisjointUnion

open MathlibExt.Algebra.BigOperators.PowersetDisjointUnion

/-- The sets `{0}` and `{1, 2}` of `Fin 3`, indexed by `Fin 2`. -/
def S : Fin 2 → Finset (Fin 3) := ![{0}, {1, 2}]

theorem pairwiseDisjoint_S : ((univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint S := by
  intro a _ b _ hab
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

example : ∏ b, ∑ E ∈ (S b).powerset, (2 : ℕ) ^ #E = 27 := by decide

example : ∑ E ∈ ((univ : Finset (Fin 2)).biUnion S).powerset, ∏ b, (2 : ℕ) ^ #(E ∩ S b) = 27 := by
  decide

example : ∏ b, ∑ E ∈ (S b).powerset, (2 : ℕ) ^ #E =
    ∑ E ∈ ((univ : Finset (Fin 2)).biUnion S).powerset, ∏ b, (2 : ℕ) ^ #(E ∩ S b) :=
  prod_sum_powerset_eq_sum_powerset_biUnion univ S pairwiseDisjoint_S fun _ E => 2 ^ #E

-- Singletons: `∏_{b ∈ s} (1 + x_b) = ∑_{E ⊆ s} ∏_{b ∈ s} (if b ∈ E then x_b else 1)`.
example (s : Finset ℕ) (x : ℕ → ℤ) :
    ∏ b ∈ s, ∑ E ∈ ({b} : Finset ℕ).powerset, (if E = ∅ then 1 else x b) =
      ∑ E ∈ (s.biUnion fun b => {b}).powerset,
        ∏ b ∈ s, (if E ∩ {b} = ∅ then 1 else x b) :=
  prod_sum_powerset_eq_sum_powerset_biUnion s (fun b => {b})
    (fun _ _ _ _ hab => disjoint_singleton.2 hab) fun b E => if E = ∅ then 1 else x b

end MathlibExtTest.Algebra.BigOperators.PowersetDisjointUnion
