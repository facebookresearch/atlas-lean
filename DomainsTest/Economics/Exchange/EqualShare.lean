/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Exchange.EqualShare

/-! Worked and boundary cases for two consumers with equal-share utility. -/

open MathlibExt.Economics.Exchange.EqualShare MathlibExt.Economics.Consumer Matrix

namespace DomainsTest.Economics.Exchange.EqualShare

/-- Relative prices `(2,1)` leave good 1 overdemanded: total demand is `(3/2,3)`, not `(2,2)`. -/
example : let x : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![1 / 2, 1]]
    (∀ i, _root_.Economics.Consumer.IsMarshallianDemand (economy.utility i) {z | 0 ≤ z}
      ![2, 1] (![2, 1] ⬝ᵥ economy.endowment i) (x i)) ∧
      ∑ i, x i = ![3 / 2, 3] ∧ ¬ economy.IsWalrasianEquilibrium ![2, 1] x := by
  dsimp only
  refine ⟨(demands_iff (by norm_num) (by norm_num) _).2 (by norm_num), ?_, ?_⟩
  · ext j; fin_cases j <;> norm_num [Fin.sum_univ_two]
  · intro h
    have := ((equilibrium_iff (by norm_num) (by norm_num) _).1 h).1
    norm_num at this

/-- Sum-one normalization halves both nominal prices and leaves both real bundles unchanged. -/
example : economy.IsWalrasianEquilibrium ![1 / 2, 1 / 2] (fun _ => ![1, 1]) ∧
    (∑ j, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j) = 1 := by
  exact ⟨(equilibrium_iff (by norm_num) (by norm_num) _).2 ⟨rfl, rfl⟩,
    by norm_num [Fin.sum_univ_two]⟩

/-- Among strictly positive, sum-normalized equilibria, the price is unique. -/
example {a b : ℝ} {x : Fin 2 → Fin 2 → ℝ} (ha : 0 < a) (hb : 0 < b) (hnorm : a + b = 1)
    (h : economy.IsWalrasianEquilibrium ![a, b] x) :
    a = 1 / 2 ∧ b = 1 / 2 ∧ x = fun _ => ![1, 1] := by
  obtain ⟨he, hx⟩ := (equilibrium_iff ha hb x).1 h
  exact ⟨by linarith, by linarith, hx⟩

/-- No income is a valid boundary case when both prices are positive. -/
example (x : Fin 2 → ℝ) : IsMarshallianDemand utility twoGoodSet ![3, 4] 0 x ↔ x = 0 := by
  rw [isMarshallianDemand_iff (by intro j; fin_cases j <;> norm_num) le_rfl]
  have hz : (![0, 0] : Fin 2 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
  simp [cobbDouglasDemand, hz]

/-- Totalized division at a free good does not produce an optimizer. At `(1,0)` and wealth 1,
`(1,1)` is affordable and strictly preferred to the formula's output. -/
example : ¬ IsMarshallianDemand utility twoGoodSet ![1, 0] 1
    (cobbDouglasDemand (1 / 2) ![1, 0] 1) := by
  intro h
  have hmem : (![1, 1] : Fin 2 → ℝ) ∈ budgetSet twoGoodSet ![1, 0] 1 := by
    refine ⟨?_, ?_⟩
    · intro j; fin_cases j <;> norm_num
    · norm_num [dotProduct, Fin.sum_univ_two]
  have := h.2 _ hmem
  norm_num [utility, cobbDouglasDemand] at this

/-- Neither boundary ray supports any allocation, even with free disposal. -/
example (x : Fin 2 → Fin 2 → ℝ) : ¬ economy.IsWalrasianEquilibrium ![0, 3] x ∧
    ¬ economy.IsWalrasianEquilibrium ![4, 0] x := by
  constructor
  · intro h
    have := prices_pos h 0
    norm_num at this
  · intro h
    have := prices_pos h 1
    norm_num at this

end DomainsTest.Economics.Exchange.EqualShare
