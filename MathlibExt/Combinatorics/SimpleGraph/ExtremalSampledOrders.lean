/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`CompactnessAndDegeneracy.lean` (openai/ten-proofs at 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI
Adapted portions: the padding comparison and the sampled-to-all-orders transfer.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import MathlibExt.Combinatorics.SimpleGraph.FreeMapNoIsolated

/-!
# Extremal lower bounds between sampled orders

For a fixed finite simple graph without isolated vertices, an eventual lower bound by a positive
real power of the order along a natural sequence tending to infinity gives an eventual lower bound
at every natural order, with a factor of $2^{-\gamma}$ for exponent $\gamma$, when successive
sampled orders grow by at most a factor of two eventually. First crossing needs no monotonicity of
the sequence, and padding by isolated vertices transfers the bound from the lower sampled order.

## References

* OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, companion Lean
  formalization, `CompactnessAndDegeneracy.lean`, `exists_manuscriptVertexCount_bracket`:
  https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18401-L18438
* The padding comparison is `CompactnessConjecture.extremalNumber_monotone_of_no_isolated`:
  https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L2684-L2709
* The final step of `twoDegenerateExtremalCounterexample` in the same file applies the transfer to
  a particular forbidden graph, sequence and exponent:
  https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18490-L18541
-/

namespace SimpleGraph

open Filter

/-- **Padding preserves the extremal bound for a graph without isolated vertices.**
If every vertex of the forbidden simple graph $H$ has a neighbor and $m \le n$, then
$\operatorname{ex}(m; H) \le \operatorname{ex}(n; H)$. Adding isolated vertices to an
$H$-free host introduces no copy of $H$. -/
public theorem extremalNumber_le_of_le_of_no_isolated {V : Type*} (H : SimpleGraph V)
    (hH : ∀ v, ∃ w, H.Adj v w) {m n : ℕ} (hmn : m ≤ n) :
    extremalNumber m H ≤ extremalNumber n H := by
  classical
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hG
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have hpad := card_edgeFinset_le_extremalNumber (free_map_of_no_isolated H hH f hG)
  have hcards := (card_edgeFinset_map f G).symm
  rw [Fintype.card_fin] at hpad
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hpad hcards
  simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using hcards.trans_le hpad

/-- **Extremal lower bounds between sampled orders.** Let `H` be a fixed finite simple graph
with no isolated vertex, and let `N : ℕ → ℕ` tend to infinity. If $\gamma > 0$ and eventually
$N_{j+1} \le 2N_j$ and $N_j^\gamma \le \operatorname{ex}(N_j; H)$, then for every sufficiently
large natural $n$, $2^{-\gamma} n^\gamma \le \operatorname{ex}(n; H)$. The edge counts and orders
are cast to the reals in the power bounds, and no monotonicity of `N` is assumed. The extremal
number forbids a not necessarily induced copy and is zero if there are no admissible hosts.
This generalizes the final transfer in OpenAI's `twoDegenerateExtremalCounterexample`,
`CompactnessAndDegeneracy.lean`, lines 18490–18541. -/
public theorem extremalNumber_eventually_rpow_lower_of_sampled_orders {V : Type*} [Finite V]
    (H : SimpleGraph V) (hH : ∀ v, ∃ w, H.Adj v w) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    {γ : ℝ} (hγ : 0 < γ) (hratio : ∀ᶠ j in atTop, N (j + 1) ≤ 2 * N j)
    (hsample : ∀ᶠ j in atTop, (N j : ℝ) ^ γ ≤ (extremalNumber (N j) H : ℝ)) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-γ) * (n : ℝ) ^ γ ≤ (extremalNumber n H : ℝ) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hratio.and hsample)
  filter_upwards [eventually_ge_atTop (N a)] with n hn
  obtain ⟨j, haj, hj, hj'⟩ := hN.exists_le_lt_succ hn
  obtain ⟨hdouble, hlower⟩ := ha j haj
  have hn₂ : (n : ℝ) ≤ 2 * (N j : ℝ) := by
    exact_mod_cast (hj'.le.trans hdouble)
  have hhalf : (n : ℝ) / 2 ≤ N j := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact hn₂
  calc
    (2 : ℝ) ^ (-γ) * (n : ℝ) ^ γ = ((n : ℝ) / 2) ^ γ := by
      rw [Real.div_rpow (Nat.cast_nonneg n) (by norm_num),
        Real.rpow_neg (by norm_num), div_eq_inv_mul]
    _ ≤ (N j : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) hhalf hγ.le
    _ ≤ (extremalNumber (N j) H : ℝ) := hlower
    _ ≤ (extremalNumber n H : ℝ) := by
      exact_mod_cast extremalNumber_le_of_le_of_no_isolated H hH hj

end SimpleGraph
