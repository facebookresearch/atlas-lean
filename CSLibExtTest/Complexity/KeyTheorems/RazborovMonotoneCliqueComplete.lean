/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.RazborovMonotoneCliqueComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.RazborovMonotoneClique

namespace CSLibExtTest.Complexity.KeyTheorems.RazborovMonotoneCliqueComplete

/-- Positive test: `alon_boppana_monotone_clique` provides `c > 0` and `n₀` such that every
well-formed monotone circuit computing `CLIQUE(n, ⌊(n / (8 log₂ n))^(2/3)⌋)` for `n ≥ n₀`
has at least `exp (c * (n / log₂ n)^(1/3))` gates. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ C : List (ACGate (n * n)), WellFormedCircuit C → IsMonotoneCircuit C →
      (∀ x : List Bool, x.length = n * n →
        ((circuitEval C (fun i => x.getD (i : ℕ) false)).getLast? = some true ↔
          cliqueOfSize n ⌊((n : ℝ) / (8 * Real.logb 2 n)) ^ ((2 : ℝ) / 3)⌋₊ x)) →
        Real.exp (c * ((n : ℝ) / Real.logb 2 n) ^ ((1 : ℝ) / 3)) ≤ C.length :=
  alon_boppana_monotone_clique

/-- Positive test: `cliqueOfSize 4 3` holds on the complete graph `K₄`. -/
example : cliqueOfSize 4 3 (List.replicate 16 true) := by
  refine ⟨{0, 1, 2}, by decide, by decide, ?_⟩
  intro a ha b hb _
  have ha' : a < 4 := by fin_cases ha <;> decide
  have hb' : b < 4 := by fin_cases hb <;> decide
  have hlt : a * 4 + b < 16 := by omega
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

/-- Genuine negative boundary test: when the clique threshold is `s = 0` instead of
`⌊(n / (8 log₂ n))^(2/3)⌋`, a 1-gate well-formed monotone circuit `[.andGate []]` computes
`cliqueOfSize n 0` for every `n`, violating any `> 1` exponential lower bound. -/
example (n : ℕ) :
    ∃ C : List (ACGate (n * n)), WellFormedCircuit C ∧ IsMonotoneCircuit C ∧
      C.length = 1 ∧
      (∀ x : List Bool, x.length = n * n →
        ((circuitEval C (fun i => x.getD (i : ℕ) false)).getLast? = some true ↔
          cliqueOfSize n 0 x)) := by
  refine ⟨[.andGate []], ?_, ?_, rfl, ?_⟩
  · intro i hi j hj
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [gateInputs] at hj
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    trivial
  · intro x _
    simp only [circuitEval, List.foldl_cons, List.foldl_nil, List.nil_append, gateValue,
      List.all_nil, List.getLast?_singleton, true_iff]
    exact ⟨∅, by simp, by simp, by simp⟩

end CSLibExtTest.Complexity.KeyTheorems.RazborovMonotoneCliqueComplete
