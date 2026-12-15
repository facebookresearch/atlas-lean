/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTriangles

/-!
# Decode canonical 3SAT bitstrings into triangle formulas

The decoder rejects bitstrings that do not encode a CNF formula, or whose formula has a clause
wider than three. Accepted encodings produce the finite triangle construction, preserving
satisfiability and retaining a rejection outcome for every malformed input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Complexity.Karp Cslib.CookLevin Cslib.Logic.LegacyPL

/-- The width test used by the canonical 3SAT language implies the hypothesis of triangle
preparation. -/
theorem width_of_is3 {φ : CNF} (h : is3 φ = true) : ∀ c ∈ φ, c.length ≤ 3 :=
  fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)

/-- Decode and prepare a canonical 3SAT instance. Wider clauses and undecodable words give
`none`. -/
def prepareTriangleBits (x : List Bool) : Option (Σ n, TriangleFormula n) :=
  match decodeCNF x with
  | none => none
  | some φ =>
    if h : is3 φ = true then some ⟨_, prepareTriangles φ (width_of_is3 h)⟩ else none

/-- The canonical 3SAT decision predicate accepts precisely the bitstrings whose prepared
triangle formula is defined and has a satisfying assignment. -/
theorem sat3Dec_eq_true_iff_prepareTriangleBits (x : List Bool) : sat3Dec x = true ↔
    ∃ p, prepareTriangleBits x = some p ∧
      ∃ a : Fin p.1 → Bool, ∀ t ∈ p.2, t.Satisfies a := by
  classical
  cases h : decodeCNF x with
  | none =>
    have hn : ¬ ∃ φ : CNF, encodeCNF φ = x ∧ is3 φ = true ∧ CNFSat φ := by
      rintro ⟨φ, he, -, -⟩
      have hs := (decodeCNF_eq_some_iff x φ).mpr he.symm
      rw [h] at hs
      cases hs
    simp [sat3Dec, prepareTriangleBits, h, hn]
  | some φ =>
    have he := ((decodeCNF_eq_some_iff x φ).mp h).symm
    have hc : (∃ ψ : CNF, encodeCNF ψ = x ∧ is3 ψ = true ∧ CNFSat ψ) ↔
        is3 φ = true ∧ CNFSat φ := by
      constructor
      · rintro ⟨ψ, hψ, hw, hs⟩
        have hsame := encodeCNF_injective (hψ.trans he.symm)
        exact hsame ▸ ⟨hw, hs⟩
      · intro hφ
        exact ⟨φ, he, hφ⟩
    by_cases ht : is3 φ = true
    · simp [sat3Dec, prepareTriangleBits, h, ht, hc, prepareTriangles_sat_iff]
    · simp [sat3Dec, prepareTriangleBits, h, ht, hc]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
