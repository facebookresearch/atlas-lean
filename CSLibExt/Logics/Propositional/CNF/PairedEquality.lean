/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Semantics
import Mathlib.Tactic

/-! # Two directed implication clauses per compared pair -/

@[expose] public section

namespace Cslib.Logic.LegacyPL.PairedEquality

private def block (p : Nat × Nat) : CNF :=
  [[(p.1,false),(p.2,true)],[(p.1,true),(p.2,false)]]

/-- **Two-clause encoding of coordinatewise equality.**
Each pair gives the indices of a left wire and a right wire in one Boolean assignment.
Emit the forward and reverse implication for every pair, preserving order and duplicates.
An empty list of pairs gives the empty conjunction.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.3.3, Example 2.13, p. 46, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
displayed word comparison is encoded here as a native clause list. -/
@[no_expose] def compile (wires : List (Nat × Nat)) : CNF := wires.flatMap block

private theorem block_ok (v : Nat → Bool) (p : Nat × Nat) :
    CNF.Satisfies v (block p) ↔ v p.1 = v p.2 := by
  obtain ⟨a,b⟩ := p
  cases ha : v a <;> cases hb : v b <;>
    simp only [block, CNF.satisfies_cons, CNF.satisfies_nil, CNFClause.satisfies_cons,
      CNFClause.satisfies_nil, CNFLiteral.satisfies_def, ha, hb] <;> decide

/-- **Exact semantics and width of the paired clauses.**
For every wire-pair list and every Boolean valuation, the formula is satisfied precisely
when each pair carries equal values. There are two clauses per pair and every clause has
length two, including when both indices of a pair coincide.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.3.3, Example 2.13, p. 46, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
general wire-index representation and size identities are supplied here. -/
theorem specification (v : Nat → Bool) (ps : List (Nat × Nat)) :
    (CNF.Satisfies v (compile ps) ↔ ∀ p ∈ ps, v p.1 = v p.2) ∧
    (compile ps).length = 2*ps.length ∧ ∀ c ∈ compile ps, c.length = 2 := by
  induction ps with
  | nil => simp [compile]
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := ih
    change (CNF.Satisfies v (block p ++ compile ps) ↔ _) ∧ _
    refine ⟨by rw [CNF.satisfies_append, block_ok, a]; simp,?_,?_⟩
    · change (block p ++ compile ps).length = _
      rw [List.length_append,b]; change 2 + 2*ps.length = 2*(ps.length+1); omega
    · intro q hq
      change q ∈ block p ++ compile ps at hq
      rcases List.mem_append.mp hq with hb | ht
      · simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with rfl | rfl <;> rfl
      · exact c q ht

/-- **One unsatisfied clause for each unequal coordinate.**
For any list of compared wire pairs and any assignment, count the emitted clauses that have
no true literal. This is exactly the number of pair occurrences with differing values.
Thus the count measures Hamming disagreement, not just whether the words are different.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.3.3, Example 2.13, p. 46, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
book gives the equality test; the exact violation count is proved here. -/
theorem violation_count (v : Nat → Bool) (ps : List (Nat × Nat)) :
    ((compile ps).filter fun c => !(c.any fun lit => v lit.1 == lit.2)).length =
      (ps.filter fun p => v p.1 != v p.2).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    change (((block (a,b) ++ compile ps).filter _).length) = _
    cases ha : v a <;> cases hb : v b <;>
      simp [block,ha,hb,ih]

end Cslib.Logic.LegacyPL.PairedEquality
