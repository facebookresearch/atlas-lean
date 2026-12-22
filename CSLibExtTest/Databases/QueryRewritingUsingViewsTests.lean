/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.QueryRewritingUsingViews

/-!
# Tests for rewritings of conjunctive queries using views

Example 2.2 of Levy, Mendelzon, Sagiv and Srivastava: the query
`q(X, U) :- p(X, Y), p'(Y, Z), p₁(X, W), p₂(W, U)` is rewritten using the view
`v(A, B) :- p(A, C), p'(C, B), p₁(A, D)` as `q(X, U) :- v(X, Z), p₁(X, W), p₂(W, U)`. The
rewriting is checked directly and through its expansion.

Source: A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, *Answering queries using
views*, PODS 1995, Example 2.2.
-/

namespace CSLibExtTest.Databases.QueryRewritingUsingViewsTests

open Cslib.Databases.ConjunctiveQueries Cslib.Databases.ConjunctiveQueries.WithConstants
  Cslib.Databases.ConjunctiveQueries.UsingViews

/-- The query `q(X, U) :- p(X, Y), p'(Y, Z), p₁(X, W), p₂(W, U)`, with relation names
`p = 0`, `p' = 1`, `p₁ = 2`, `p₂ = 3` and variables `X = 0`, `Y = 1`, `Z = 2`, `W = 3`,
`U = 4`. -/
def exQ : ComparisonQuery ℕ where
  head := [.var 0, .var 4]
  atoms := [(0, [.var 0, .var 1]), (1, [.var 1, .var 2]), (2, [.var 0, .var 3]),
    (3, [.var 3, .var 4])]
  comparisons := []

/-- The view `v(A, B) :- p(A, C), p'(C, B), p₁(A, D)`, with variables `A = 0`, `B = 1`, `C = 2`,
`D = 3`. -/
def exV : Fin 1 → ComparisonQuery ℕ := fun _ =>
  { head := [.var 0, .var 1]
    atoms := [(0, [.var 0, .var 2]), (1, [.var 2, .var 1]), (2, [.var 0, .var 3])]
    comparisons := [] }

/-- The rewriting `q(X, U) :- v(X, Z), p₁(X, W), p₂(W, U)`. -/
def exQ' : ComparisonQuery (ℕ ⊕ Fin 1) where
  head := [.var 0, .var 4]
  atoms := [(.inr 0, [.var 0, .var 2]), (.inl 2, [.var 0, .var 3]), (.inl 3, [.var 3, .var 4])]
  comparisons := []

/-- Example 2.2: `q(X, U) :- v(X, Z), p₁(X, W), p₂(W, U)` is a rewriting of the query using the
view. -/
theorem isRewriting_exQ' : IsRewriting exV exQ exQ' := by
  refine ⟨fun D => ?_, ⟨_, List.mem_cons_self, 0, rfl⟩⟩
  ext t
  constructor
  · rintro ⟨σ, ⟨hσ, -⟩, rfl⟩
    simp only [exQ', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hσ
    obtain ⟨⟨τ, ⟨hτ, -⟩, hτh⟩, h2, h3⟩ := hσ
    simp only [exV, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hτ
    obtain ⟨h0, h1, -⟩ := hτ
    simp only [exV, List.map_cons, List.map_nil, Term.eval, List.cons.injEq, and_true] at hτh
    obtain ⟨hA, hB⟩ := hτh
    refine ⟨fun v => if v = 1 then τ 2 else σ v, ⟨?_, by simp [exQ]⟩,
      by simp [exQ, exQ', Term.eval]⟩
    simp only [exQ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Term.eval, dbInterp, hA] using h0
    · simpa [Term.eval, dbInterp, hB] using h1
    · simpa [Term.eval, viewInterp, dbInterp] using h2
    · simpa [Term.eval, viewInterp, dbInterp] using h3
  · rintro ⟨σ, ⟨hσ, -⟩, rfl⟩
    simp only [exQ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hσ
    obtain ⟨h0, h1, h2, h3⟩ := hσ
    refine ⟨σ, ⟨?_, by simp [exQ']⟩, by simp [exQ, exQ']⟩
    simp only [exQ', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, by simpa [viewInterp] using h2, by simpa [viewInterp] using h3⟩
    refine ⟨fun v => if v = 0 then σ 0 else if v = 1 then σ 2 else if v = 2 then σ 1 else σ 3,
      ⟨?_, by simp [exV]⟩, by simp [exV, Term.eval]⟩
    simp only [exV, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by simpa [Term.eval] using h0, by simpa [Term.eval] using h1,
      by simpa [Term.eval] using h2⟩

/-- Example 2.2 through its expansion: the expansion of the rewriting is equivalent to the
query. -/
example : Equivalent (expand exV exQ') exQ :=
  (isRewriting_iff_equivalent_expand exV exQ ⟨_, List.mem_cons_self, 0, rfl⟩).mp
    isRewriting_exQ'

end CSLibExtTest.Databases.QueryRewritingUsingViewsTests
