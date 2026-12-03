/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.MaxSAT.Basic
public import Mathlib.Basic.NNReal.Basic
public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation

/-!
# The Goemans–Williamson relaxation of MAX-2SAT

For each literal, its polarity determines whether its truth sign agrees with the sign of its
variable relative to a common reference. Unary and binary clauses give nonnegative linear
combinations of signed pair terms. The relaxation replaces the products by inner products of
unit vectors in dimension `n + 1`, including a unit vector for the reference.

## References

M. X. Goemans and D. P. Williamson, "Improved approximation algorithms for maximum cut and
satisfiability problems using semidefinite programming", *J. ACM* 42(6) (1995), §7.2.1,
pp. 1133–1135, programs (Q′), (SAT) and (P′).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson

open Finset
open scoped NNReal

/-- A weighted 2-CNF formula over `n` variables. Distinct indices may carry the same clause;
each such occurrence has its own nonnegative weight. Within a clause only distinct literals
are counted, as in Goemans–Williamson §7.2. -/
structure Instance (n : ℕ) (ι : Type*) where
  /-- The finite set of literals in each clause. -/
  clause : ι → Finset (Lit n)
  /-- A 2-CNF clause has at most two literals. -/
  card_le_two : ∀ i, (clause i).card ≤ 2
  /-- Nonnegative weight of each clause occurrence. -/
  weight : ι → ℝ≥0

/-- The real sign for a positive or negative literal, respectively. -/
noncomputable def polarity (b : Bool) : ℝ := if b then 1 else -1

/-- The clause term of (P′) in Gram coordinates, with `none` the reference. A unary clause
uses `(1 + sᵢY₀ᵢ)/2`. A binary clause uses the two reference terms and the opposite-sign pair
term, each divided by four. The ordered double sum counts the two literal orders with half
weight each, which equals one pair term on a symmetric matrix. The empty sum is zero. Only
clauses of cardinality at most two are used by an `Instance`. -/
noncomputable def clauseScore {n : ℕ} (Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (C : Finset (Lit n)) : ℝ :=
  if C.card = 1 then
    ∑ l ∈ C, (1 + polarity l.2 * Y none (some l.1)) / 2
  else
    (∑ l ∈ C, (1 + polarity l.2 * Y none (some l.1)) / 4) +
      ∑ l ∈ C, ∑ k ∈ C, if l = k then 0 else
        (1 - polarity l.2 * polarity k.2 * Y (some l.1) (some k.1)) / 8

namespace Instance

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Total weight of the clauses satisfied by a Boolean assignment, with multiplicity. -/
noncomputable def satisfiedWeight (F : Instance n ι) (a : Fin n → Bool) : ℝ := by
  classical
  exact ∑ i, if MaxSAT.clauseSat a (F.clause i) then (F.weight i : ℝ) else 0

/-- SDP objective: weight the clause terms by their occurrence weights. Its feasible matrices
are `MathlibExt.Combinatorics.Optimization.GoemansWilliamson.SDPFeasible` on `Option (Fin n)`. -/
noncomputable def sdpObjective (F : Instance n ι)
    (Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) : ℝ :=
  ∑ i, (F.weight i : ℝ) * clauseScore Y (F.clause i)

/-- Objective of (P′) on a family of vectors in dimension `n + 1`. Feasibility requires unit
norm for every vector, including `v none`; the objective itself is defined even off that set. -/
noncomputable def vectorObjective (F : Instance n ι)
    (v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  F.sdpObjective (Matrix.gram ℝ v)

/-- The objective values attained by unit vector families for the relaxation. -/
noncomputable def relaxationValues (F : Instance n ι) : Set ℝ :=
  {z | ∃ v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
    (∀ i, ‖v i‖ = 1) ∧ F.vectorObjective v = z}

/-- The optimal value of the vector relaxation, defined as the supremum of its feasible
objective values. Attainment and comparison with the Boolean objective are separate results. -/
noncomputable def relaxationValue (F : Instance n ι) : ℝ := sSup F.relaxationValues

/-- An ε-optimal family is feasible, and its objective is at least the optimum minus ε. -/
def EpsilonOptimal (F : Instance n ι) (ε : ℝ)
    (v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ F.relaxationValue - ε ≤ F.vectorObjective v

end Instance
end Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson
