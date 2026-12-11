/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Basic

/-!
# Extremal counterexamples to Razborov's bound

Following Nikiforov (Trans. Amer. Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305, proof of
Theorem 1.2), suppose that some weighted fractional graph on `Fin n` violates
`h(e) ≤ t`, and that `n` is least. Among the weighted fractional graphs on `Fin n` with the same
edge density `e`, take one of least triangle density, then one with the most zero off-diagonal
entries, then one with the fewest entries strictly between `0` and `1`: an `Extremal`
configuration (`exists_extremal`). Its weights are all positive (`Extremal.pos`, Claim 2.3), and
it satisfies the Lagrange conditions (`Extremal.lagrange`, equations (12) and (13)).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

variable {n : ℕ}

/-- Weighted fractional graphs on `Fin n` with edge density `e`. -/
def Feasible (n : ℕ) (e : ℝ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  IsFractionalGraph A ∧ IsProbVec x ∧ edgeDensity A x = e

open Classical in
/-- The number of zero off-diagonal entries of a matrix. -/
noncomputable def zeroCount (A : Fin n → Fin n → ℝ) : ℕ :=
  #{p : Fin n × Fin n | p.1 ≠ p.2 ∧ A p.1 p.2 = 0}

open Classical in
/-- The number of entries of a matrix strictly between `0` and `1`. -/
noncomputable def fracCount (A : Fin n → Fin n → ℝ) : ℕ :=
  #{p : Fin n × Fin n | 0 < A p.1 p.2 ∧ A p.1 p.2 < 1}

/-- **Extremal counterexample.** A weighted fractional graph `(A, x)` on `Fin n` with edge
density `e` violating Razborov's bound, where `n` is least, `(A, x)` has the least triangle
density among the weighted fractional graphs on `Fin n` with edge density `e`, and among those
minimizers `A` has the most zero off-diagonal entries and then the fewest fractional entries. -/
structure Extremal (n : ℕ) (e : ℝ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Prop where
  feasible : Feasible n e A x
  lt : triangleDensity A x < razborovTriangleDensity e
  minimal_n : ∀ k < n, ∀ (B : Fin k → Fin k → ℝ) (y : Fin k → ℝ), IsFractionalGraph B →
    IsProbVec y → razborovTriangleDensity (edgeDensity B y) ≤ triangleDensity B y
  isMin : ∀ B y, Feasible n e B y → triangleDensity A x ≤ triangleDensity B y
  maxZero : ∀ B y, Feasible n e B y → triangleDensity B y = triangleDensity A x →
    zeroCount B ≤ zeroCount A
  minFrac : ∀ B y, Feasible n e B y → triangleDensity B y = triangleDensity A x →
    zeroCount B = zeroCount A → fracCount A ≤ fracCount B

/-- A least counterexample yields an extremal one. -/
theorem exists_extremal
    (ih : ∀ k < n, ∀ (B : Fin k → Fin k → ℝ) (y : Fin k → ℝ), IsFractionalGraph B →
      IsProbVec y → razborovTriangleDensity (edgeDensity B y) ≤ triangleDensity B y)
    {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ} (hA : IsFractionalGraph A) (hx : IsProbVec x)
    (hlt : triangleDensity A x < razborovTriangleDensity (edgeDensity A x)) :
    ∃ B y, Extremal n (edgeDensity A x) B y := by
  sorry

/-- **Claim 2.3.** The weights of an extremal configuration are positive. -/
theorem Extremal.pos {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ} (h : Extremal n e A x)
    (i : Fin n) : 0 < x i := by
  sorry

/-- **Lagrange conditions** (Nikiforov's equations (12) and (13)). -/
theorem Extremal.lagrange {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) :
    ∃ l m : ℝ, (∀ i, triDegree A x i = 2 * l * degree A x i + m) ∧
      ∀ i j, 0 < A i j → A i j < 1 → codegree A x i j = l := by
  sorry

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
