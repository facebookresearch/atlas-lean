/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.StaticAnalysis.OctagonDomain
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Correctness
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Basic.Real.Basic

namespace Cslib.StaticAnalysis

open Cslib.Algorithms.Lean.FloydWarshall

/-- Normal-form conditions for a DBM `m` and its proposed closure `c`:
* `c i i = 0` for every `i`;
* `m = c ↔ (∀ i j k, m i j ≤ m i k + m k j) ∧ ∀ i, m i i = 0`, with both
  the triangle inequalities and the zero diagonal imposed on `m`;
* whenever `c i j = ↑a` is finite, some `s ∈ dbmDomain m` satisfies `s j - s i = a`;
* `dbmDomain c = dbmDomain m`;
* for every matrix `b` with `dbmDomain b = dbmDomain m`, `c i j ≤ b i j` for all `i, j`. -/
public def IsDBMNormalForm {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    (m c : Matrix (Fin n) (Fin n) (WithTop R)) : Prop :=
  (∀ i, c i i = 0) ∧
  (m = c ↔ (∀ i j k, m i j ≤ m i k + m k j) ∧ ∀ i, m i i = 0) ∧
  (∀ i j (a : R), c i j = ↑a → ∃ s ∈ dbmDomain m, s j - s i = a) ∧
  dbmDomain c = dbmDomain m ∧
  (∀ b : Matrix (Fin n) (Fin n) (WithTop R),
    dbmDomain b = dbmDomain m → ∀ i j, c i j ≤ b i j)

/-- The pivot update has `(dbmClosureStep k m) i j = 0` when `i = j`, and
`min (m i j) (m i k + m k j)` otherwise. Addition and minimum are taken in
`WithTop R`, where a `⊤` summand makes the sum `⊤`. -/
public def dbmClosureStep {n : ℕ} {R : Type*} [AddZeroClass R] [LinearOrder R]
    (k : Fin n) (m : Matrix (Fin n) (Fin n) (WithTop R)) :
    Matrix (Fin n) (Fin n) (WithTop R) :=
  fun i j => if i = j then 0 else min (m i j) (m i k + m k j)

/-- For `p = [p₀, …, pᵣ]`, the weight is the sum of the consecutive entries
`m pₜ pₜ₊₁` for `t < r`, namely `(p.zipWith m p.tail).sum`, in `WithTop ℚ`.
It is `0` for empty and singleton lists, and `⊤` if any consecutive entry is `⊤`. -/
public def rationalDBMPathWeight {n : ℕ}
    (m : Matrix (Fin n) (Fin n) (WithTop ℚ)) (p : List (Fin n)) : WithTop ℚ :=
  (p.zipWith m p.tail).sum

/-- For `p = [p₀, …, pᵣ]`, the weight is `(p.zipWith m p.tail).sum`: the sum
of the consecutive entries `m pₜ pₜ₊₁` for `t < r` in `WithTop ℝ`.
It is `0` for empty and singleton lists, and `⊤` if any consecutive entry is `⊤`. -/
public def realDBMPathWeight {n : ℕ}
    (m : Matrix (Fin n) (Fin n) (WithTop ℝ)) (p : List (Fin n)) : WithTop ℝ :=
  (p.zipWith m p.tail).sum

/-- **Shortest-path closure is a normal form for difference-bound matrices.** For a finite DBM
with nonempty domain, its potential graph has no negative cycle. Its closure has zero diagonal,
least attained path weights for reachable pairs, and infinity for unreachable pairs. It equals
the original matrix exactly when the diagonal is zero and all triangle inequalities hold;
every finite closed bound is saturated by a satisfying assignment; and it is the pointwise
least matrix with the same domain. These semantic assertions hold over integers, rationals and
reals, including zero variables. The finite index type `Fin n` supplies finiteness, with no
positivity assumption on `n`. Vertex sequences below describe paths in `potentialGraph` via
its finite entries; every closed finite-edge chain has nonnegative weight.

For integer bounds, the pivot updates compute this closure and agree with the existing
Floyd–Warshall algorithm, which counts exactly `n ^ 2 + n ^ 3` events. Rational bounds have a
common positive integer denominator: scaling preserves paths, multiplies every path weight by
that denominator, and reduces closure computation to integer Floyd–Warshall. Computation
claims are restricted to integer and rational bounds; the real case includes the semantic claims.

Source: Antoine Miné, *The Octagon Abstract Domain*, WCRE 2001, IEEE, pp. 310–319,
doi:10.1109/WCRE.2001.957836, Section V.B, Theorem 3 and Figure 7;
https://arxiv.org/abs/cs/0703084. -/
public theorem_wanted dbm_shortestPathClosure_normalForm (n : ℕ) :
  (∀ m : Matrix (Fin n) (Fin n) (WithTop ℤ), (dbmDomain m).Nonempty →
    NoNegativeCycle m ∧
    (∀ i (p : List (Fin n)), IsWeightedPath m i i p → 0 ≤ pathWeight m p) ∧
    ∃ c : Matrix (Fin n) (Fin n) (WithTop ℤ),
      (∀ i j, IsStageShortestPathWeight m n i j (c i j)) ∧
      (∀ i j, c i j = ⊤ ↔ ¬∃ p, IsWeightedPath m i j p) ∧
      IsDBMNormalForm m c ∧
      (List.finRange n).foldl (fun b k => dbmClosureStep k b) m = c ∧
      c = (floydWarshall m).ret ∧
      (floydWarshall m).time.total = n ^ 2 + n ^ 3) ∧
  (∀ m : Matrix (Fin n) (Fin n) (WithTop ℚ), (dbmDomain m).Nonempty →
    (∀ i (p : List (Fin n)), p.IsChainFromTo (fun u v => m u v ≠ ⊤) i i →
      0 ≤ rationalDBMPathWeight m p) ∧
    ∃ c : Matrix (Fin n) (Fin n) (WithTop ℚ),
      (∀ i j, c i j ≠ ⊤ →
        IsLeast {a : WithTop ℚ | ∃ p : List (Fin n),
          p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j ∧
          rationalDBMPathWeight m p = a} (c i j)) ∧
      (∀ i j, c i j = ⊤ ↔ ¬∃ p : List (Fin n),
        p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j) ∧
      IsDBMNormalForm m c ∧
      (List.finRange n).foldl (fun b k => dbmClosureStep k b) m = c ∧
      ∃ (d : ℕ) (w : Matrix (Fin n) (Fin n) (WithTop ℤ)),
        0 < d ∧
        (∀ i j, WithTop.map (fun a : ℚ => (d : ℚ) * a) (m i j) =
          WithTop.map (fun a : ℤ => (a : ℚ)) (w i j)) ∧
        (dbmDomain w).Nonempty ∧ NoNegativeCycle w ∧
        (∀ i j p, IsWeightedPath w i j p ↔
          p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j) ∧
        (∀ p, WithTop.map (fun a : ℤ => (a : ℚ)) (pathWeight w p) =
          WithTop.map (fun a : ℚ => (d : ℚ) * a) (rationalDBMPathWeight m p)) ∧
        c = (fun i j => WithTop.map (fun a : ℤ => (a : ℚ) / (d : ℚ))
          ((floydWarshall w).ret i j)) ∧
        (floydWarshall w).time.total = n ^ 2 + n ^ 3) ∧
  (∀ m : Matrix (Fin n) (Fin n) (WithTop ℝ), (dbmDomain m).Nonempty →
    (∀ i (p : List (Fin n)), p.IsChainFromTo (fun u v => m u v ≠ ⊤) i i →
      0 ≤ realDBMPathWeight m p) ∧
    ∃ c : Matrix (Fin n) (Fin n) (WithTop ℝ),
      (∀ i j, c i j ≠ ⊤ →
        IsLeast {a : WithTop ℝ | ∃ p : List (Fin n),
          p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j ∧
          realDBMPathWeight m p = a} (c i j)) ∧
      (∀ i j, c i j = ⊤ ↔ ¬∃ p : List (Fin n),
        p.IsChainFromTo (fun u v => m u v ≠ ⊤) i j) ∧
      IsDBMNormalForm m c)

end Cslib.StaticAnalysis
