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

/-- Normal-form conditions for an $n \times n$ difference-bound matrix $m$ and a candidate closure
$c$, with entries in $R \cup \{+\infty\}$ for an additive commutative group $R$ with a linear order,
where $D(\cdot)$ is `dbmDomain`:
* $c_{ii} = 0$ for every $i$;
* $m = c$ if and only if $m_{ij} \le m_{ik} + m_{kj}$ for all $i, j, k$ and $m_{ii} = 0$ for all
  $i$;
* whenever $c_{ij} = a$ is finite, some $s \in D(m)$ satisfies $s_j - s_i = a$;
* $D(c) = D(m)$;
* for every matrix $b$ with $D(b) = D(m)$, $c_{ij} \le b_{ij}$ for all $i, j$. -/
public def IsDBMNormalForm {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    (m c : Matrix (Fin n) (Fin n) (WithTop R)) : Prop :=
  (∀ i, c i i = 0) ∧
  (m = c ↔ (∀ i j k, m i j ≤ m i k + m k j) ∧ ∀ i, m i i = 0) ∧
  (∀ i j (a : R), c i j = ↑a → ∃ s ∈ dbmDomain m, s j - s i = a) ∧
  dbmDomain c = dbmDomain m ∧
  (∀ b : Matrix (Fin n) (Fin n) (WithTop R),
    dbmDomain b = dbmDomain m → ∀ i j, c i j ≤ b i j)

/-- For a pivot $k$ and an $n \times n$ matrix $m$ with entries in $R \cup \{+\infty\}$
(`WithTop R`), the pivot update `dbmClosureStep k m` has entry $0$ at $(i, i)$ and
$\min(m_{ij}, m_{ik} + m_{kj})$ at $(i, j)$ for $i \ne j$; addition and minimum are taken in
`WithTop R`, where a summand $+\infty$ makes the sum $+\infty$. -/
public def dbmClosureStep {n : ℕ} {R : Type*} [AddZeroClass R] [LinearOrder R]
    (k : Fin n) (m : Matrix (Fin n) (Fin n) (WithTop R)) :
    Matrix (Fin n) (Fin n) (WithTop R) :=
  fun i j => if i = j then 0 else min (m i j) (m i k + m k j)

/-- For an $n \times n$ matrix $m$ with entries in $\mathbb{Q} \cup \{+\infty\}$ (`WithTop ℚ`) and a
list $p = [p_0, \dots, p_r]$ of indices, the weight is the sum $\sum_{t < r} m_{p_t p_{t+1}}$ of the
consecutive entries, namely `(p.zipWith m p.tail).sum`. It is $0$ for empty and singleton lists, and
$+\infty$ if any consecutive entry is $+\infty$. -/
public def rationalDBMPathWeight {n : ℕ}
    (m : Matrix (Fin n) (Fin n) (WithTop ℚ)) (p : List (Fin n)) : WithTop ℚ :=
  (p.zipWith m p.tail).sum

/-- For an $n \times n$ matrix $m$ with entries in $\mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`) and a
list $p = [p_0, \dots, p_r]$ of indices, the weight is the sum $\sum_{t < r} m_{p_t p_{t+1}}$ of the
consecutive entries, namely `(p.zipWith m p.tail).sum`. It is $0$ for empty and singleton lists, and
$+\infty$ if any consecutive entry is $+\infty$. -/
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

For integer and rational bounds, applying `dbmClosureStep` at every pivot in increasing order
computes this closure (Miné's Figure 7); the real case includes the semantic claims only.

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
      (List.finRange n).foldl (fun b k => dbmClosureStep k b) m = c) ∧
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
      (List.finRange n).foldl (fun b k => dbmClosureStep k b) m = c) ∧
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
