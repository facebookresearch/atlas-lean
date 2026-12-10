/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.MatrixChain.Basic
public import Mathlib.Data.Nat.Choose.Basic

import all CSLibExt.Algorithms.Lean.DynamicProgramming.MatrixChain.Internal.Reconstruction

/-!
# Matrix-chain correctness and cost bounds

Public correctness, exact event-count, and cubic-bound theorems.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MatrixChain

open Cslib.Algorithms.Lean
open Internal

/-- For $n \ge 1$, the full interval $[0, n - 1]$ has length $n$, and the table built on the
dimensions $p_0, \dots, p_n$ stores at this interval a cell that is optimal for it. -/
private theorem fullInterval_cell {n : Nat} (dimensions : Vector Nat (n + 1)) (hn : 0 < n) :
    intervalLength (⟨0, hn⟩ : Fin n) ⟨n - 1, by omega⟩ = n ∧
      ∃ cell, tableGet (buildTable dimensions hn).ret ⟨0, hn⟩ ⟨n - 1, by omega⟩ = some cell ∧
        CellOptimal dimensions ⟨0, hn⟩ ⟨n - 1, by omega⟩ cell := by
  have hInterval : intervalLength (⟨0, hn⟩ : Fin n) ⟨n - 1, by omega⟩ = n := by
    simp only [intervalLength]
    omega
  obtain ⟨cell, hCell, hOptimal, -⟩ :=
    buildTable_correct dimensions hn ⟨0, hn⟩ ⟨n - 1, by omega⟩ (by simp) hInterval.le
  exact ⟨hInterval, cell, hCell, hOptimal⟩

private theorem matrixChainOrderRaw_spec {n : Nat} (dimensions : Vector Nat (n + 1))
    (hn : 0 < n) :
    ∃ (cell : Cell n) (tree : Parenthesization n),
      (matrixChainOrderRaw dimensions hn).ret =
          some { optimalCost := cell.cost, parenthesization := tree } ∧
        CellOptimal dimensions ⟨0, hn⟩ ⟨n - 1, by omega⟩ cell ∧
        IsInterval 0 n tree ∧ scalarMultiplicationCost dimensions tree = cell.cost := by
  obtain ⟨hInterval, cell, hCell, hOptimal⟩ := fullInterval_cell dimensions hn
  obtain ⟨tree, hTree, hTreeInterval, hTreeCost⟩ :=
    reconstruct_correct dimensions (buildTable dimensions hn).ret n
      (buildTable_correct dimensions hn) n ⟨0, hn⟩ ⟨n - 1, by omega⟩
      (Nat.zero_le _) hInterval.le hInterval.le cell hCell
  refine ⟨cell, tree, ?_, hOptimal, ?_, hTreeCost⟩
  · unfold matrixChainOrderRaw
    simp only [TimeM.ret_bind]
    dsimp only [tableGet, tableSet, buildTable, fillLengths, initialTable] at hCell
    rw [hCell]
    simp only [TimeM.ret_bind]
    dsimp only [reconstruct?, tableGet, tableSet, buildTable, fillLengths,
      initialTable] at hTree
    rw [hTree]
    rfl
  · simpa only [hInterval] using hTreeInterval

/-- **Matrix-chain ordering.** Given $n \ge 1$ and natural numbers $p_0, \dots, p_n$, where matrix
$i$ of the chain ($0 \le i < n$) has $p_i$ rows and $p_{i+1}$ columns, the algorithm computes,
bottom-up by interval length, values $m_{i,j}$ for $0 \le i \le j < n$: $m_{i,i} = 0$ and, for
$i < j$, $m_{i,j}$ is the least value of $m_{i,k} + m_{k+1,j} + p_i p_{k+1} p_{j+1}$ over
$i \le k < j$, and the first split point $k$ attaining it is recorded. It then rebuilds a
parenthesization of the whole chain from the recorded split points and returns $m_{0,n-1}$
together with this parenthesization. One event is charged per evaluated split candidate and one
per reconstructed tree node. -/
public def matrixChainOrder {n : Nat}
    (dimensions : Vector Nat (n + 1)) (hn : 0 < n) : TimeM Cost (Result n) :=
  let computation := matrixChainOrderRaw dimensions hn
  have hSome : computation.ret.isSome := by
    obtain ⟨cell, tree, hResult, hOptimal, hInterval, hCost⟩ :=
      matrixChainOrderRaw_spec dimensions hn
    change (matrixChainOrderRaw dimensions hn).ret.isSome
    rw [hResult]
    rfl
  { ret := computation.ret.get hSome, time := computation.time }

private theorem matrixChainOrder_spec {n : Nat} (dimensions : Vector Nat (n + 1))
    (hn : 0 < n) :
    ∃ (cell : Cell n) (tree : Parenthesization n),
      (matrixChainOrder dimensions hn).ret =
          { optimalCost := cell.cost, parenthesization := tree } ∧
        CellOptimal dimensions ⟨0, hn⟩ ⟨n - 1, by omega⟩ cell ∧
        IsInterval 0 n tree ∧ scalarMultiplicationCost dimensions tree = cell.cost := by
  obtain ⟨cell, tree, hResult, hOptimal, hInterval, hCost⟩ :=
    matrixChainOrderRaw_spec dimensions hn
  refine ⟨cell, tree, ?_, hOptimal, hInterval, hCost⟩
  unfold matrixChainOrder
  dsimp only
  apply Option.some_injective _
  exact (Option.some_get _).trans hResult

/-- A parenthesization of $n$ matrices is an interval starting at $0$ of length $n$ exactly when
its leaves, read left to right, are the matrices $0, 1, \dots, n - 1$. -/
private theorem isInterval_zero_iff {n : Nat} (tree : Parenthesization n) :
    IsInterval 0 n tree ↔ tree.matrixIndices = List.finRange n := by
  rw [← (List.map_injective_iff.mpr Fin.val_injective).eq_iff, List.map_coe_finRange_eq_range,
    List.range_eq_range']
  exact ⟨IsInterval.indices, isInterval_of_indices tree⟩

/-- **Matrix-chain ordering returns a valid parenthesization.** For every $n \ge 1$ and all
natural numbers $p_0, \dots, p_n$, the parenthesization returned by the matrix-chain ordering
algorithm on the dimensions $p_0, \dots, p_n$ is valid: its leaves are the matrices
$0, 1, \dots, n - 1$ in order, each exactly once, and at every multiplication node the column
count of the left factor equals the row count of the right factor, where matrix $i$ has $p_i$
rows and $p_{i+1}$ columns. -/
public theorem matrixChainOrder_parenthesization_valid {n : Nat}
    (dimensions : Vector Nat (n + 1)) (hn : 0 < n) :
    let result := (matrixChainOrder dimensions hn).ret
    result.parenthesization.IsValid dimensions := by
  obtain ⟨cell, tree, hResult, hOptimal, hInterval, hCost⟩ :=
    matrixChainOrder_spec dimensions hn
  simp only [hResult]
  constructor
  · exact (isInterval_zero_iff tree).mp hInterval
  · exact hInterval.compatible dimensions

/-- **Matrix-chain ordering reports the cost of its parenthesization.** For every $n \ge 1$ and
all natural numbers $p_0, \dots, p_n$, the scalar-multiplication cost of the parenthesization
returned by the matrix-chain ordering algorithm on the dimensions $p_0, \dots, p_n$ equals the
optimal cost it reports. -/
public theorem matrixChainOrder_cost_eq {n : Nat} (dimensions : Vector Nat (n + 1))
    (hn : 0 < n) :
    let result := (matrixChainOrder dimensions hn).ret
    scalarMultiplicationCost dimensions result.parenthesization = result.optimalCost := by
  obtain ⟨cell, tree, hResult, hOptimal, hInterval, hCost⟩ :=
    matrixChainOrder_spec dimensions hn
  simpa only [hResult] using hCost

/-- **Reported matrix-chain cost is a lower bound.** For every $n \ge 1$, all natural numbers
$p_0, \dots, p_n$ and every parenthesization $T$ of $n$ matrices that is valid for these
dimensions, the optimal cost reported by the matrix-chain ordering algorithm on the dimensions
$p_0, \dots, p_n$ is at most the scalar-multiplication cost of $T$. -/
public theorem matrixChainOrder_minimal {n : Nat} (dimensions : Vector Nat (n + 1))
    (hn : 0 < n) (tree : Parenthesization n) (hTree : tree.IsValid dimensions) :
    (matrixChainOrder dimensions hn).ret.optimalCost ≤
      scalarMultiplicationCost dimensions tree := by
  obtain ⟨cell, resultTree, hResult, hOptimal, hInterval, hCost⟩ :=
    matrixChainOrder_spec dimensions hn
  rw [hResult]
  apply hOptimal.2.2
  simpa only [(fullInterval_cell dimensions hn).1] using (isInterval_zero_iff tree).mpr hTree.1

private theorem matrixChainOrder_time_fields {n : Nat}
    (dimensions : Vector Nat (n + 1)) (hn : 0 < n) :
    (matrixChainOrder dimensions hn).time.candidateEvaluations =
        Nat.choose (n + 1) 3 ∧
      (matrixChainOrder dimensions hn).time.reconstructionNodes = 2 * n - 1 := by
  obtain ⟨hInterval, cell, hCell, -⟩ := fullInterval_cell dimensions hn
  have hReconstruct := reconstruct_time dimensions (buildTable dimensions hn).ret n
    (buildTable_correct dimensions hn) n ⟨0, hn⟩ ⟨n - 1, by omega⟩
    (Nat.zero_le _) hInterval.le hInterval.le cell hCell
  have hBuildCandidates :
      (buildTable dimensions hn).time.candidateEvaluations = Nat.choose (n + 1) 3 := by
    rw [buildTable, fillLengths_candidateEvaluations, candidateCountFor_full,
      candidateCount_eq_choose]
  have hBuildReconstruction :
      (buildTable dimensions hn).time.reconstructionNodes = 0 := by
    rw [buildTable, fillLengths_reconstructionNodes]
  unfold matrixChainOrder matrixChainOrderRaw
  simp only [TimeM.time_bind]
  dsimp only [tableGet, tableSet, buildTable, fillLengths, initialTable] at hCell
  rw [hCell]
  simp only [TimeM.time_bind]
  dsimp only [reconstruct?, tableGet, tableSet, buildTable, fillLengths,
    initialTable] at hReconstruct
  dsimp only [buildTable, fillLengths] at hBuildCandidates hBuildReconstruction
  constructor
  · simp only [add_candidateEvaluations, hBuildCandidates, hReconstruct.1, zero_add]
    split <;> rfl
  · simp only [add_reconstructionNodes, hBuildReconstruction, hReconstruct.2, zero_add]
    split <;> simp [hInterval]

/-- **Split candidates evaluated by matrix-chain ordering.** For every $n \ge 1$ and all natural
numbers $p_0, \dots, p_n$, the matrix-chain ordering algorithm run on the dimensions
$p_0, \dots, p_n$ evaluates exactly $\binom{n+1}{3}$ split candidates.

This is the number of triples $i \le k < j < n$, so the dynamic program evaluates one candidate
for every interval split. -/
public theorem matrixChainOrder_candidateEvaluations {n : Nat}
    (dimensions : Vector Nat (n + 1)) (hn : 0 < n) :
    (matrixChainOrder dimensions hn).time.candidateEvaluations = Nat.choose (n + 1) 3 :=
  (matrixChainOrder_time_fields dimensions hn).1

/-- **Reconstruction size in matrix-chain ordering.** For every $n \ge 1$ and all natural numbers
$p_0, \dots, p_n$, the matrix-chain ordering algorithm run on the dimensions $p_0, \dots, p_n$
charges exactly $2n - 1$ reconstruction events.

This is the number of nodes of a full binary tree with $n$ leaves. -/
public theorem matrixChainOrder_reconstructionNodes {n : Nat}
    (dimensions : Vector Nat (n + 1)) (hn : 0 < n) :
    (matrixChainOrder dimensions hn).time.reconstructionNodes = 2 * n - 1 :=
  (matrixChainOrder_time_fields dimensions hn).2

/-- **Exact event count of matrix-chain ordering.** For every $n \ge 1$ and all natural numbers
$p_0, \dots, p_n$, the total number of events charged by the matrix-chain ordering algorithm run
on the dimensions $p_0, \dots, p_n$ is $\binom{n+1}{3} + (2n - 1)$.

The first term counts evaluated split candidates and the second the nodes of the reconstructed
tree. -/
public theorem matrixChainOrder_time {n : Nat} (dimensions : Vector Nat (n + 1))
    (hn : 0 < n) :
    (matrixChainOrder dimensions hn).time.total =
      Nat.choose (n + 1) 3 + (2 * n - 1) := by
  simp only [Cost.total, matrixChainOrder_candidateEvaluations,
    matrixChainOrder_reconstructionNodes]

/-- **Cubic bound for matrix-chain ordering.** For every $n \ge 1$ and all natural numbers
$p_0, \dots, p_n$, the total number of events charged by the matrix-chain ordering algorithm run
on the dimensions $p_0, \dots, p_n$ is at most $3n^3$. -/
public theorem matrixChainOrder_time_le_three_mul_cube {n : Nat}
    (dimensions : Vector Nat (n + 1)) (hn : 0 < n) :
    (matrixChainOrder dimensions hn).time.total ≤ 3 * n ^ 3 := by
  rw [matrixChainOrder_time]
  rw [← candidateCount_eq_choose]
  have hCandidate := candidateCount_le_cube n
  have hnOne : 1 ≤ n := hn
  have hCube : n ≤ n ^ 3 := by
    calc
      n = n * 1 := by omega
      _ ≤ n * (n * n) := by
        apply Nat.mul_le_mul_left
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      _ = n ^ 3 := by simp [pow_succ, Nat.mul_assoc]
  calc
    candidateCount n + (2 * n - 1) ≤ n ^ 3 + 2 * n := by omega
    _ ≤ n ^ 3 + 2 * n ^ 3 := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hCube) _
    _ = 3 * n ^ 3 := by omega

end Cslib.Algorithms.Lean.MatrixChain
