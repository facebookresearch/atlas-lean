/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Transcriptomics.VelocityTransitionMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Velocity-directed transition matrices on small graphs

The Pearson correlation on three genes: perfectly correlated, anticorrelated and constant
vectors. On the path `0 - 1 - 2`, the end cell `0` has one neighbour and moves to it with
probability `1`; the middle cell `1` has two, its velocity probabilities increase with the
correlation and tend to the uniform and the concentrated distributions; and the chain is
irreducible. On the two disjoint edges `0 - 1` and `2 - 3` the chain is reducible, and no power of
the transition matrix leads from `0` to `2`. A matrix with no edges gives zero rows, which are not
stochastic.
-/

namespace DomainsTest.Biology.Transcriptomics.VelocityTransitionMatrix

open Domains.Biology.Transcriptomics.VelocityTransitionMatrix
open Domains.Biology.Transcriptomics.VelocityTransitionMatrix.transitionMatrix
open Filter Finset Matrix Topology

/-! ## The Pearson correlation -/

example : pearson ![(0 : ℝ), 1, 2] ![1, 3, 5] = 1 := by
  have h : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [pearson, Fin.sum_univ_three, Fintype.card_fin]
  norm_num [h]

example : pearson ![(0 : ℝ), 1, 2] ![2, 1, 0] = -1 := by
  have h : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [pearson, Fin.sum_univ_three, Fintype.card_fin]
  norm_num [h]

/-- A constant vector has no Pearson correlation; the formula divides by zero and gives `0`. -/
example : pearson ![(1 : ℝ), 1, 1] ![0, 1, 2] = 0 := by
  simp only [pearson, Fin.sum_univ_three, Fintype.card_fin]
  norm_num

/-! ## The path `0 - 1 - 2` -/

/-- The adjacency matrix of the path `0 - 1 - 2`. -/
private noncomputable def path : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

private theorem path_nonneg : ∀ i j, 0 ≤ path i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [path]

private theorem path_isSymm : path.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [path]

private theorem path_neighbour : ∀ i, ∃ j, 0 < path i j := by
  intro i
  fin_cases i
  · exact ⟨1, by simp [path]⟩
  · exact ⟨0, by simp [path]⟩
  · exact ⟨1, by simp [path]⟩

private theorem path_neighbours_zero : ({l | 0 < path 0 l} : Finset (Fin 3)) = {1} := by
  ext l
  fin_cases l <;> simp [path]

private theorem path_neighbours_one : ({l | 0 < path 1 l} : Finset (Fin 3)) = {0, 2} := by
  ext l
  fin_cases l <;> simp [path]

private theorem path_card_one : #({l | 0 < path 1 l} : Finset (Fin 3)) = 2 := by
  rw [path_neighbours_one]
  rfl

/-- The end cell `0` moves to its only neighbour with velocity probability `1`, whatever the
correlations and the inverse temperature. -/
example (c : Matrix (Fin 3) (Fin 3) ℝ) (σ : ℝ) : velocityKernel path c σ 0 1 = 1 :=
  velocityKernel_eq_one c σ path_neighbours_zero

/-- Hence every transition matrix on the path moves the end cell `0` to `1` with probability
`1`: so do its velocity and similarity kernels. -/
example (x v : Fin 3 → Fin 2 → ℝ) (σ lam : ℝ) : transitionMatrix x v path σ lam 0 1 = 1 := by
  rw [transitionMatrix_apply, velocityKernel_eq_one _ σ path_neighbours_zero,
    similarityKernel_apply, Fin.sum_univ_three]
  simp [path]

/-- Every transition matrix on the path with `lam ∈ [0, 1]` is row-stochastic, and never moves
the end cell `0` to the other end `2`, which is not its neighbour. -/
example (x v : Fin 3 → Fin 2 → ℝ) (σ lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    transitionMatrix x v path σ lam ∈ rowStochastic ℝ (Fin 3) ∧
      transitionMatrix x v path σ lam 0 2 = 0 := by
  obtain ⟨hP, hpos⟩ := transitionMatrix_rowStochastic_and_support x v path_nonneg path_neighbour σ
    hlam₀ hlam₁
  refine ⟨hP, le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_rowStochastic hP)⟩
  simpa [path] using (hpos 0 2).1 h

/-- The middle cell, with correlation `0` towards `0` and `1` towards `2`: at `σ = 1` it moves
to `2` with velocity probability `e / (1 + e)`. -/
example : velocityKernel path !![0, 0, 0; 0, 0, 1; 0, 0, 0] 1 1 2 =
    Real.exp 1 / (1 + Real.exp 1) := by
  rw [velocityKernel_apply, ite_eq_left (by simp [path]), path_neighbours_one,
    sum_pair (by decide)]
  simp

/-- Raising the correlation towards `2` from `0` to `1` raises the velocity probability, from
`1 / 2`. -/
example : (1 : ℝ) / 2 <
    velocityKernel path ((0 : Matrix (Fin 3) (Fin 3) ℝ).updateRow 1
      (Function.update ((0 : Matrix (Fin 3) (Fin 3) ℝ) 1) 2 1)) 1 1 2 := by
  have hmono := velocityKernel_strictMono (0 : Matrix (Fin 3) (Fin 3) ℝ) one_pos
    (show 0 < path 1 2 by simp [path]) path_card_one.ge
  have h0 : velocityKernel path ((0 : Matrix (Fin 3) (Fin 3) ℝ).updateRow 1
      (Function.update ((0 : Matrix (Fin 3) (Fin 3) ℝ) 1) 2 0)) 1 1 2 = 1 / 2 := by
    rw [velocityKernel_apply, ite_eq_left (by simp [path]), path_neighbours_one,
      sum_pair (by decide)]
    simp [updateRow_apply]
    norm_num
  exact h0 ▸ hmono (show (0 : ℝ) < 1 from one_pos)

/-- As `σ → 0⁺` the middle cell's velocity probabilities become uniform on its two neighbours. -/
example (c : Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (fun σ => velocityKernel path c σ 1 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := (velocityKernel_monotone_and_limits c (show 0 < path 1 2 by simp [path])).2.2.2.2
  rwa [path_card_one, Nat.cast_ofNat, ← one_div] at h

/-- As `σ → ∞` the middle cell, with correlation `0` towards `0` and `1` towards `2`, moves to
`2` with probability tending to `1` and to `0` with probability tending to `0`. -/
example : Tendsto (fun σ => velocityKernel path !![0, 0, 0; 0, 0, 1; 0, 0, 0] σ 1 2) atTop
      (𝓝 1) ∧
    Tendsto (fun σ => velocityKernel path !![0, 0, 0; 0, 0, 1; 0, 0, 0] σ 1 0) atTop (𝓝 0) := by
  constructor
  · have h := tendsto_velocityKernel_atTop_of_max !![0, 0, 0; 0, 0, 1; 0, 0, 0]
      (show 0 < path 1 2 by simp [path]) (by intro l _; fin_cases l <;> simp)
    have hm : ({l | 0 < path 1 l ∧ !![(0 : ℝ), 0, 0; 0, 0, 1; 0, 0, 0] 1 l =
        !![(0 : ℝ), 0, 0; 0, 0, 1; 0, 0, 0] 1 2} : Finset (Fin 3)) = {2} := by
      ext l
      fin_cases l <;> simp [path]
    rwa [hm, card_singleton, Nat.cast_one, inv_one] at h
  · exact tendsto_velocityKernel_atTop_of_lt _ (show 0 < path 1 0 by simp [path])
      (show 0 < path 1 2 by simp [path]) (by simp)

/-- The path is connected, so every transition matrix on it with `lam ∈ [0, 1]` is
irreducible. -/
example (x v : Fin 3 → Fin 2 → ℝ) (σ lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (transitionMatrix x v path σ lam).IsIrreducible := by
  refine ((transitionMatrix_isIrreducible_iff_connected_and_closed_classes x v path_nonneg
    path_isSymm path_neighbour σ hlam₀ hlam₁).1).2 ?_
  have h01 : (SimpleGraph.fromRel fun i j : Fin 3 => 0 < path i j).Reachable 0 1 :=
    SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by simp [path])⟩
  have h12 : (SimpleGraph.fromRel fun i j : Fin 3 => 0 < path i j).Reachable 1 2 :=
    SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by simp [path])⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun w => ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl _
  · exact h01
  · exact h01.trans h12

/-! ## Two disjoint edges `0 - 1` and `2 - 3` -/

/-- The adjacency matrix of the two disjoint edges `0 - 1` and `2 - 3`. -/
private noncomputable def twoEdges : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

private theorem twoEdges_nonneg : ∀ i j, 0 ≤ twoEdges i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [twoEdges]

private theorem twoEdges_isSymm : twoEdges.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoEdges]

private theorem twoEdges_neighbour : ∀ i, ∃ j, 0 < twoEdges i j := by
  intro i
  fin_cases i
  · exact ⟨1, by simp [twoEdges]⟩
  · exact ⟨0, by simp [twoEdges]⟩
  · exact ⟨3, by simp [twoEdges]⟩
  · exact ⟨2, by simp [twoEdges]⟩

/-- No walk leaves the edge `0 - 1`. -/
private theorem not_reachable_zero_two :
    ¬ (SimpleGraph.fromRel fun i j : Fin 4 => 0 < twoEdges i j).Reachable 0 2 := by
  intro h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ b, Relation.ReflTransGen
      (SimpleGraph.fromRel fun i j : Fin 4 => 0 < twoEdges i j).Adj 0 b → b.val < 2 := by
    intro b hb
    induction hb with
    | refl => decide
    | @tail b c _ hbc ih =>
      obtain ⟨-, hbc | hbc⟩ := hbc <;>
        fin_cases b <;> fin_cases c <;> simp_all [twoEdges]
  exact absurd (key 2 h) (by decide)

/-- On the two disjoint edges the chain is reducible: the graph is not connected. -/
example (x v : Fin 4 → Fin 2 → ℝ) (σ lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    ¬ (transitionMatrix x v twoEdges σ lam).IsIrreducible := by
  rw [(transitionMatrix_isIrreducible_iff_connected_and_closed_classes x v twoEdges_nonneg
    twoEdges_isSymm twoEdges_neighbour σ hlam₀ hlam₁).1]
  exact fun h => not_reachable_zero_two (h.preconnected 0 2)

/-- The component `{0, 1}` is a closed class: no power of the transition matrix leads from `0`
to `2`. -/
example (x v : Fin 4 → Fin 2 → ℝ) (σ lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (k : ℕ) :
    (transitionMatrix x v twoEdges σ lam ^ k) 0 2 = 0 := by
  have hclosed := ((transitionMatrix_isIrreducible_iff_connected_and_closed_classes x v
    twoEdges_nonneg twoEdges_isSymm twoEdges_neighbour σ hlam₀ hlam₁).2
    ((SimpleGraph.fromRel fun i j : Fin 4 => 0 < twoEdges i j).connectedComponentMk 0) 0
    rfl).2 2
  have hnonneg : 0 ≤ (transitionMatrix x v twoEdges σ lam ^ k) 0 2 :=
    pow_apply_nonneg (transitionMatrix_nonneg x v twoEdges_nonneg σ hlam₀ hlam₁) k 0 2
  refine le_antisymm (not_lt.1 fun hpos => ?_) hnonneg
  have h2 := hclosed ⟨k, hpos⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at h2
  exact not_reachable_zero_two h2.symm

/-! ## A cell without neighbours -/

/-- With no edges the rows are zero, so the matrix is not row-stochastic: every cell needs a
neighbour. -/
example (x v : Fin 2 → Fin 2 → ℝ) (σ lam : ℝ) :
    transitionMatrix x v (0 : Matrix (Fin 2) (Fin 2) ℝ) σ lam ∉ rowStochastic ℝ (Fin 2) := by
  intro h
  have hrow := (mem_rowStochastic_iff_sum.1 h).2 0
  simp [transitionMatrix_apply, velocityKernel_apply, similarityKernel_apply] at hrow

end DomainsTest.Biology.Transcriptomics.VelocityTransitionMatrix
