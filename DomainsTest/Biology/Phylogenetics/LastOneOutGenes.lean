/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.LastOneOutGenes

/-!
# Tests for last-one-out gene distributions

A cherry with a stem of length `1` above leaf edges of lengths `1` and `2`: its edges, leaves and
labels, which loss times retain the gene where, the base case and the binary recursion at
`μ = 1`, the dynamic program's output and cost on it, and the binomial law for two genes. A node
with three leaf edges of length `1` below a stem of length `1`: the recursion for `φ` with three
subtrees. The star tree with two leaf edges of length `1`: its last-one-out probability, its
maximum `1/2` at `μ = log 2`, where a leaf edge keeps the gene with probability `1/2`, and at no
other positive loss rate, and the average `1/3` of its last-one-out probability under the uniform
prior on the loss probability of a leaf edge. The star trees with `N` leaf edges of length `1`:
the limit `e^{-1}` of their maxima, and the limits `0` of their averages under that prior and
under a loss rate uniform on `[0, 1]`. Every clause of `lastOneOut_gene_distribution`, each of its
parts included, is applied at concrete values that satisfy its hypotheses.
-/

@[expose] public section

open MeasureTheory Real Finset Cslib.Algorithms.Lean

namespace DomainsTest.Biology.Phylogenetics.LastOneOutGenes

open Domains.Biology.Phylogenetics.LastOneOutGenes
open Domains.Biology.Phylogenetics.LastOneOutGenes.PlantedTree

/-- The cherry: a stem of length `1` above leaf edges of lengths `1` and `2`. -/
noncomputable abbrev cherry : PlantedTree ℝ := node 1 2 ![leaf 1, leaf 2]

/-- The star tree with two leaf edges of length `1` below a stem of length `0`. -/
noncomputable abbrev star2 : PlantedTree ℝ := node 0 2 fun _ => leaf 1

/-- Three leaf edges of length `1` below a stem of length `1`. -/
noncomputable abbrev claw : PlantedTree ℝ := node 1 3 fun _ => leaf 1

-- The cherry has three edges and two leaves.
example : Fintype.card cherry.Edge = 3 := by decide
example : Fintype.card cherry.Leaf = 2 := by decide

-- Its stem and its leaf edges carry their lengths.
example : cherry.label (stemEdge 1 2 ![leaf 1, leaf 2]) = 1 := rfl
example : cherry.label (subEdge (a := (1 : ℝ)) (sub := ![leaf 1, leaf 2]) 1
    (default : (leaf (2 : ℝ)).Edge)) = 2 := rfl

-- Relabelling every subtree by its stem label gives the tree back.
example : cherry.subtreeMap stemLabel = cherry := by
  simp only [cherry, subtreeMap, stemLabel]
  congr 1
  funext i
  fin_cases i <;> rfl

-- All edges have positive length.
lemma cherry_label_pos : ∀ e, 0 < cherry.label e := by
  refine forall_edge_node.mpr ⟨one_pos, fun i e => ?_⟩
  fin_cases i
  · exact one_pos
  · exact two_pos

-- Retention under concrete loss times: with every loss time `3`, the gene reaches both
-- leaves; with the stem's loss time `1/2 < 1`, it reaches neither.
example : ∀ v, Retained cherry (fun _ => 3) v := by
  refine forall_leaf_node.mpr fun i v => (retained_subLeaf _ i v).mpr ⟨by norm_num, ?_⟩
  fin_cases i
  · exact (retained_leaf 1 _ v).mpr (by norm_num)
  · exact (retained_leaf 2 _ v).mpr (by norm_num)

example : ∀ v, ¬ Retained cherry
    (fun e => if e = stemEdge (1 : ℝ) 2 ![leaf 1, leaf 2] then 1 / 2 else 3) v := by
  refine forall_leaf_node.mpr fun i v h => ?_
  have := ((retained_subLeaf _ i v).mp h).1
  norm_num at this

-- The loss times form a probability measure for a positive loss rate.
example : IsProbabilityMeasure (lossTimes 1 cherry) := isProbabilityMeasure_lossTimes one_pos _

-- The base case at `μ = 1`: a leaf edge of length `2` keeps the gene with probability `e^{-2}`.
example : lastOneOutProb 1 (leaf 2) = exp (-2) := by
  rw [(lastOneOut_gene_distribution.2.2.1 (μ := 1) (ℓ := 2) one_pos two_pos).1, one_mul]

example : noLeafProb 1 (leaf 2) = 1 - exp (-2) := by
  rw [(lastOneOut_gene_distribution.2.2.1 (μ := 1) (ℓ := 2) one_pos two_pos).2, one_mul]

-- The recursion on the cherry at `μ = 1`, from the clauses of the stating theorem.
example : lastOneOutProb 1 cherry =
    exp (-1) * (exp (-1) * (1 - exp (-2)) + exp (-2) * (1 - exp (-1))) := by
  rw [lastOneOut_gene_distribution.2.1 (μ := 1) (ℓ := 1) (leaf 1) (leaf 2) one_pos one_pos
    (fun _ => one_pos) (fun _ => two_pos), lastOneOutProb_leaf one_pos zero_le_one,
    lastOneOutProb_leaf one_pos zero_le_two, noLeafProb_leaf one_pos zero_le_one,
    noLeafProb_leaf one_pos zero_le_two]
  norm_num

example : noLeafProb 1 cherry = (1 - exp (-1)) + exp (-1) * ((1 - exp (-1)) * (1 - exp (-2))) := by
  rw [(lastOneOut_gene_distribution.1 (μ := 1) (ℓ := 1) ![leaf 1, leaf 2] one_pos one_pos le_rfl
    fun i e => by fin_cases i; exacts [one_pos, two_pos]).2.1, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [noLeafProb_leaf one_pos zero_le_one, noLeafProb_leaf one_pos zero_le_two]
  norm_num

-- The recursion for `φ` with three subtrees, at `μ = 1`: each leaf edge keeps the gene with
-- probability `e^{-1}`, and loses it with probability `1 - e^{-1}`.
example : lastOneOutProb 1 claw = exp (-1) * (3 * exp (-1) * (1 - exp (-1)) ^ 2) := by
  rw [(lastOneOut_gene_distribution.1 (μ := 1) (ℓ := 1) (fun _ : Fin 3 => leaf 1) one_pos one_pos
    (by norm_num) fun _ _ => one_pos).2.2]
  simp only [(lastOneOut_gene_distribution.2.2.1 (μ := 1) (ℓ := 1) one_pos one_pos).1,
    (lastOneOut_gene_distribution.2.2.1 (μ := 1) (ℓ := 1) one_pos one_pos).2, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, nsmul_eq_mul]
  norm_num
  ring

-- The gene survives the stem of the cherry with probability `e^{-1}` at `μ = 1`.
example : (lossTimes 1 cherry).real {τ | 1 < τ (stemEdge (1 : ℝ) 2 ![leaf 1, leaf 2])} =
    exp (-1) := by
  rw [(lastOneOut_gene_distribution.1 (μ := 1) (ℓ := 1) ![leaf 1, leaf 2] one_pos one_pos le_rfl
    fun i e => by fin_cases i; exacts [one_pos, two_pos]).1, one_mul]

-- The dynamic program on the cherry: its root pair is `(φ, π)`, and it costs
-- `4 + 4` at the leaves, `2 · 4` for merging them and `7` at the root.
example :
    (lastOneOutDP 1 cherry).ret.stemLabel = (lastOneOutProb 1 cherry, noLeafProb 1 cherry) := by
  rw [(lastOneOut_gene_distribution.2.2.2.1 cherry one_pos cherry_label_pos).1,
    stemLabel_subtreeMap]

example : (lastOneOutDP 1 cherry).time = 23 := by
  simp [lastOneOutDP, runAll, time_mergeChildren, Fin.sum_univ_two]

example : (lastOneOutDP 1 cherry).time ≤ 11 * Fintype.card cherry.Edge :=
  (lastOneOut_gene_distribution.2.2.2.1 cherry one_pos cherry_label_pos).2

-- With two genes, exactly one is a last-one-out gene with probability `2 φ (1 - φ)`.
example : (Measure.pi fun _ : Fin 2 => lossTimes 1 cherry).real
    {τ | {g | ∃! v, Retained cherry (τ g) v}.ncard = 1} =
      2 * lastOneOutProb 1 cherry * (1 - lastOneOutProb 1 cherry) := by
  rw [lastOneOut_gene_distribution.2.2.2.2.1 cherry 2 1 one_pos cherry_label_pos]
  norm_num

-- The star tree with two leaf edges of length `1`: `φ = 2 x (1 - x)` with `x = e^{-μ}`, and the
-- maximum `1/2` at `μ = log 2`, where `x = 1/2`.
example : lastOneOutProb 1 star2 = 2 * exp (-1) * (1 - exp (-1)) := by
  rw [lastOneOut_gene_distribution.2.2.2.2.2.1 (μ := 1) (h := 1) 2 one_pos one_pos]
  norm_num

example : lastOneOutProb (Real.log 2) star2 = 1 / 2 := by
  have h := (lastOneOut_gene_distribution.2.2.2.2.2.2.1 (h := 1) (N := 2) one_pos le_rfl).2.2.1
  norm_num at h
  exact h

example (μ : ℝ) (hμ : 0 < μ) : lastOneOutProb μ star2 ≤ 1 / 2 := by
  have := (lastOneOut_gene_distribution.2.2.2.2.2.2.1 (h := 1) (N := 2) one_pos le_rfl).2.2.2.1 μ hμ
  norm_num at this
  exact this

-- The maximizing loss rate `log 2` is positive, a leaf edge keeps the gene with probability `1/2`
-- there, and no other positive loss rate gives `φ = 1/2`.
example : 0 < Real.log 2 := by
  have h := (lastOneOut_gene_distribution.2.2.2.2.2.2.1 (h := 1) (N := 2) one_pos le_rfl).1
  simp only [Nat.cast_ofNat, div_one] at h
  exact h

example : exp (-Real.log 2) = 1 / 2 := by
  have h := (lastOneOut_gene_distribution.2.2.2.2.2.2.1 (h := 1) (N := 2) one_pos le_rfl).2.1
  simp only [Nat.cast_ofNat, div_one, mul_one] at h
  exact h

example (μ : ℝ) (hμ : 0 < μ) (hφ : lastOneOutProb μ star2 = 1 / 2) : μ = Real.log 2 := by
  have h := (lastOneOut_gene_distribution.2.2.2.2.2.2.1 (h := 1) (N := 2) one_pos le_rfl).2.2.2.2
    μ hμ
  norm_num at h
  exact h hφ

-- Under the uniform prior on the loss probability of a leaf edge, the average of `φ` on the
-- star tree with two leaf edges is `1/3`.
example : ∫ y in (0 : ℝ)..1, lastOneOutProb (-Real.log (1 - y) / 1) star2 = 1 / 3 := by
  rw [(lastOneOut_gene_distribution.2.2.2.2.2.2.2.2.1 (h := 1) one_pos).1 2 one_le_two]
  norm_num

-- The limit of the maxima, the limit of the averages under the uniform prior, and the average
-- over a loss rate uniform on `[0, 1]`.
example : Filter.Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) ^ (N - 1)) Filter.atTop
    (nhds (exp (-1))) :=
  lastOneOut_gene_distribution.2.2.2.2.2.2.2.1

example : Filter.Tendsto (fun N : ℕ =>
    ∫ y in (0 : ℝ)..1, lastOneOutProb (-Real.log (1 - y) / 1) (node 0 N fun _ => leaf 1))
    Filter.atTop (nhds 0) :=
  (lastOneOut_gene_distribution.2.2.2.2.2.2.2.2.1 (h := 1) one_pos).2

example : Filter.Tendsto (fun N : ℕ =>
    (1 - 0 : ℝ)⁻¹ * ∫ μ in (0 : ℝ)..1, lastOneOutProb μ (node 0 N fun _ => leaf 1)) Filter.atTop
    (nhds 0) :=
  lastOneOut_gene_distribution.2.2.2.2.2.2.2.2.2 one_pos le_rfl one_pos

end DomainsTest.Biology.Phylogenetics.LastOneOutGenes
