/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceTables
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.NormNum

/-! Tests for tree sequence tables: a haploid population of two over two generations with one
crossover per birth, as in the source's Algorithm W without simplification (two founders and four
births, one of them with the same parent on both sides of its crossover), recorded forwards in time
and so valid, whose parent graphs change at a crossover position and whose forest has two roots; a
mutation recorded after the last birth; a conversion of forward clock times to times ago; and tables
that break each validity condition, with a node of two parents or a directed cycle. -/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.TreeSequenceTables

open Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceTables
open Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceTables.Tables

/-! ### Two generations of crossovers -/

-- Two founders, nodes `0` and `1`, born at time `2`, on the genome `[0, 1)`.
noncomputable def founders : Tables Char where
  seqLength := 1
  nodes := [2, 2]
  edges := []
  sites := []
  mutations := []
  edge_interval := by simp
  edge_node := by simp
  site_position := by simp
  mutation_row := by simp

-- Node `2`, born at time `1`, inherits `[0, 1/2)` from node `0` and `[1/2, 1)` from node `1`.
noncomputable def gen1a : Tables Char :=
  founders.addCrossover 1 (1 / 2) 0 1 (by simp [founders]) (by simp [founders])
    (by norm_num [founders])

-- Node `3`, born at time `1`, inherits `[0, 1/4)` from node `1` and `[1/4, 1)` from node `0`.
noncomputable def gen1 : Tables Char :=
  gen1a.addCrossover 1 (1 / 4) 1 0 (by simp [gen1a, addCrossover, addGenome, founders])
    (by simp [gen1a, addCrossover, addGenome, founders])
    (by norm_num [gen1a, addCrossover, addGenome, founders])

-- Node `4`, born at time `0`, inherits `[0, 3/4)` from node `2` and `[3/4, 1)` from node `3`.
noncomputable def gen2a : Tables Char :=
  gen1.addCrossover 0 (3 / 4) 2 3 (by simp [gen1, gen1a, addCrossover, addGenome, founders])
    (by simp [gen1, gen1a, addCrossover, addGenome, founders])
    (by norm_num [gen1, gen1a, addCrossover, addGenome, founders])

-- Node `5`, born at time `0`, inherits both `[0, 1/2)` and `[1/2, 1)` from node `3`.
noncomputable def gen2 : Tables Char :=
  gen2a.addCrossover 0 (1 / 2) 3 3
    (by simp [gen2a, gen1, gen1a, addCrossover, addGenome, founders])
    (by simp [gen2a, gen1, gen1a, addCrossover, addGenome, founders])
    (by norm_num [gen2a, gen1, gen1a, addCrossover, addGenome, founders])

theorem nodes_gen2 : gen2.nodes = [2, 2, 1, 1, 0, 0] := by
  simp [gen2, gen2a, gen1, gen1a, addCrossover, addGenome, founders]

theorem edges_gen2 : gen2.edges =
    [⟨0, 1 / 2, 0, 2⟩, ⟨1 / 2, 1, 1, 2⟩, ⟨0, 1 / 4, 1, 3⟩, ⟨1 / 4, 1, 0, 3⟩, ⟨0, 3 / 4, 2, 4⟩,
      ⟨3 / 4, 1, 3, 4⟩, ⟨0, 1 / 2, 3, 5⟩, ⟨1 / 2, 1, 3, 5⟩] := by
  simp [gen2, gen2a, gen1, gen1a, addCrossover, addGenome, founders]

theorem seqLength_gen2 : gen2.seqLength = 1 := by
  simp [gen2, gen2a, gen1, gen1a, addCrossover, addGenome, founders]

-- Each birth comes after both of its parents, so the tables are recorded forwards in time.
theorem isRecorded_gen2 : gen2.IsRecorded :=
  ((((IsRecorded.founders (T := founders) rfl).addCrossover
      (by norm_num [Tables.time, founders]) (by norm_num [Tables.time, founders])).addCrossover
      (t := 1) (x := 1 / 4) (a := 1) (b := 0)
      (by norm_num [Tables.time, addCrossover, addGenome, founders])
      (by norm_num [Tables.time, addCrossover, addGenome, founders])).addCrossover
      (t := 0) (x := 3 / 4) (a := 2) (b := 3)
      (by norm_num [Tables.time, gen1a, addCrossover, addGenome, founders])
      (by norm_num [Tables.time, gen1a, addCrossover, addGenome, founders])).addCrossover
    (t := 0) (x := 1 / 2) (a := 3) (b := 3)
    (by norm_num [Tables.time, gen1, gen1a, addCrossover, addGenome, founders])
    (by norm_num [Tables.time, gen1, gen1a, addCrossover, addGenome, founders])

theorem isValid_gen2 : gen2.IsValid :=
  isRecorded_gen2.isValid

-- The hypotheses of the main theorem hold: the tables are valid and `3/10 ∈ [0, L)`.
example : (3 / 10 : ℝ) ∈ Set.Ico 0 gen2.seqLength := by
  rw [seqLength_gen2]
  norm_num

-- At `3/10`, node `4`'s parent is `2`, whose parent is `0`; node `5`'s parent is `3`, whose parent
-- is `0`.
example : (gen2.graphAt (3 / 10)).Adj 2 4 ∧ (gen2.graphAt (3 / 10)).Adj 0 2 ∧
    (gen2.graphAt (3 / 10)).Adj 3 5 ∧ (gen2.graphAt (3 / 10)).Adj 0 3 := by
  simp only [graphAt_adj, edges_gen2]
  norm_num

-- At `3/10` node `2` has no other parent, as the main theorem says.
example : ∀ q, (gen2.graphAt (3 / 10)).Adj q 2 → q = 0 := fun _ hq =>
  ((valid_tables_define_forests.1 gen2 isValid_gen2).1 (3 / 10)
    (by rw [seqLength_gen2]; norm_num)).1 hq (by simp only [graphAt_adj, edges_gen2]; norm_num)

-- Following parents from node `4` at `3/10` strictly increases the birth time: `0 < 1 < 2`.
example : gen2.time 4 < gen2.time 2 ∧ gen2.time 2 < gen2.time 0 := by
  simp only [Tables.time, nodes_gen2]
  norm_num

-- The forest at `3/10` has two roots: the founders `0` and `1` have no parent there, and node `1`
-- has no child there either, while node `0` has one. So it is not a single tree.
example : (∀ p, ¬ (gen2.graphAt (3 / 10)).Adj p 0) ∧ (∀ p, ¬ (gen2.graphAt (3 / 10)).Adj p 1) ∧
    (∀ c, ¬ (gen2.graphAt (3 / 10)).Adj 1 c) := by
  simp only [graphAt_adj, edges_gen2]
  norm_num

-- The parent graph changes at the endpoint `1/2`: node `2`'s parent is `0` before it and `1`
-- after it.
example : gen2.graphAt (3 / 10) ≠ gen2.graphAt (6 / 10) := by
  intro h
  have h₁ : (gen2.graphAt (6 / 10)).Adj 1 2 := by
    simp only [graphAt_adj, edges_gen2]
    norm_num
  rw [← h] at h₁
  revert h₁
  simp only [graphAt_adj, edges_gen2]
  norm_num

-- No edge endpoint lies in `(1/2, 7/10]`, so the parent graphs at `1/2` and `7/10` are equal.
example : gen2.graphAt (1 / 2) = gen2.graphAt (7 / 10) :=
  gen2.graphAt_eq_of_forall_notMem_Ioc (by norm_num) (by simp only [edges_gen2]; norm_num)

/-! ### Mutations -/

-- A site at `1/2` with ancestral state `A`, and a mutation to `T` first carried by node `4`,
-- recorded after the last birth.
noncomputable def gen2Mutated : Tables Char :=
  gen2.addMutations [⟨1 / 2, 'A'⟩] [⟨0, 4, 'T'⟩]
    (by rw [seqLength_gen2]; norm_num)
    (by simp [nodes_gen2])

example : gen2Mutated.IsRecorded :=
  isRecorded_gen2.mutations _ _ _ _

example : gen2Mutated.IsValid :=
  (isValid_congr rfl rfl).2 isValid_gen2

example : gen2Mutated.mutations = [⟨0, 4, 'T'⟩] := by
  simp [gen2Mutated, addMutations, gen2, gen2a, gen1, gen1a, addCrossover, addGenome, founders]

/-! ### Converting forward clock times to times ago -/

-- Birth times as forward clock times: the founders `0` and `1` at time `0`, and node `2`, which
-- inherits `[0, 1/2)` from node `0` and `[1/2, 1)` from node `1`, at time `1`.
noncomputable def clockTables : Tables Char where
  seqLength := 1
  nodes := [0, 0, 1]
  edges := [⟨0, 1 / 2, 0, 2⟩, ⟨1 / 2, 1, 1, 2⟩]
  sites := []
  mutations := []
  edge_interval := by norm_num
  edge_node := by norm_num
  site_position := by simp
  mutation_row := by simp

-- Read as times ago the clock times break condition (1); converted to times ago `2 - c` they are
-- valid.
example : ¬ clockTables.IsValid ∧ (clockTables.mapTimes (2 - ·)).IsValid := by
  refine ⟨fun h => ?_, (isValid_mapTimes_iff fun a b hab => by simpa using hab).2 ⟨?_, fun c => ?_⟩⟩
  · have := h.1 ⟨0, 1 / 2, 0, 2⟩ (by simp [clockTables])
    norm_num [Tables.time, clockTables] at this
  · simp [Tables.time, clockTables]
  · rcases eq_or_ne c 2 with rfl | hc
    · simp only [clockTables, List.filter_cons, List.filter_nil]
      norm_num
    · simp [clockTables, Ne.symm hc]

/-! ### Each validity condition is needed -/

-- A newborn born at the founders' time `2`, as the source's steps W1 and W2 give the first
-- generation of offspring: condition (1) fails.
example : ¬ (founders.addCrossover 2 (1 / 2) 0 1 (by simp [founders]) (by simp [founders])
    (by norm_num [founders])).IsValid := by
  intro h
  have := h.1 ⟨0, 1 / 2, 0, 2⟩ (by simp [addCrossover, addGenome, founders])
  norm_num [Tables.time, addCrossover, addGenome, founders] at this

-- A child inheriting the overlapping segments `[0, 1/2)` from node `0` and `[1/4, 1)` from
-- node `1`.
noncomputable def overlapping : Tables Char :=
  founders.addGenome 1 [⟨0, 1 / 2, 0, 2⟩, ⟨1 / 4, 1, 1, 2⟩] (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num [founders])

-- Condition (1) holds but condition (2) fails, and at `3/10` node `2` has two parents.
example : (∀ e ∈ overlapping.edges, overlapping.time e.child < overlapping.time e.parent) ∧
    ¬ overlapping.IsValid ∧
    (overlapping.graphAt (3 / 10)).Adj 0 2 ∧ (overlapping.graphAt (3 / 10)).Adj 1 2 := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · simp [overlapping, addGenome, founders, Tables.time]
  · have h₂ := h.2 2
    simp only [overlapping, addGenome, founders, List.nil_append, List.filter_cons,
      List.filter_nil] at h₂
    norm_num at h₂
  · simp only [graphAt_adj, overlapping, addGenome, founders]
    norm_num

-- Two nodes, each the parent of the other on `[0, 1)`: condition (2) holds, condition (1) fails,
-- and the parent graph at `1/2` has a directed cycle.
noncomputable def cyclic : Tables Char where
  seqLength := 1
  nodes := [0, 1]
  edges := [⟨0, 1, 0, 1⟩, ⟨0, 1, 1, 0⟩]
  sites := []
  mutations := []
  edge_interval := by norm_num
  edge_node := by norm_num
  site_position := by simp
  mutation_row := by simp

example : ¬ cyclic.IsValid ∧ ¬ (cyclic.graphAt (1 / 2)).IsAcyclic := by
  have h₀₁ : (cyclic.graphAt (1 / 2)).Adj 0 1 := by
    simp only [graphAt_adj, cyclic]
    norm_num
  have h₁₀ : (cyclic.graphAt (1 / 2)).Adj 1 0 := by
    simp only [graphAt_adj, cyclic]
    norm_num
  refine ⟨fun h => ?_, fun h => h 0 (.tail (.single h₀₁) h₁₀)⟩
  have := h.1 ⟨0, 1, 0, 1⟩ (by simp [cyclic])
  norm_num [Tables.time, cyclic] at this

end DomainsTest.Biology.PopulationGenetics.Coalescent.TreeSequenceTables
