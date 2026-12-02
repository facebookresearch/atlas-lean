/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.InterleavedBreakpoints
import Mathlib.Tactic.FinCases

/-!
# Breakpoint cluster examples

The joins `[1,5]`, `[3,8]`, `[6,10]` form a chain of size three and span `[1,10]`. On adding
`[2,4]` and `[20,25]`, the first cluster grows to four but its span does not grow. The distant
join forms a singleton. Closed intervals touching at one endpoint need not interleave.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.InterleavedBreakpoints

private def chain : Fin 3 → BreakpointInterval ℕ
  | 0 => ⟨1, 5, by decide⟩
  | 1 => ⟨3, 8, by decide⟩
  | 2 => ⟨6, 10, by decide⟩

private def chromosome : Fin 5 → BreakpointInterval ℕ
  | 0 => chain 0
  | 1 => chain 1
  | 2 => chain 2
  | 3 => ⟨2, 4, by decide⟩
  | 4 => ⟨20, 25, by decide⟩

private abbrev C := (interleavingGraph chain).connectedComponentMk 0
private abbrev D := (interleavingGraph chromosome).connectedComponentMk 0

private theorem chainSupport : C.supp = Set.univ := by
  have h₁ : (interleavingGraph chain).Adj 0 1 := by decide
  have h₂ : (interleavingGraph chain).Adj 1 2 := by decide
  apply Set.eq_univ_of_forall
  intro i
  fin_cases i
  · rfl
  · exact SimpleGraph.ConnectedComponent.sound h₁.reachable.symm
  · exact SimpleGraph.ConnectedComponent.sound (h₁.reachable.trans h₂.reachable).symm

example : ¬ (interleavingGraph chain).Adj 0 2 := by decide

example : clusterSize C = 3 := by rw [clusterSize, chainSupport, Set.ncard_univ, Nat.card_fin]

example : maxClusterSize chain = 3 := by
  obtain ⟨M, hm⟩ := exists_largest_cluster chain
  obtain ⟨v, hv⟩ := M.nonempty_supp
  have hv' : v ∈ C.supp := chainSupport ▸ Set.mem_univ v
  rw [← hm, SimpleGraph.ConnectedComponent.eq_of_common_vertex hv hv', clusterSize, chainSupport,
    Set.ncard_univ, Nat.card_fin]

example : clusterRegion C = Set.Icc 1 10 := by
  apply clusterRegion_eq_Icc C (l := 0) (r := 2)
  · rfl
  · rw [chainSupport]; trivial
  · intro i _; fin_cases i <;> decide
  · intro i _; fin_cases i <;> decide

example : Nested (chromosome 3) (chromosome 0) := Or.inr ⟨by decide, by decide⟩

example : ¬ (interleavingGraph chromosome).Adj 3 0 := by decide
example : (interleavingGraph chromosome).Adj 3 1 := by decide

private theorem far_isolated : (interleavingGraph chromosome).IsIsolated 4 := by
  intro j
  fin_cases j <;> decide

example : clusterSize ((interleavingGraph chromosome).connectedComponentMk 4) = 1 :=
  clusterSize_of_isolated far_isolated

private theorem extendedSupport : D.supp = {0, 1, 2, 3} := by
  have h₁ : (interleavingGraph chromosome).Adj 0 1 := by decide
  have h₂ : (interleavingGraph chromosome).Adj 1 2 := by decide
  have h₃ : (interleavingGraph chromosome).Adj 3 1 := by decide
  ext i
  fin_cases i
  · exact iff_of_true rfl (by decide)
  · exact iff_of_true (SimpleGraph.ConnectedComponent.sound h₁.reachable.symm) (by decide)
  · exact iff_of_true (SimpleGraph.ConnectedComponent.sound (h₁.reachable.trans h₂.reachable).symm)
      (by decide)
  · exact iff_of_true (SimpleGraph.ConnectedComponent.sound (h₃.reachable.trans h₁.reachable.symm))
      (by decide)
  · refine iff_of_false (fun h => ?_) (by decide)
    have hr := SimpleGraph.ConnectedComponent.exact h
    obtain ⟨v, hv⟩ := (interleavingGraph chromosome).mem_support.mp
      (SimpleGraph.mem_support_of_reachable (by decide : (4 : Fin 5) ≠ 0) hr)
    exact far_isolated v hv

example : clusterSize D = 4 := by simp [clusterSize, extendedSupport, Set.ncard_insert_of_notMem]

example : clusterRegion D = Set.Icc 1 10 := by
  apply clusterRegion_eq_Icc D (l := 0) (r := 2)
  · rfl
  · rw [extendedSupport]; decide
  · intro i _; fin_cases i <;> decide
  · intro i hi; rw [extendedSupport] at hi
    fin_cases i <;> first | decide | exact False.elim ((by decide : (4 : Fin 5) ∉ _) hi)

-- An example of interleaving from the roadmap; the endpoint pattern does not identify a mechanism.
example : Interleaved (⟨10, 20, by decide⟩ : BreakpointInterval ℕ) ⟨15, 25, by decide⟩ := by decide

example : let u : BreakpointInterval ℕ := ⟨1, 3, by decide⟩
          let v : BreakpointInterval ℕ := ⟨3, 5, by decide⟩
          ¬ DisjointIntervals u v ∧ ¬ Nested u v ∧ ¬ Interleaved u v := by
  simp [DisjointIntervals, Nested, Interleaved]

example : maxClusterSize (fun i : Fin 0 => i.elim0 : Fin 0 → BreakpointInterval ℕ) = 0 := by
  classical
  simp [maxClusterSize]

-- These two variants form singleton components in the unpadded graph.
private def nearby : Bool → BreakpointInterval ℕ
  | false => ⟨10, 20, by decide⟩
  | true => ⟨22, 30, by decide⟩

private theorem nearby_singletons (i : Bool) :
    clusterSize ((interleavingGraph nearby).connectedComponentMk i) = 1 := by
  apply clusterSize_of_isolated
  intro j
  cases i <;> cases j <;> decide

-- Padding the same input by one base at both ends makes the closed intervals meet at 21.
private theorem padded_meet_at_21 :
    21 ∈ Set.Icc ((nearby false).left - 1) ((nearby false).right + 1) ∩
      Set.Icc ((nearby true).left - 1) ((nearby true).right + 1) := by decide

-- Stretching a chromosome need not hit every target coordinate, but preserves connectivity.
private theorem double_strictMono : StrictMono (fun x : ℕ => 2 * x) :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)

example : (interleavingGraph (fun i => (chain i).map _ double_strictMono)).connectedComponentMk 0 =
    (interleavingGraph (fun i => (chain i).map _ double_strictMono)).connectedComponentMk 2 := by
  apply (sameCluster_map_iff chain _ double_strictMono 0 2).mpr
  exact Eq.symm (show 2 ∈ C.supp from chainSupport ▸ Set.mem_univ 2)

end Domains.Biology.CancerGenomics.InterleavedBreakpoints
