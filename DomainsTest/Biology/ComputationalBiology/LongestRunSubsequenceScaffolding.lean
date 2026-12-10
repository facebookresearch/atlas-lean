/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.LongestRunSubsequenceScaffolding

/-!
# Tests for contig-bin scaffolds

In the example of Dondi and Sikora (CPM 2021, §2), bin positions distinguish the seven retained
matches from the three discarded bins. The shorter examples separate the two kernel tests from
the strict residual bound and check maximality on the selected sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.LongestRunSubsequenceScaffolding

open Cslib.Bioinformatics.LongestRunSubsequence
open Domains.Biology.ComputationalBiology.LongestRunSubsequenceScaffolding

private abbrev paperMap : ContigBinMap Char := ⟨100, 10, fun i => exampleString[i.val]'(i.isLt)⟩
private def kept : List (Fin paperMap.binCount) := [0, 2, 4, 5, 6, 7, 9]

example : paperMap.runOrder kept = ['a', 'b'] := by decide

example : paperMap.IsOptimal kept := by
  apply (paperMap.isOptimal_iff_longest kept).mpr
  exact ⟨by decide, exampleString_longestRunSubseq.1⟩

example : (kept.map paperMap.bestMatch).count 'a' = 4 ∧ paperMap.binSequence.count 'a' = 5 ∧
    (kept.map paperMap.bestMatch).count 'b' = 3 ∧ paperMap.binSequence.count 'b' = 4 ∧
    'c' ∉ kept.map paperMap.bestMatch ∧ 'c' ∈ paperMap.binSequence := by decide

private abbrev scattered : ContigBinMap Bool := ⟨50, 3, fun i => i.val == 1⟩

example : scattered.IsScaffold [0, 2] := by
  rw [scattered.isScaffold_iff_nodup_runOrder]
  decide

example : IsRunAt ([0, 2].map scattered.bestMatch) false 0 2 ∧
    ¬ IsRunAt ([0, 2].map scattered.bestMatch) false 0 1 := by decide

example : ¬ scattered.IsScaffold [0, 1, 2] ∧ ¬ scattered.IsScaffold [2, 0] ∧
    ¬ scattered.IsScaffold [0, 0] := by
  simp only [ContigBinMap.isScaffold_iff_nodup_runOrder]
  decide

example : scattered.CanRetain 2 ∧ ¬ scattered.CanRetain 3 := by
  constructor
  · exact (scattered.canRetain_natCast_iff 2).mpr (by decide)
  · exact fun h => (by decide : ¬ HasRunSubseqOfLength scattered.binSequence 3)
      ((scattered.canRetain_natCast_iff 3).mp h)

example : ¬ scattered.CanRetain (-1) := by
  rintro ⟨bins, _, h⟩
  omega

private def monochrome : ContigBinMap Bool := ⟨25, 3, fun _ => false⟩
private def distinctRefs : ContigBinMap (Fin 3) := ⟨25, 3, id⟩

example : monochrome.CanRetain 3 :=
  (monochrome.kernel_cases 3).1 (.inl ⟨false, by decide, by decide⟩)

example : distinctRefs.CanRetain 3 := (distinctRefs.kernel_cases 3).1 (.inr (by decide))

example : scattered.binCount < 3 ^ 2 := (scattered.kernel_cases 3).2 (by decide)

example : let p := lrsKernel scattered.binSequence 3
    ¬ HasRunSubseqOfLength p.1 p.2 ∧ p.1.length = 3 ∧ p.2 = 3 := by decide

example : ¬ scattered.IsOptimal [0] :=
  scattered.not_isOptimal_of_insertable_match [] [] 0 2 (by decide) (by decide)

private def emptyMap : ContigBinMap Bool := ⟨1, 0, Fin.elim0⟩

example : emptyMap.CanRetain 0 ∧ ¬ emptyMap.CanRetain 1 := by
  exact ⟨(emptyMap.canRetain_natCast_iff 0).mpr (by decide), fun h =>
    (by decide : ¬ HasRunSubseqOfLength emptyMap.binSequence 1)
      ((emptyMap.canRetain_natCast_iff 1).mp h)⟩

example : (scattered.kernelTest 3).ret = false ∧ (scattered.kernelTest 3).time = 12 := by decide

example : (distinctRefs.kernelTest 3).ret = true ∧ (monochrome.kernelTest 3).ret = true := by decide

example : scattered.testOrders 1 = true := by decide +kernel

example : scattered.testOrders 3 = false := by
  cases h : scattered.testOrders 3 with
  | false => rfl
  | true =>
    exact False.elim ((by decide : ¬ HasRunSubseqOfLength scattered.binSequence 3)
      ((scattered.canRetain_natCast_iff 3).mp ((scattered.testOrders_eq_true_iff 3).mp h)))

example : scattered.testOrders 2 = true :=
  (scattered.testOrders_eq_true_iff 2).mpr ⟨[0, 2], ⟨by decide, by decide⟩, by decide⟩

example : let s := scattered.binSequence
    let work := s.dedup.permutations.map fun order =>
      (Cslib.Algorithms.Lean.longestCommonSubsequence s
        (order.flatMap (List.replicate scattered.binCount))).time
    work.sum ≤ 54 := scattered.orderSearch_transition_bound

end DomainsTest.Biology.ComputationalBiology.LongestRunSubsequenceScaffolding
