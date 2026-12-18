/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks.Membership

/-!
# Tests for JOB-SHOP SCHEDULING (`m = 2`, `n_j ≤ 3`) membership in NP

Exercises exact statement matching, positive instances (an empty job list, a three-task job,
zero-length tasks, noncanonical natural-number encodings), a negative instance (two zero-length
three-task jobs that cannot fit on processor `1`), and the bounded-certificate verifier promised
by `twoProcessorJobShopThreeTasks_mem_NP` on these instances and on the malformed bit string
`[true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorJobShopThreeTasks.Membership

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode delimit)
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
  (JobShopSchedulingInstance JobShopSchedulingFeasible)

/-- Exact statement check. -/
example : twoProcessorJobShopThreeTasksDec ∈ Cslib.Complexity.NP :=
  twoProcessorJobShopThreeTasks_mem_NP

/-- Three-task alternating unit job with deadline `3` is accepted. -/
private theorem threeTask_yes :
    twoProcessorJobShopThreeTasksDec
      (bitEncode ((2, [[(1, 1), (1, 2), (1, 1)]], 3) : JobShopSchedulingInstance)) = true := by
  classical
  have hw : WellFormed (2, [[(1, 1), (1, 2), (1, 1)]], 3) := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.WellFormed; decide
  have hf : JobShopSchedulingFeasible (2, [[(1, 1), (1, 2), (1, 1)]], 3) :=
    ⟨fun t => t.2.1, by decide, by decide, by decide, by decide⟩
  simp [twoProcessorJobShopThreeTasksDec, bitDecode_bitEncode, hw, hf]

/-- Zero-length three-task job `[(0, 1), (0, 2), (0, 1)]` with deadline `1` is feasible via
start times `0, 0, 1` (the two tasks on processor `1` still receive distinct start times). -/
private theorem zeroLen_yes :
    twoProcessorJobShopThreeTasksDec
      (bitEncode ((2, [[(0, 1), (0, 2), (0, 1)]], 1) : JobShopSchedulingInstance)) = true := by
  classical
  have hw : WellFormed (2, [[(0, 1), (0, 2), (0, 1)]], 1) := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.WellFormed; decide
  have hf : JobShopSchedulingFeasible (2, [[(0, 1), (0, 2), (0, 1)]], 1) :=
    ⟨fun t => if t.2.1 = 2 then 1 else 0, by decide, by decide, by decide, by decide⟩
  simp [twoProcessorJobShopThreeTasksDec, bitDecode_bitEncode, hw, hf]

/-- Two zero-length three-task jobs `[(0, 1), (0, 2), (0, 1)]` have four tasks on processor `1`,
so no injective schedule fits in `{0, 1, 2}` (deadline `2`). -/
private theorem zeroLen_pigeonhole_no :
    twoProcessorJobShopThreeTasksDec
      (bitEncode ((2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) :
        JobShopSchedulingInstance)) = false := by
  classical
  have hnf : ¬ JobShopSchedulingFeasible
      (2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) := by
    rintro ⟨σ, hinj, -, hprec, hdead⟩
    let t00 : MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.Task
        (2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let t01 : MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.Task
        (2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
    let t02 : MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.Task
        (2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) := ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
    let t10 : MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.Task
        (2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    let t11 : MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.Task
        (2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
    let t12 : MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.Task
        (2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) := ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩
    have h0a := hprec ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
    have h0b := hprec ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ rfl
    have h0d := hdead ⟨0, by decide⟩ ⟨2, by decide⟩ rfl
    have h1a := hprec ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
    have h1b := hprec ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ rfl
    have h1d := hdead ⟨1, by decide⟩ ⟨2, by decide⟩ rfl
    have hne01 : σ t00 ≠ σ t02 := fun h => absurd (hinj t00 t02 rfl h) (by decide)
    have hne02 : σ t00 ≠ σ t10 := fun h => absurd (hinj t00 t10 rfl h) (by decide)
    have hne03 : σ t00 ≠ σ t12 := fun h => absurd (hinj t00 t12 rfl h) (by decide)
    have hne12 : σ t02 ≠ σ t10 := fun h => absurd (hinj t02 t10 rfl h) (by decide)
    have hne13 : σ t02 ≠ σ t12 := fun h => absurd (hinj t02 t12 rfl h) (by decide)
    have hne23 : σ t10 ≠ σ t12 := fun h => absurd (hinj t10 t12 rfl h) (by decide)
    change σ t00 + 0 ≤ σ t01 at h0a
    change σ t01 + 0 ≤ σ t02 at h0b
    change σ t02 + 0 ≤ 2 at h0d
    change σ t10 + 0 ≤ σ t11 at h1a
    change σ t11 + 0 ≤ σ t12 at h1b
    change σ t12 + 0 ≤ 2 at h1d
    omega
  simp [twoProcessorJobShopThreeTasksDec, bitDecode_bitEncode, hnf]

/-- Empty job list with `m = 2` and `D = 1` is accepted. -/
private theorem emptyJobs_yes :
    twoProcessorJobShopThreeTasksDec
      (bitEncode ((2, [], 1) : JobShopSchedulingInstance)) = true := by
  classical
  have hw : WellFormed (2, [], 1) := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.WellFormed; decide
  have hf : JobShopSchedulingFeasible (2, [], 1) :=
    ⟨fun t => Fin.elim0 t.1, fun t => Fin.elim0 t.1, fun t => Fin.elim0 t.1,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  simp [twoProcessorJobShopThreeTasksDec, bitDecode_bitEncode, hw, hf]

/-- Noncanonical binary encoding of `m = 2` (`[false]`) and `D = 4` (`[false, false]`) is
accepted on a feasible instance. -/
private def xNoncanonical : List Bool :=
  delimit [false] ++ delimit (bitEncode ([[(1, 1), (1, 2), (1, 1)]] : List (List (ℕ × ℕ)))) ++
    [false, false]

private theorem noncanonical_yes : twoProcessorJobShopThreeTasksDec xNoncanonical = true := by
  classical
  have hd : bitDecode (α := JobShopSchedulingInstance) xNoncanonical =
      some (2, [[(1, 1), (1, 2), (1, 1)]], 4) := rfl
  have hw : WellFormed (2, [[(1, 1), (1, 2), (1, 1)]], 4) := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.JobShopScheduling.WellFormed; decide
  have hf : JobShopSchedulingFeasible (2, [[(1, 1), (1, 2), (1, 1)]], 4) :=
    ⟨fun t => t.2.1, by decide, by decide, by decide, by decide⟩
  simp [twoProcessorJobShopThreeTasksDec, hd, hw, hf]

/-- The NP verifier accepts bounded witnesses for positive instances (canonical, zero-length, and
noncanonical) and rejects every bounded witness for negative and malformed instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((2, [[(1, 1), (1, 2), (1, 1)]], 3) : JobShopSchedulingInstance)).length ∧
      R (bitEncode ((2, [[(1, 1), (1, 2), (1, 1)]], 3) : JobShopSchedulingInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((2, [[(0, 1), (0, 2), (0, 1)]], 1) : JobShopSchedulingInstance)).length ∧
      R (bitEncode ((2, [[(0, 1), (0, 2), (0, 1)]], 1) : JobShopSchedulingInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((2, [], 1) : JobShopSchedulingInstance)).length ∧
      R (bitEncode ((2, [], 1) : JobShopSchedulingInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval xNoncanonical.length ∧
      R (xNoncanonical, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval
      (bitEncode ((2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) :
        JobShopSchedulingInstance)).length →
      R (bitEncode ((2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) :
        JobShopSchedulingInstance), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := twoProcessorJobShopThreeTasks_mem_NP
  refine ⟨p, R, hR, (h _).mp threeTask_yes, (h _).mp zeroLen_yes, (h _).mp emptyJobs_yes,
    (h _).mp noncanonical_yes, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode ((2, [[(0, 1), (0, 2), (0, 1)], [(0, 1), (0, 2), (0, 1)]], 2) :
        JobShopSchedulingInstance), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [zeroLen_pigeonhole_no] at ha
      cases ha
  · cases hr : R ([true], w) with
    | false => rfl
    | true =>
      have ha := (h [true]).mpr ⟨w, hw, hr⟩
      have hd : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
      simp [twoProcessorJobShopThreeTasksDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.TwoProcessorJobShopThreeTasks.Membership
