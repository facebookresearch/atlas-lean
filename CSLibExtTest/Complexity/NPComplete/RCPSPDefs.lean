/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RCPSPDefs
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.RCPSP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RCPSPInstance) :
    rcpspDec (bitEncode i) = true ↔ WellFormed i ∧ RCPSPFeasible i := by
  simp [rcpspDec, bitDecode_bitEncode]

/-- If every job running at time `t` lies in `S`, no duplicate-free list of running jobs demands
more than `S` does; so the capacity holds at `t` when `S` demands at most `C`. -/
private theorem cap_ok (i : RCPSPInstance) (start : List ℕ) (t : ℕ) (S : List ℕ)
    (hS : ∀ j < i.1.length, start.getD j 0 ≤ t → t < start.getD j 0 + (i.1.getD j (0, 0)).1 →
      j ∈ S)
    (hsum : (S.map fun j => (i.1.getD j (0, 0)).2).sum ≤ i.2.2.1) :
    ¬ ∃ active : List ℕ, active.Nodup ∧
      (∀ j ∈ active, j < i.1.length ∧ start.getD j 0 ≤ t ∧
        t < start.getD j 0 + (i.1.getD j (0, 0)).1) ∧
      i.2.2.1 < (active.map fun j => (i.1.getD j (0, 0)).2).sum := by
  rintro ⟨active, hnd, hact, hgt⟩
  obtain ⟨l, hp, hs⟩ := List.subperm_of_subset hnd fun j hj =>
    hS j (hact j hj).1 (hact j hj).2.1 (hact j hj).2.2
  have h1 := (hp.map fun j => (i.1.getD j (0, 0)).2).sum_eq
  have h2 := (hs.map fun j => (i.1.getD j (0, 0)).2).sum_le_sum fun _ _ => Nat.zero_le _
  omega

/-- Two jobs of duration `1` and demand `1`, job `0` before job `1`, capacity `1`, deadline `2`. -/
private abbrev yes : RCPSPInstance := ([(1, 1), (1, 1)], [(0, 1)], 1, 2)

/-- The same jobs and precedence with capacity `2` and deadline `1`. -/
private abbrev late : RCPSPInstance := ([(1, 1), (1, 1)], [(0, 1)], 2, 1)

/-- The same jobs without precedence, capacity `1`, deadline `1`. -/
private abbrev crowded : RCPSPInstance := ([(1, 1), (1, 1)], [], 1, 1)

/-- The precedence pair names two distinct jobs, and `0, 1` lists them in order. -/
private theorem yes_wellFormed : WellFormed yes := by
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact ⟨by decide, by decide, by decide, [0, 1], by decide, by decide⟩

/-- Start times `0` and `1`: one job runs at each time. -/
private theorem yes_feasible : RCPSPFeasible yes := by
  refine ⟨[0, 1], rfl, by decide, by decide, fun t ht => ?_⟩
  have ht' : t < 2 := ht
  interval_cases t
  · exact cap_ok _ _ _ [0] (by decide) (by decide)
  · exact cap_ok _ _ _ [1] (by decide) (by decide)

/-- The decision problem accepts `yes`. -/
example : rcpspDec (bitEncode yes) = true := by
  simp [rcpspDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- Job `1` starts after job `0` ends, at `1` or later, and so misses the deadline `1`. -/
private theorem late_infeasible : ¬ RCPSPFeasible late := by
  rintro ⟨start, -, hD, hprec, -⟩
  have h1 := hprec (0, 1) (by simp)
  have h2 := hD 1 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h1 h2
  change start.getD 0 0 + 1 ≤ start.getD 1 0 at h1
  change start.getD 1 0 + 1 ≤ 1 at h2
  omega

/-- It rejects the well-formed instance `late`. -/
example : WellFormed late ∧ rcpspDec (bitEncode late) = false := by
  refine ⟨?_, by simp [rcpspDec, bitDecode_bitEncode, late_infeasible]⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact ⟨by decide, by decide, by decide, [0, 1], by decide, by decide⟩

/-- With deadline `1` both jobs run at time `0`, and the list `[0, 1]` of active jobs demands
`2`, above the capacity `1`. -/
private theorem crowded_infeasible : ¬ RCPSPFeasible crowded := by
  rintro ⟨start, -, hD, -, hcap⟩
  have h0 := hD 0 (by decide)
  have h1 := hD 1 (by decide)
  change start.getD 0 0 + 1 ≤ 1 at h0
  change start.getD 1 0 + 1 ≤ 1 at h1
  refine hcap 0 (by decide) ⟨[0, 1], by decide, ?_, by decide⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact ⟨by decide, by omega, by change 0 < start.getD 0 0 + 1; omega⟩
  · exact ⟨by decide, by omega, by change 0 < start.getD 1 0 + 1; omega⟩

/-- It rejects the well-formed instance `crowded`: the capacity binds. -/
example : WellFormed crowded ∧ rcpspDec (bitEncode crowded) = false :=
  ⟨fun _ hp => absurd hp (by simp), by simp [rcpspDec, bitDecode_bitEncode, crowded_infeasible]⟩

/-- A job of duration `0` is never active, so its demand `5` above the capacity `1` does not
matter: the instance is accepted. -/
example : rcpspDec (bitEncode (([(0, 5)], [], 1, 1) : RCPSPInstance)) = true := by
  have hw : WellFormed (([(0, 5)], [], 1, 1) : RCPSPInstance) := fun _ hp => absurd hp (by simp)
  have hf : RCPSPFeasible (([(0, 5)], [], 1, 1) : RCPSPInstance) := by
    refine ⟨[0], rfl, by decide, by simp, fun t ht => ?_⟩
    have ht' : t < 1 := ht
    interval_cases t
    exact cap_ok _ _ _ [] (by decide) (by decide)
  simp [rcpspDec, bitDecode_bitEncode, hw, hf]

/-- A job required to precede itself is malformed; with duration `0` the pair is still met, so
the instance is feasible. -/
example : RCPSPFeasible (([(0, 1)], [(0, 0)], 1, 1) : RCPSPInstance) ∧
    ¬ WellFormed (([(0, 1)], [(0, 0)], 1, 1) : RCPSPInstance) := by
  refine ⟨⟨[0], rfl, by decide, by decide, fun t ht => ?_⟩, fun h => ?_⟩
  · have ht' : t < 1 := ht
    interval_cases t
    exact cap_ok _ _ _ [] (by decide) (by decide)
  · exact (h (0, 0) (by simp)).2.2.1 rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : rcpspDec [true] = false := by
  have h : bitDecode (α := RCPSPInstance) [true] = none := rfl
  simp [rcpspDec, h]

end MetaMathlibExt.Complexity.NPComplete.RCPSP
