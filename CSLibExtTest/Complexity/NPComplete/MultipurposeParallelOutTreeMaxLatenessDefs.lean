/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeParallelOutTreeMaxLatenessInstance) :
    multipurposeParallelOutTreeMaxLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelOutTreeMaxLatenessFeasible i := by
  simp [multipurposeParallelOutTreeMaxLatenessDec, bitDecode_bitEncode]

/-- No pairs give no precedence cycle. -/
private theorem precWellFormed_nil (n : ℕ) : UnitFlowShopPrecedenceMakespan.PrecWellFormed n [] :=
  ⟨by simp, fun j h => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    simp [UnitFlowShopPrecedenceMakespan.Prec] at hc⟩

/-- No pairs give no path of pairs. -/
private theorem not_transGen_nil {n : ℕ} (x y : Fin n) :
    ¬ Relation.TransGen (UnitFlowShopPrecedenceMakespan.Prec []) x y := fun h => by
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
  simp [UnitFlowShopPrecedenceMakespan.Prec] at hc

/-- One machine `1`, one unit job, no pairs, the due dates `ds` and the lateness bound
`L = L⁺ - L⁻` as the pair `(L⁺, L⁻)`. -/
private abbrev one (K : ℕ) (ds : List ℕ) (L : ℕ × ℕ) :
    MultipurposeParallelOutTreeMaxLatenessInstance :=
  ((1, [[(1, [1])]], K), [], ds, L)

/-- `one 0 [d] L` is well formed. -/
private theorem one_wellFormed (d : ℕ) (L : ℕ × ℕ) : WellFormed (one 0 [d] L) := by
  refine ⟨?_, List.cons_ne_nil _ _, ?_, rfl, rfl, precWellFormed_nil 1,
    fun _ a _ h _ => absurd h.1 (not_transGen_nil a _)⟩
  · dsimp only [one, MPMWellFormed]; decide
  · dsimp only [one]; decide

/-- The job runs on machine `1` at time `0`. -/
private theorem one_feasible (K : ℕ) (ds : List ℕ) (L : ℕ × ℕ)
    (h : 1 + L.2 ≤ ds.getD 0 0 + L.1) :
        MultipurposeParallelOutTreeMaxLatenessFeasible (one K ds L) := by
  refine ⟨fun _ => 1, fun _ => 0, ⟨fun t => ?_, fun t t' hne => ?_, fun j k k' hk => ?_⟩,
    fun t t' hp => by simp [Prec] at hp, fun t => ?_⟩
  · obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := t
    dsimp only [one] at hj; simp at hj; subst hj
    dsimp only [one] at hk; simp at hk; subst hk
    simp [MultiPurposeJobShopThreeJobs.eligible]
  · obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := t
    obtain ⟨⟨j', hj'⟩, ⟨k', hk'⟩⟩ := t'
    dsimp only [one] at hj hj'
    simp at hj hj'
    subst hj hj'
    simp at hk hk'
    subst hk hk'
    exact absurd rfl hne
  · obtain ⟨k, hk'⟩ := k
    obtain ⟨k', hk''⟩ := k'
    obtain ⟨j, hj⟩ := j
    dsimp only [one] at hj; simp at hj; subst hj
    simp at hk' hk'' hk
    omega
  · obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := t
    dsimp only [one] at hj; simp at hj; subst hj
    dsimp only [one] at hk; simp at hk; subst hk
    simpa [opLength] using h

/-- With due date `0` the job, completing at `1`, is late by `1 > 0`. -/
private theorem due_zero_infeasible :
    ¬ MultipurposeParallelOutTreeMaxLatenessFeasible (one 0 [0] (0, 0)) := by
  rintro ⟨a, σ, -, -, hK⟩
  have := hK ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  simp [opLength] at this

/-- The decision problem accepts the encoding of `one 0 [1] (0, 0)`. -/
example : multipurposeParallelOutTreeMaxLatenessDec (bitEncode (one 0 [1] (0, 0))) = true := by
  simp [multipurposeParallelOutTreeMaxLatenessDec, bitDecode_bitEncode, one_wellFormed,
    one_feasible 0 [1] (0, 0) (by decide)]

/-- It rejects the encoding of the well-formed instance `one 0 [0] (0, 0)`. -/
example : WellFormed (one 0 [0] (0, 0)) ∧
    multipurposeParallelOutTreeMaxLatenessDec (bitEncode (one 0 [0] (0, 0))) = false :=
  ⟨one_wellFormed _ _, by
    simp [multipurposeParallelOutTreeMaxLatenessDec, bitDecode_bitEncode, due_zero_infeasible]⟩

/-- Convention: the bound `(1, 0)` allows lateness `1`. -/
example : MultipurposeParallelOutTreeMaxLatenessFeasible (one 0 [0] (1, 0)) :=
  one_feasible _ _ _ (by decide)

/-- Malformed: the makespan field `1`, which `WellFormed` requires to be `0`. The feasibility
predicate does not read it and accepts the instance. -/
example : MultipurposeParallelOutTreeMaxLatenessFeasible (one 1 [1] (0, 0)) ∧
    ¬ WellFormed (one 1 [1] (0, 0)) :=
  ⟨one_feasible _ _ _ (by decide), fun h => absurd h.2.2.2.1 (by decide)⟩

/-- Malformed: no due dates, and machine `0` (machines are numbered from `1`). -/
example : ¬ WellFormed (one 0 [] (0, 0)) ∧
    ¬ WellFormed (((1, [[(1, [0])]], 0), [], [1], (0, 0)) :
      MultipurposeParallelOutTreeMaxLatenessInstance) :=
  ⟨fun h => absurd h.2.2.2.2.1 (by decide), fun h => absurd h.1 (by unfold MPMWellFormed; decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelOutTreeMaxLatenessDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelOutTreeMaxLatenessInstance) [true] = none := rfl
  simp [multipurposeParallelOutTreeMaxLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness
