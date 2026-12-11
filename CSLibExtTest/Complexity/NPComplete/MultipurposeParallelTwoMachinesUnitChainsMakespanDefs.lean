/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeParallelTwoMachinesUnitChainsMakespanInstance) :
    multipurposeParallelTwoMachinesUnitChainsMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible i := by
  simp [multipurposeParallelTwoMachinesUnitChainsMakespanDec, bitDecode_bitEncode]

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

/-- The chain condition holds with no pairs. -/
private theorem isChains_nil (J : MPMJobShopInstance) : IsChains (J, []) :=
  ⟨fun _ a _ h _ => absurd h.1 (not_transGen_nil _ a), fun _ a _ h _ =>
    absurd h.1 (not_transGen_nil a _)⟩

/-- Two machines, two unit jobs eligible on machines `e₀` and `e₁`, no pairs, and the bound
`K`. -/
private abbrev two (e₀ e₁ K : ℕ) : MultipurposeParallelTwoMachinesUnitChainsMakespanInstance :=
  ((2, [[(1, [e₀])], [(1, [e₁])]], K), [])

/-- `two e₀ e₁ K` is well formed for machines `1` and `2`. -/
private theorem two_wellFormed (e₀ e₁ K : ℕ) (h₀ : e₀ = 1 ∨ e₀ = 2) (h₁ : e₁ = 1 ∨ e₁ = 2) :
    WellFormed (two e₀ e₁ K) := by
  refine ⟨?_, ?_, precWellFormed_nil 2, isChains_nil _⟩
  · refine ⟨rfl, by simp, by simp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro job (rfl | rfl) o ho M hM <;> simp at ho <;> subst ho <;> simp at hM <;> subst hM <;>
      omega
  · simp

/-- On machines `1` and `2` both jobs run at `0`: makespan `1`. -/
private theorem parallel_feasible :
    MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible (two 1 2 1) :=
  ⟨fun t => t.1 + 1, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩

/-- The operation of job `0` in `two 1 1 1`. -/
private abbrev op0 : Operation (two 1 1 1).1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- The operation of job `1` in `two 1 1 1`. -/
private abbrev op1 : Operation (two 1 1 1).1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-- Both jobs need machine `1` and the bound `1` leaves room for one. -/
private theorem shared_infeasible :
    ¬ MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible (two 1 1 1) := by
  rintro ⟨a, σ, ⟨ha, hd, -⟩, -, hK⟩
  have hl : ∀ t, opLength (two 1 1 1).1 t = 1 := by unfold opLength; decide
  have a0 : a op0 = 1 := by simpa [MultiPurposeJobShopThreeJobs.eligible] using ha op0
  have a1 : a op1 = 1 := by simpa [MultiPurposeJobShopThreeJobs.eligible] using ha op1
  have h := hd op0 op1 (by decide) (a0.trans a1.symm) (by rw [hl]; decide) (by rw [hl]; decide)
  have k0 := hK op0
  have k1 := hK op1
  rw [hl, hl] at h
  rw [hl] at k0 k1
  change _ ≤ 1 at k0 k1
  omega

/-- The decision problem accepts the encoding of `two 1 2 1`. -/
example : multipurposeParallelTwoMachinesUnitChainsMakespanDec (bitEncode (two 1 2 1)) = true := by
  simp [multipurposeParallelTwoMachinesUnitChainsMakespanDec, bitDecode_bitEncode,
    two_wellFormed 1 2 1 (by decide) (by decide),
    parallel_feasible]

/-- It rejects the encoding of the well-formed instance `two 1 1 1`. -/
example : WellFormed (two 1 1 1) ∧
    multipurposeParallelTwoMachinesUnitChainsMakespanDec (bitEncode (two 1 1 1)) = false :=
  ⟨two_wellFormed 1 1 1 (by decide) (by decide), by
    simp [multipurposeParallelTwoMachinesUnitChainsMakespanDec, bitDecode_bitEncode,
      shared_infeasible]⟩

/-- When every pair starts at job `0` and ends elsewhere, a path of pairs is a single pair. -/
private theorem transGen_star {n : ℕ} (A : List (ℕ × ℕ)) (hA : ∀ p ∈ A, p.1 = 0 ∧ p.2 ≠ 0)
    {x y : Fin n} (h : Relation.TransGen (UnitFlowShopPrecedenceMakespan.Prec A) x y) :
    ((x : ℕ), (y : ℕ)) ∈ A := by
  induction h with
  | single h => exact h
  | tail _ hbc ih => exact absurd (hA _ hbc).1 (hA _ ih).2

/-- Three unit jobs on two machines with the given pairs. -/
private abbrev three (prs : List (ℕ × ℕ)) :
    MultipurposeParallelTwoMachinesUnitChainsMakespanInstance :=
  ((2, [[(1, [1])], [(1, [1])], [(1, [1])]], 3), prs)

/-- `IsChains` asks every job for at most one immediate successor and one immediate
predecessor: job `0` with the two successors `1` and `2` is rejected, the chain `0 → 1` is
accepted. -/
example : ¬ IsChains (three [(0, 1), (0, 2)]) ∧ IsChains (three [(0, 1)]) := by
  have hA : ∀ p ∈ ([(0, 1), (0, 2)] : List (ℕ × ℕ)), p.1 = 0 ∧ p.2 ≠ 0 := by decide
  have hA1 : ∀ p ∈ ([(0, 1)] : List (ℕ × ℕ)), p.1 = 0 ∧ p.2 ≠ 0 := by decide
  refine ⟨fun h => ?_, ⟨fun j a b ha hb => ?_, fun j a b ha hb => ?_⟩⟩
  · have ip : ∀ k : Fin (three [(0, 1), (0, 2)]).1.2.1.length,
        ((0 : ℕ), (k : ℕ)) ∈ ([(0, 1), (0, 2)] : List (ℕ × ℕ)) →
          ImmediatePredecessor [(0, 1), (0, 2)] ⟨0, by decide⟩ k := fun k hk =>
      ⟨.single hk, fun c ⟨h1, h2⟩ =>
        (hA _ (transGen_star _ hA h1)).2 (hA _ (transGen_star _ hA h2)).1⟩
    exact absurd (h.1 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (ip _ (by decide))
      (ip _ (by decide))) (by decide)
  · have e1 := transGen_star _ hA1 ha.1
    have e2 := transGen_star _ hA1 hb.1
    simp at e1 e2
    exact Fin.ext (by omega)
  · have e1 := transGen_star _ hA1 ha.1
    have e2 := transGen_star _ hA1 hb.1
    simp at e1 e2
    exact Fin.ext (by omega)

/-- Malformed: a job of length `2`. The feasibility predicate alone accepts the instance. -/
example : MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible ((2, [[(2, [1])]], 2), []) ∧
    ¬ WellFormed (((2, [[(2, [1])]], 2), []) :
        MultipurposeParallelTwoMachinesUnitChainsMakespanInstance) := by
  refine ⟨⟨fun _ => 1, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩, fun h => absurd h.2.1 (by decide)⟩

/-- Malformed: machine `3` of two. -/
example : ¬ WellFormed (two 1 3 1) := fun h => absurd h.1 (by unfold MPMWellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelTwoMachinesUnitChainsMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelTwoMachinesUnitChainsMakespanInstance) [true] =
      none := rfl
  simp [multipurposeParallelTwoMachinesUnitChainsMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan
