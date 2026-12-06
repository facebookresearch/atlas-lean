/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespanDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan

open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (Prec completionTime)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeOpenShopMakespan (MultipurposeOpenShopMakespanInstance)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeOpenShopTwoMachinesChainsMakespanInstance) :
    multipurposeOpenShopTwoMachinesChainsMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeOpenShopTwoMachinesChainsMakespanFeasible i := by
  simp [multipurposeOpenShopTwoMachinesChainsMakespanDec, bitDecode_bitEncode]

/-- Two unit intervals with no common point start at different times. -/
private theorem unit_ne {x y : ℕ} (h : Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1))) :
    x ≠ y := fun e =>
  Finset.disjoint_left.mp h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- Arcs that all go from a smaller to a larger job form no cycle. -/
private theorem acyclic_of_increasing (chains : List (ℕ × ℕ)) (h : ∀ a ∈ chains, a.1 < a.2)
    (i : ℕ) : ¬ Relation.TransGen (fun i j => (i, j) ∈ chains) i i := by
  intro hc
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ chains) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- Two machines, one stage that may use either, two unit jobs, the chain `0 → 1`, and the
bound `K`. -/
private abbrev chained (m K : ℕ) : MultipurposeOpenShopTwoMachinesChainsMakespanInstance :=
  ((m, [[0, 1]], [[1], [1]], K), [(0, 1)])

/-- Every processing time of `chained m K` is `1`. -/
private theorem chained_p (m K : ℕ) :
    processingTime (chained m K).1 = fun _ _ => 1 := by
  funext j s
  obtain ⟨j, hj⟩ := j
  obtain ⟨s, hs⟩ := s
  dsimp only [chained, processingTime] at *
  simp at hj hs
  subst hs
  interval_cases j <;> rfl

/-- `chained 2 K` is well formed. -/
private theorem chained_wellFormed (K : ℕ) : WellFormed (chained 2 K) := by
  refine ⟨?_, rfl, ⟨?_, ?_, ?_, ?_, acyclic_of_increasing _ (by simp)⟩⟩ <;>
    dsimp only [chained, MultipurposeOpenShopMakespan.WellFormed,
      MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed] <;> decide

/-- Job `0` at `0` and job `1` at `1`, after it: makespan `2`. -/
private theorem chained_two_feasible :
    MultipurposeOpenShopTwoMachinesChainsMakespanFeasible (chained 2 2) := by
  refine ⟨fun j _ => j, fun _ _ => 0, ?_, ?_, ?_⟩ <;> rw [chained_p]
  · unfold IsMPMOpenShopSchedule; decide
  · unfold completionTime Prec; decide
  · unfold completionTime; decide

/-- Job `1` waits for job `0`, so it completes at `2` or later. -/
private theorem chained_one_infeasible :
    ¬ MultipurposeOpenShopTwoMachinesChainsMakespanFeasible (chained 2 1) := by
  rintro ⟨σ, a, -, hprec, hK⟩
  rw [chained_p] at hprec hK
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have c1 : σ 1 0 + 1 ≤ completionTime (fun _ _ => 1) σ 1 :=
    Finset.le_sup (f := fun s => σ 1 s + 1) (Finset.mem_univ 0)
  have hp : completionTime (fun _ _ => 1) σ 0 ≤ σ 1 0 := hprec 0 1 (by simp [Prec]) 0
  have k1 : completionTime (fun _ _ => 1) σ 1 ≤ 1 := hK 1
  omega

/-- The decision problem accepts the encoding of `chained 2 2`. -/
example :
    multipurposeOpenShopTwoMachinesChainsMakespanDec (bitEncode (chained 2 2)) = true := by
  simp [multipurposeOpenShopTwoMachinesChainsMakespanDec, bitDecode_bitEncode,
    chained_wellFormed, chained_two_feasible]

/-- It rejects the encoding of the well-formed instance `chained 2 1`. -/
example : WellFormed (chained 2 1) ∧
    multipurposeOpenShopTwoMachinesChainsMakespanDec (bitEncode (chained 2 1)) = false :=
  ⟨chained_wellFormed 1, by
    simp [multipurposeOpenShopTwoMachinesChainsMakespanDec, bitDecode_bitEncode,
      chained_one_infeasible]⟩

/-- Without the chain both jobs run at once on the two machines: makespan `1`. -/
example : MultipurposeOpenShopTwoMachinesChainsMakespanFeasible
    ((2, [[0, 1]], [[1], [1]], 1), []) := by
  refine ⟨fun _ _ => 0, fun j _ => Fin.cast rfl j, ?_, ?_, ?_⟩
  · unfold IsMPMOpenShopSchedule processingTime; decide
  · intro j k h; simp [Prec] at h
  · unfold completionTime processingTime; decide

/-- Malformed: three machines. The feasibility predicate alone accepts the instance. -/
example : MultipurposeOpenShopTwoMachinesChainsMakespanFeasible (chained 3 2) ∧
    ¬ WellFormed (chained 3 2) := by
  refine ⟨⟨fun j _ => j, fun _ _ => 0, ?_, ?_, ?_⟩, fun h => absurd h.2.1 (by decide)⟩ <;>
    rw [chained_p]
  · unfold IsMPMOpenShopSchedule; decide
  · unfold completionTime Prec; decide
  · unfold completionTime; decide

/-- Malformed: the chain `0 → 1 → 0` is a cycle. -/
example : ¬ WellFormed ((2, [[0, 1]], [[1], [1]], 2), [(0, 1), (1, 0)]) :=
  fun h => h.2.2.2.2.2.2 0 (Relation.TransGen.tail (b := 1) (.single (by simp)) (by simp))

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeOpenShopTwoMachinesChainsMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeOpenShopTwoMachinesChainsMakespanInstance) [true] =
      none := rfl
  simp [multipurposeOpenShopTwoMachinesChainsMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan
