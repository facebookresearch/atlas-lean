/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ForestDedicatedProcessorPrecedenceSchedulingDefs
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ForestDedicatedProcessorPrecedenceScheduling

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Task Prec running taskLength)
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingOpposingForests
  (ImmediatePredecessor)
open MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling
  (DedicatedProcessorsInstance DedicatedWellFormed DedicatedProcessorsFeasible processor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DedicatedProcessorsInstance) :
    forestDedicatedProcessorPrecedenceSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ DedicatedProcessorsFeasible i := by
  simp [forestDedicatedProcessorPrecedenceSchedulingDec, bitDecode_bitEncode]

/-- Without listed pairs there is no immediate predecessor, so the graph is a forest. -/
private theorem isForest_nil (l : List ℕ) (m D : ℕ) : IsForest (l, m, [], D) :=
  SimpleGraph.isAcyclic_bot.anti fun a b h => by
    simp [SimpleGraph.fromRel_adj, ImmediatePredecessor, Prec] at h

/-- Without listed pairs the empty relation is a strict order. -/
private theorem strictOrder_nil (l : List ℕ) (m D : ℕ) :
    IsStrictOrder (Task (l, m, [], D)) (Prec (l, m, [], D)) where
  irrefl a h := by simp [Prec] at h
  trans a b c h := by simp [Prec] at h

/-- One unit task on processor `0`, deadline `D`. -/
private abbrev single (D : ℕ) : DedicatedProcessorsInstance := (([1], 1, [], D), [0])

/-- The single task runs at time `0` and meets the deadline `1`: accepted. -/
example : forestDedicatedProcessorPrecedenceSchedulingDec (bitEncode (single 1)) = true := by
  have hw : WellFormed (single 1) :=
    ⟨⟨⟨by decide, by decide, by decide, strictOrder_nil _ _ _, by decide⟩, by decide, by decide⟩,
      isForest_nil _ _ _⟩
  have hf : DedicatedProcessorsFeasible (single 1) :=
    ⟨fun _ => 0, fun u => (Finset.card_filter_le _ _).trans (by simp), fun t => by
      simp [taskLength], fun t t' h => by simp [Prec] at h,
      fun t t' h _ => absurd (Fin.ext (by
        have h₁ := t.2; have h₂ := t'.2
        change (t : ℕ) < 1 at h₁; change (t' : ℕ) < 1 at h₂
        omega)) h⟩
  simp [forestDedicatedProcessorPrecedenceSchedulingDec, bitDecode_bitEncode, hw, hf]

/-- Two unit tasks on the same processor run one after the other, so they miss deadline `1`. -/
private theorem shared_infeasible : ¬ DedicatedProcessorsFeasible (([1, 1], 2, [], 1), [0, 0]) := by
  rintro ⟨σ, -, hD, -, hded⟩
  have h0 := hD ⟨0, by decide⟩
  have h1 := hD ⟨1, by decide⟩
  have h := hded ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by simp [processor])
  simp [taskLength] at h0 h1 h
  omega

/-- The decision problem rejects the well-formed instance of two tasks sharing a processor. -/
example : WellFormed ((([1, 1], 2, [], 1), [0, 0]) : DedicatedProcessorsInstance) ∧
    forestDedicatedProcessorPrecedenceSchedulingDec
      (bitEncode ((([1, 1], 2, [], 1), [0, 0]) : DedicatedProcessorsInstance)) = false :=
  ⟨⟨⟨⟨by decide, by decide, by decide, strictOrder_nil _ _ _, by decide⟩, by decide, by decide⟩,
      isForest_nil _ _ _⟩,
    by simp [forestDedicatedProcessorPrecedenceSchedulingDec, bitDecode_bitEncode,
      shared_infeasible]⟩

/-- The forest test reads only the listed pairs: `(0, 1)` and `(1, 0)` give one undirected edge,
which is acyclic, although the relation is not a strict order. -/
example : IsForest ([1, 1], 2, [(0, 1), (1, 0)], 2) ∧
    ¬ DedicatedWellFormed ((([1, 1], 2, [(0, 1), (1, 0)], 2), [0, 1]) :
      DedicatedProcessorsInstance) := by
  refine ⟨((SimpleGraph.isTree_pathGraph (n := 2)).2 (by decide)).2.anti fun a b h => ?_, ?_⟩
  · rw [SimpleGraph.fromRel_adj] at h
    rw [SimpleGraph.pathGraph_adj]
    fin_cases a <;> fin_cases b <;> simp_all
  · rintro ⟨⟨-, -, -, ho, -⟩, -⟩
    exact ho.irrefl ⟨0, by decide⟩ (ho.trans _ ⟨1, by decide⟩ _ (by simp [Prec])
      (by simp [Prec]))

/-- The diamond order `0 < 1, 2 < 3`. -/
private abbrev diamond : PrecedenceConstrainedSchedulingInstance :=
  ([1, 1, 1, 1], 2, [(0, 1), (0, 2), (1, 3), (2, 3), (0, 3)], 3)

/-- The diamond's pairs form a strict order. -/
private theorem diamond_strictOrder : IsStrictOrder (Task diamond) (Prec diamond) where
  irrefl a h := by fin_cases a <;> simp [Prec] at h
  trans a b c h₁ h₂ := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Prec]

/-- In the diamond each of `0 - 1`, `1 - 3`, `0 - 2`, `2 - 3` is an immediate step. -/
private theorem diamond_adj (a b : Task diamond)
    (h : (a, b) = (⟨0, by decide⟩, ⟨1, by decide⟩) ∨ (a, b) = (⟨1, by decide⟩, ⟨3, by decide⟩) ∨
      (a, b) = (⟨0, by decide⟩, ⟨2, by decide⟩) ∨ (a, b) = (⟨2, by decide⟩, ⟨3, by decide⟩)) :
    (SimpleGraph.fromRel (ImmediatePredecessor diamond)).Adj a b := by
  rcases h with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
    refine (SimpleGraph.fromRel_adj _ _ _).2
      ⟨by decide, Or.inl ⟨by simp [Prec], fun c hc => ?_⟩⟩ <;>
    fin_cases c <;> simp [Prec] at hc

/-- The Hasse diagram of the diamond is a 4-cycle: two different paths join `0` and `3`. -/
private theorem diamond_not_forest : ¬ IsForest diamond := by
  intro h
  let p : (SimpleGraph.fromRel (ImmediatePredecessor diamond)).Walk ⟨0, by decide⟩ ⟨3, by decide⟩ :=
    .cons (diamond_adj _ _ (Or.inl rfl)) (.cons (diamond_adj _ _ (Or.inr (Or.inl rfl))) .nil)
  let q : (SimpleGraph.fromRel (ImmediatePredecessor diamond)).Walk ⟨0, by decide⟩ ⟨3, by decide⟩ :=
    .cons (diamond_adj _ _ (Or.inr (Or.inr (Or.inl rfl))))
      (.cons (diamond_adj _ _ (Or.inr (Or.inr (Or.inr rfl)))) .nil)
  have hp : p.IsPath := by rw [SimpleGraph.Walk.isPath_def]; decide
  have hq : q.IsPath := by rw [SimpleGraph.Walk.isPath_def]; decide
  have := congrArg (fun r : (SimpleGraph.fromRel (ImmediatePredecessor diamond)).Path _ _ =>
    r.1.support) ((h.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)
  change p.support = q.support at this
  exact absurd this (by decide)

/-- The diamond on processors `0, 0, 1, 0` is scheduled at times `0, 1, 1, 2` within deadline `3`
and satisfies `DedicatedWellFormed`; it is rejected because its order is not a forest. -/
example : DedicatedWellFormed ((diamond, [0, 0, 1, 0]) : DedicatedProcessorsInstance) ∧
    DedicatedProcessorsFeasible ((diamond, [0, 0, 1, 0]) : DedicatedProcessorsInstance) ∧
    ¬ WellFormed ((diamond, [0, 0, 1, 0]) : DedicatedProcessorsInstance) := by
  refine ⟨⟨⟨by decide, by decide, by decide, diamond_strictOrder, by decide⟩, by decide,
    by decide⟩, ⟨![0, 1, 1, 2], fun u => ?_, fun t => ?_, fun t t' h => ?_, fun t t' h hp => ?_⟩,
    fun h => diamond_not_forest h.2⟩
  · by_cases hu : u ≤ 2
    · interval_cases u <;> decide
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
        (Nat.zero_le _)
      fin_cases t <;> simp [taskLength] <;> omega
  · fin_cases t <;> simp [taskLength]
  · fin_cases t <;> fin_cases t' <;> simp_all [Prec, taskLength]
  · fin_cases t <;> fin_cases t' <;> simp_all [processor, taskLength]

/-- One processor per task is required. -/
example : ¬ WellFormed ((([1], 1, [], 1), []) : DedicatedProcessorsInstance) := fun h =>
  absurd h.1.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : forestDedicatedProcessorPrecedenceSchedulingDec [true] = false := by
  have h : bitDecode (α := DedicatedProcessorsInstance) [true] = none := rfl
  simp [forestDedicatedProcessorPrecedenceSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.ForestDedicatedProcessorPrecedenceScheduling
