/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLatenessDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule
  IsMPTFlowShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MultiprocessorTaskFlowShopTreeLatenessInstance) :
    multiprocessorTaskFlowShopTreeLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskFlowShopTreeLatenessFeasible i := by
  simp [multiprocessorTaskFlowShopTreeLatenessDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MultiprocessorTaskFlowShopTreeLatenessInstance

/-- Arcs that all go from a smaller to a larger job form no cycle. -/
private theorem acyclic_of_increasing {n : ℕ} (A : List (ℕ × ℕ)) (h : ∀ a ∈ A, a.1 < a.2)
    (j : Fin n) : ¬ Relation.TransGen (Prec A) j j := by
  intro hc
  have key : ∀ a b : Fin n, Relation.TransGen (Prec A) a b → (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- Without arcs there is no immediate predecessor, so the order is a tree order. -/
private theorem tree_nil (n : ℕ) : IsTreePrecedence n [] :=
  Or.inl fun j a b h => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 h.1
    simp [Prec] at hc

/-- If no arc ends where an arc starts, every arc is an immediate step. -/
private theorem imm_of_arc (A : List (ℕ × ℕ)) (hA : ∀ p ∈ A, ∀ q ∈ A, p.2 ≠ q.1) {n : ℕ}
    (a b : Fin n) (h : Prec A a b) : ImmediatePredecessor A a b :=
  ⟨.single h, fun c ⟨h1, h2⟩ => by
    obtain ⟨x, -, hx⟩ := Relation.TransGen.tail'_iff.1 h1
    obtain ⟨y, hy, -⟩ := Relation.TransGen.head'_iff.1 h2
    exact hA _ hx _ hy rfl⟩

/-- The arcs `0 → 2`, `1 → 2`, `0 → 3`: job `0` has two immediate successors and job `2` two
immediate predecessors, so the order is neither an in-forest nor an out-forest. -/
private theorem not_tree : ¬ IsTreePrecedence 4 [(0, 2), (1, 2), (0, 3)] := by
  have hA : ∀ p ∈ ([(0, 2), (1, 2), (0, 3)] : List (ℕ × ℕ)), ∀ q ∈ ([(0, 2), (1, 2), (0, 3)] :
      List (ℕ × ℕ)), p.2 ≠ q.1 := by decide
  rintro (h | h)
  · exact absurd (h 0 2 3 (imm_of_arc _ hA _ _ (by simp [Prec]))
      (imm_of_arc _ hA _ _ (by simp [Prec]))) (by decide)
  · exact absurd (h 2 0 1 (imm_of_arc _ hA _ _ (by simp [Prec]))
      (imm_of_arc _ hA _ _ (by simp [Prec]))) (by decide)

/-- A job completes no earlier than one unit after any of its operations starts. -/
private theorem le_completion {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
  Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)

/-- Due dates and the bound are integers given as `(positive part, negative part)` pairs. -/
example : dueDate ((1, [[0]], [([1], (0, 3))], [], (0, 1)) : Inst) ⟨0, by decide⟩ = -3 ∧
    bound ((1, [[0]], [([1], (0, 3))], [], (0, 1)) : Inst) = -1 := ⟨rfl, rfl⟩

/-- One unit job on machine `0`, due at `d`, with no arcs and bound `K`. -/
private abbrev one (d K : ℕ × ℕ) : Inst := (1, [[0]], [([1], d)], [], K)

/-- The one-job instance is well formed. -/
private theorem one_wellFormed (d K : ℕ × ℕ) : WellFormed (one d K) :=
  ⟨by simp, by unfold StagesWellFormed; dsimp only; decide, by dsimp only; decide,
    by unfold UnitJobs; simp, ⟨by simp, acyclic_of_increasing _ (by simp)⟩, tree_nil _⟩

/-- The job completes at its due date `1`: lateness `0`, accepted with `K = 0`. -/
example : multiprocessorTaskFlowShopTreeLatenessDec (bitEncode (one (1, 0) (0, 0))) = true := by
  have hf : MultiprocessorTaskFlowShopTreeLatenessFeasible (one (1, 0) (0, 0)) :=
    ⟨fun _ _ => 0,
      by
      refine ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩, by unfold Prec completionTime; decide⟩
      fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
      exact absurd rfl hne,
      by unfold completionTime dueDate bound; decide⟩
  simp [multiprocessorTaskFlowShopTreeLatenessDec, bitDecode_bitEncode, one_wellFormed, hf]

/-- A negative bound is met when the due date is late enough: lateness `1 - 2 = -1 ≤ -1`. -/
example : MultiprocessorTaskFlowShopTreeLatenessFeasible (one (2, 0) (0, 1)) :=
  ⟨fun _ _ => 0,
    by
    refine ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩, by unfold Prec completionTime; decide⟩
    fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
    exact absurd rfl hne,
    by unfold completionTime dueDate bound; decide⟩

/-- Due at `0`, the job completes at `1` at the earliest: lateness `1 > 0`. -/
private theorem one_late :
    ¬ MultiprocessorTaskFlowShopTreeLatenessFeasible (one (0, 0) (0, 0)) := by
  rintro ⟨σ, -, h⟩
  have c := le_completion σ ⟨0, by decide⟩ ⟨0, by decide⟩
  have := h ⟨0, by decide⟩
  simp [dueDate, bound] at this c
  omega

/-- The decision problem rejects the well-formed instance due at `0` with `K = 0`. -/
example : WellFormed (one (0, 0) (0, 0)) ∧
    multiprocessorTaskFlowShopTreeLatenessDec (bitEncode (one (0, 0) (0, 0))) = false :=
  ⟨one_wellFormed _ _, by
    simp [multiprocessorTaskFlowShopTreeLatenessDec, bitDecode_bitEncode, one_late]⟩

/-- Four unit jobs on machine `0` with arcs `0 → 2`, `1 → 2`, `0 → 3`. -/
private abbrev fork : Inst :=
  (1, [[0]], [([1], (9, 0)), ([1], (9, 0)), ([1], (9, 0)), ([1], (9, 0))],
    [(0, 2), (1, 2), (0, 3)], (9, 0))

/-- The fork is schedulable at times `0, 1, 2, 3` and is acyclic, but its order is not a tree:
malformed. -/
example : MultiprocessorTaskFlowShopTreeLatenessFeasible fork ∧
    PrecWellFormed 4 [(0, 2), (1, 2), (0, 3)] ∧ ¬ WellFormed fork := by
  refine ⟨⟨![![0], ![1], ![2], ![3]],
    by
    refine ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩, fun i k h s => ?_⟩
    · fin_cases i <;> fin_cases s <;> fin_cases i' <;> fin_cases s' <;>
        first | exact absurd rfl hne | decide
    · fin_cases i <;> fin_cases k <;> fin_cases s <;> simp_all [Prec, completionTime],
    by unfold completionTime dueDate bound; decide⟩,
    ⟨by decide, acyclic_of_increasing _ (by decide)⟩, fun h => not_tree h.2.2.2.2.2⟩

/-- At least one job is required. -/
example : ¬ WellFormed ((1, [[0]], [], [], (0, 0)) : Inst) := fun h => h.1 rfl

/-- A stage with no machine is malformed. -/
example : ¬ WellFormed ((1, [[]], [([1], (1, 0))], [], (0, 0)) : Inst) := fun h =>
  absurd h.2.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskFlowShopTreeLatenessDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [multiprocessorTaskFlowShopTreeLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness
