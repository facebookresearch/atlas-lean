/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.SetNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BalancedTwoIntervalGraphRecognitionInstance) :
    balancedTwoIntervalGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ BalancedTwoIntervalGraphRecognitionFeasible i := by
  simp [balancedTwoIntervalGraphRecognitionDec, bitDecode_bitEncode]

/-- Left ends shared by both vertices: intervals `[0, 1]` and `[3, 4]`. -/
private def lShared : Fin 2 → Fin 2 → ℝ := fun _ j => 3 * (j : ℕ)

/-- Right ends of the shared intervals. -/
private def rShared : Fin 2 → Fin 2 → ℝ := fun _ j => 3 * (j : ℕ) + 1

/-- Left ends of far-apart intervals: vertex `v` gets `[10 v, 10 v + 1]` and
`[10 v + 3, 10 v + 4]`. -/
private def lFar : Fin 2 → Fin 2 → ℝ := fun v j => 10 * (v : ℕ) + 3 * (j : ℕ)

/-- Right ends of the far-apart intervals. -/
private def rFar : Fin 2 → Fin 2 → ℝ := fun v j => 10 * (v : ℕ) + 3 * (j : ℕ) + 1

/-- Unit intervals at `a` and `a + 3` are ordered, disjoint and of equal length. -/
private theorem shape (l r : Fin 2 → Fin 2 → ℝ) (a : Fin 2 → ℝ)
    (hl : ∀ v j, l v j = a v + 3 * (j : ℕ)) (hr : ∀ v j, r v j = a v + 3 * (j : ℕ) + 1) :
    (∀ v j, l v j ≤ r v j) ∧
      (∀ v, Disjoint (Set.Icc (l v 0) (r v 0)) (Set.Icc (l v 1) (r v 1))) ∧
      ∀ v, r v 0 - l v 0 = r v 1 - l v 1 := by
  refine ⟨fun v j => by rw [hl, hr]; linarith, fun v => ?_, fun v => by simp [hl, hr]⟩
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  simp only [hl, hr, Set.mem_Icc] at hx hy
  norm_num at hx hy
  linarith [hx.2, hy.1]

/-- The single edge `0 — 1`: both vertices share their intervals. -/
private theorem edge_feasible :
    BalancedTwoIntervalGraphRecognitionFeasible (2, [(0, 1)]) := by
  obtain ⟨h1, h2, h3⟩ := shape lShared rShared (fun _ => 0) (fun v j => by simp [lShared])
    (fun v j => by simp [rShared])
  refine ⟨lShared, rShared, h1, h2, h3, fun u v huv => ?_⟩
  have hadj : (Graph (2, [(0, 1)])).Adj u v := by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine iff_of_true hadj ⟨0, ?_, ?_⟩ <;>
    exact Set.mem_iUnion.mpr ⟨0, by simp [lShared, rShared]⟩

/-- Without the edge the shared intervals are not a representation: they meet, though the
vertices are not adjacent. -/
example : ¬ IsBalancedTwoIntervalRepresentation (Graph (2, [])) lShared rShared := by
  rintro ⟨-, -, -, h⟩
  have := (h 0 1 (by decide)).2 ⟨0, Set.mem_iUnion.mpr ⟨0, by simp [lShared, rShared]⟩,
    Set.mem_iUnion.mpr ⟨0, by simp [lShared, rShared]⟩⟩
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this

/-- Two vertices without an edge get far-apart intervals. -/
example : BalancedTwoIntervalGraphRecognitionFeasible (2, []) := by
  obtain ⟨h1, h2, h3⟩ := shape lFar rFar (fun v => 10 * (v : ℕ)) (fun v j => rfl)
    (fun v j => rfl)
  refine ⟨lFar, rFar, h1, h2, h3, fun u v huv => ?_⟩
  refine iff_of_false (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) ?_
  rintro ⟨x, hu, hv⟩
  simp only [Set.mem_iUnion, Set.mem_Icc, lFar, rFar] at hu hv
  obtain ⟨j, hj⟩ := hu
  obtain ⟨k, hk⟩ := hv
  fin_cases u <;> fin_cases v <;> fin_cases j <;> fin_cases k <;> simp_all <;>
    norm_num at hj hk <;> linarith

/-- The two intervals of a vertex must have the same length: `[0, 1]` and `[3, 5]` fail. -/
example : ¬ IsBalancedTwoIntervalRepresentation (Graph (2, [(0, 1)])) (fun _ j => 3 * (j : ℕ))
    (fun _ j => if j = 0 then 1 else 5) := by
  rintro ⟨-, -, h, -⟩
  have := h 0
  norm_num at this

/-- The decision problem accepts the single edge. -/
example : balancedTwoIntervalGraphRecognitionDec (bitEncode ((2, [(0, 1)]) :
    BalancedTwoIntervalGraphRecognitionInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)]) : BalancedTwoIntervalGraphRecognitionInstance) := by
    unfold WellFormed; decide
  simp [balancedTwoIntervalGraphRecognitionDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Malformed but feasible: the edge listed twice gives the same graph, which the shared
intervals represent; the decision problem rejects it only through `WellFormed`. -/
example : BalancedTwoIntervalGraphRecognitionFeasible (2, [(0, 1), (0, 1)]) ∧
    balancedTwoIntervalGraphRecognitionDec (bitEncode ((2, [(0, 1), (0, 1)]) :
      BalancedTwoIntervalGraphRecognitionInstance)) = false := by
  have hw :
      ¬ WellFormed ((2, [(0, 1), (0, 1)]) : BalancedTwoIntervalGraphRecognitionInstance) := by
    unfold WellFormed; decide
  have hg : Graph (2, [(0, 1), (0, 1)]) = Graph (2, [(0, 1)]) := by
    ext u v
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  obtain ⟨l, r, h⟩ := edge_feasible
  exact ⟨⟨l, r, hg ▸ h⟩,
    by simp [balancedTwoIntervalGraphRecognitionDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a loop, or an edge listed in both directions. -/
example : ¬ WellFormed ((2, [(0, 0)]) : BalancedTwoIntervalGraphRecognitionInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)]) : BalancedTwoIntervalGraphRecognitionInstance) := by
  constructor <;> unfold WellFormed <;> decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : balancedTwoIntervalGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := BalancedTwoIntervalGraphRecognitionInstance) [true] = none := rfl
  simp [balancedTwoIntervalGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition
