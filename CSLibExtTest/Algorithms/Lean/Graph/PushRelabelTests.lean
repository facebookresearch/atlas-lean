/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MaxFlowMinCut
import CSLibExt.Algorithms.Lean.Graph.PushRelabel
import Mathlib.Data.Fin.VecNotation

namespace Cslib.Algorithms.Lean.PushRelabel

open scoped BigOperators

-- The vertices 0, 1, 2 are the source, an intermediate vertex, and the sink.
private def chainCap (a : ℕ) : Fin 3 → Fin 3 → ℕ :=
  ![![0, a, 0], ![0, 0, 3], ![0, 0, 0]]

private def chainFlow (a b : ℤ) : Fin 3 → Fin 3 → ℤ :=
  ![![0, a, 0], ![0, 0, b], ![0, 0, 0]]

private def low : Fin 3 → ℕ := ![3, 0, 0]
private def high : Fin 3 → ℕ := ![3, 1, 0]

-- The middle vertex has excess 5; the source's excess of -5 is allowed.
example : (rules (chainCap 5) 0 2 (chainFlow 5 0) low).1 := by
  rw [preflow_iff]
  decide

example : ¬ (rules (chainCap 4) 0 2 (chainFlow 5 0) low).1 := by
  rw [preflow_iff]
  decide

example : ¬ (rules (chainCap 5) 0 2 (chainFlow (-1) 0) low).1 := by
  rw [preflow_iff]
  decide

-- All bounds hold, but the sink's excess is -1. A positive excess at the source
-- is not enough to make it active (activity can be checked on any arc matrix).
private def sinkToSourceCap : Fin 3 → Fin 3 → ℕ := ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]]
private def sinkToSourceFlow : Fin 3 → Fin 3 → ℤ := ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]]

example : ¬ (rules sinkToSourceCap 0 2 sinkToSourceFlow low).1 ∧
    (0 : Fin 3) ∉ (rules sinkToSourceCap 0 2 sinkToSourceFlow low).2.2.1 := by
  rw [preflow_iff, active_iff]
  decide

example : (rules (chainCap 5) 0 2 (chainFlow 5 0) low).2.1 ∧
    (1 : Fin 3) ∈ (rules (chainCap 5) 0 2 (chainFlow 5 0) low).2.2.1 := by
  rw [valid_iff, active_iff]
  decide

-- A wrong source label, a wrong sink label, or a drop of two along 1 → 2 is invalid.
example : ¬ (rules (chainCap 5) 0 2 (chainFlow 5 0) ![2, 1, 0]).2.1 ∧
    ¬ (rules (chainCap 5) 0 2 (chainFlow 5 0) ![3, 1, 1]).2.1 ∧
    ¬ (rules (chainCap 5) 0 2 (chainFlow 5 0) ![3, 2, 0]).2.1 := by
  simp only [valid_iff]
  decide

-- Equal terminals cannot carry both required height labels.
example : ¬ (rules (chainCap 5) 0 0 (chainFlow 5 0) low).2.1 := by
  rw [valid_iff]
  decide

-- On any three-vertex network, the existing zero flow is both an integral preflow
-- and, via the existing arc-flow projection, a feasible real flow.
open Cslib.Algorithms.Lean.Graph.MaxFlowMinCut (realCap realFlow isFeasibleFlow_realFlow) in
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow) in
example (c : Fin 3 → Fin 3 → ℕ) :
    (rules c 0 2 (EdmondsKarp.zeroFlow 3) low).1 ∧
      IsFeasibleFlow (realCap c) 0 2 (realFlow (EdmondsKarp.zeroFlow 3)) := by
  have hz (u v : Fin 3) : EdmondsKarp.zeroFlow 3 u v = 0 := by
    have h := (EdmondsKarp.zeroFlow_feasible (fun _ _ => 0) (0 : Fin 3) 2).capacity_bounds u v
    omega
  refine ⟨preflow_iff.mpr ?_, isFeasibleFlow_realFlow (EdmondsKarp.zeroFlow_feasible c 0 2)⟩
  simp [hz]

-- Equal incoming and outgoing flow (three units each) at 1 gives a feasible real flow.
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow) in
example : IsFeasibleFlow (fun u v => (chainCap 3 u v : ℝ)) 0 2
    (fun u v => (chainFlow 3 3 u v : ℝ)) := by
  have hp : (rules (chainCap 3) 0 2 (chainFlow 3 3) low).1 := by
    rw [preflow_iff]
    decide
  exact ((preflow_conserved_iff_feasible (by decide : (0 : Fin 3) ≠ 2)).mp
    ⟨hp, by decide⟩).1

-- Sending five units into 1 and none out is a preflow, not a feasible real flow.
-- Its sink excess is already nonnegative, so the converse tests conservation at 1.
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow) in
example : ¬ IsFeasibleFlow (fun u v => (chainCap 5 u v : ℝ)) 0 2
    (fun u v => (chainFlow 5 0 u v : ℝ)) := by
  intro hf
  have he : (∑ u : Fin 3, chainFlow 5 0 2 u) ≤ ∑ u : Fin 3, chainFlow 5 0 u 2 := by decide
  have hc := ((preflow_conserved_iff_feasible (h := low) (by decide : (0 : Fin 3) ≠ 2)).mpr
    ⟨hf, he⟩).2
  exact (by decide : ¬ ((∑ u : Fin 3, chainFlow 5 0 u 1) = ∑ u : Fin 3, chainFlow 5 0 1 u))
    (hc 1 (by decide) (by decide))

-- The only residual neighbors of 1 are the source at height 3 and the sink at height 0.
-- The new height is therefore 1, not 4, and it is illegal to relabel 1 again while 1 → 2 is admissible.
example : Sum.inr (1, high) ∈ (rules (chainCap 5) 0 2 (chainFlow 5 0) low).2.2.2 := by
  rw [relabel_iff, preflow_iff, valid_iff, active_iff]
  decide

example : Sum.inr (1, ![3, 4, 0]) ∉ (rules (chainCap 5) 0 2 (chainFlow 5 0) low).2.2.2 := by
  rw [relabel_iff, preflow_iff, valid_iff, active_iff]
  decide

example : Sum.inr (1, high) ∉ (rules (chainCap 5) 0 2 (chainFlow 5 0) high).2.2.2 := by
  rw [relabel_iff, preflow_iff, valid_iff, active_iff]
  decide

-- An empty residual neighborhood supplies no witness for a finite relabel height.
example (k : Fin 3 → ℕ) :
    Sum.inr (1, k) ∉ (rules (fun _ _ => 0) 0 2 (chainFlow 0 0) low).2.2.2 := by
  intro step
  obtain ⟨_, _, _, _, _, v, hv, _, _⟩ := relabel_iff.mp step
  exact (by decide : ∀ v : Fin 3, ¬ (0 < (0 : ℤ) - chainFlow 0 0 1 v + chainFlow 0 0 v 1)) v hv

-- With excess 5 and residual capacity 3, exactly 3 units move and the push saturates.
example : Sum.inl (1, 2, 3, true, chainFlow 5 3) ∈
    (rules (chainCap 5) 0 2 (chainFlow 5 0) high).2.2.2 := by
  rw [push_iff, preflow_iff, valid_iff, active_iff]
  decide

example : Sum.inl (1, 2, 3, false, chainFlow 5 3) ∉
    (rules (chainCap 5) 0 2 (chainFlow 5 0) high).2.2.2 := by
  rw [push_iff, preflow_iff, valid_iff, active_iff]
  decide

-- With excess 2 and residual capacity 3, exactly 2 units move without saturation.
example : Sum.inl (1, 2, 2, false, chainFlow 2 2) ∈
    (rules (chainCap 2) 0 2 (chainFlow 2 0) high).2.2.2 := by
  rw [push_iff, preflow_iff, valid_iff, active_iff]
  decide

-- There is still positive excess at 1 after saturating 1 → 2. The sink took 3
-- units but is not active, and the now-full forward arc cannot be used again.
example : (1 : Fin 3) ∈ (rules (chainCap 5) 0 2 (chainFlow 5 3) high).2.2.1 ∧
    (2 : Fin 3) ∉ (rules (chainCap 5) 0 2 (chainFlow 5 3) high).2.2.1 ∧
    Sum.inl (1, 2, 0, true, chainFlow 5 3) ∉ (rules (chainCap 5) 0 2 (chainFlow 5 3) high).2.2.2 := by
  simp only [push_iff, preflow_iff, valid_iff, active_iff]
  decide

-- With no forward arc to the sink, the middle vertex must first relabel to 4 and
-- can then return all 5 units to the source. Equality of excess and residual
-- capacity counts as saturation, and this push only cancels reverse flow.
private def returnCap : Fin 3 → Fin 3 → ℕ := ![![0, 5, 0], ![0, 0, 0], ![0, 0, 0]]
private def raised : Fin 3 → ℕ := ![3, 4, 0]

example : Sum.inr (1, raised) ∈ (rules returnCap 0 2 (chainFlow 5 0) low).2.2.2 := by
  rw [relabel_iff, preflow_iff, valid_iff, active_iff]
  decide

example : Sum.inl (1, 0, 5, true, chainFlow 0 0) ∈ (rules returnCap 0 2 (chainFlow 5 0) raised).2.2.2 := by
  rw [push_iff, preflow_iff, valid_iff, active_iff]
  decide

-- A positive-capacity loop at 1 contributes its own old height 0 to the minimum,
-- so the same relabel sets height 1 instead of 4. The loop itself is not admissible.
private def loopCap : Fin 3 → Fin 3 → ℕ := ![![0, 5, 0], ![0, 2, 0], ![0, 0, 0]]
private def loopFlow : Fin 3 → Fin 3 → ℤ := ![![0, 5, 0], ![0, 2, 0], ![0, 0, 0]]

example : Sum.inr (1, high) ∈ (rules loopCap 0 2 loopFlow low).2.2.2 ∧
    Sum.inr (1, raised) ∉ (rules loopCap 0 2 loopFlow low).2.2.2 := by
  simp only [relabel_iff, preflow_iff, valid_iff, active_iff]
  decide

example : Sum.inl (1, 1, 2, true, chainFlow 5 0) ∉ (rules loopCap 0 2 loopFlow low).2.2.2 := by
  rw [push_iff, preflow_iff, valid_iff, active_iff]
  decide

-- Both opposed arcs carry flow. From 1 to 2 there are 3 units of forward slack
-- and 2 cancellable units, so the push sends 5 in total out of the excess of 6.
private def oppositeCap : Fin 3 → Fin 3 → ℕ := ![![0, 5, 4], ![0, 0, 4], ![0, 2, 0]]
private def oppositeFlow : Fin 3 → Fin 3 → ℤ := ![![0, 5, 4], ![0, 0, 1], ![0, 2, 0]]
private def oppositeAfter : Fin 3 → Fin 3 → ℤ := ![![0, 5, 4], ![0, 0, 4], ![0, 0, 0]]

example : Sum.inl (1, 2, 5, true, oppositeAfter) ∈ (rules oppositeCap 0 2 oppositeFlow high).2.2.2 := by
  rw [push_iff, preflow_iff, valid_iff, active_iff]
  decide

-- Client: the public characterization determines the amount and saturation of any
-- legal push along the antiparallel example's residual arc, without knowing its output matrix.
example {d : ℤ} {b : Bool} {g : Fin 3 → Fin 3 → ℤ}
    (step : Sum.inl (1, 2, d, b, g) ∈ (rules oppositeCap 0 2 oppositeFlow high).2.2.2) :
    d = 5 ∧ b = true := by
  obtain ⟨_, _, _, _, _, hd, hb, _⟩ := push_iff.mp step
  have hd5 : d = 5 := hd.trans (by decide)
  exact ⟨hd5, hb.mpr (hd5.trans (by decide))⟩

end Cslib.Algorithms.Lean.PushRelabel
