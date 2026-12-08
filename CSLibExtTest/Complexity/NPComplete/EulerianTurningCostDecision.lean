/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDecision

import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped NNRat

namespace CSLibExtTest.EulerianTurningCostDecision

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

instance (i : TurningCostInstance) : Decidable i.EdgesValid :=
  inferInstanceAs (Decidable (∀ p ∈ i.2.1, p.1 < i.1 ∧ p.2 < i.1 ∧ p.1 ≠ p.2))

instance (i : TurningCostInstance) : Decidable i.WellFormed :=
  inferInstanceAs (Decidable (i.EdgesValid ∧
    (i.2.2.1.map fun c => (c.1, min c.2.1 c.2.2.1, max c.2.1 c.2.2.1)).Nodup ∧
    (∀ c ∈ i.2.2.1, 0 < c.2.2.2.2) ∧ 0 < i.2.2.2.2))

instance (i : TurningCostInstance) : Decidable i.IsZeroOne :=
  inferInstanceAs (Decidable ((∀ c ∈ i.2.2.1, c.2.2.2.1 = 0 ∨ c.2.2.2.1 = c.2.2.2.2) ∧
    i.2.2.2.1 = 0))

instance (i : PlaneTurningCostInstance) : Decidable i.IsRotationSystem :=
  inferInstanceAs (Decidable (∀ v < i.1.1, (i.rotation v).Nodup ∧
    (∀ k ∈ i.rotation v, k < i.1.2.1.length ∧ ((i.edge k).1 = v ∨ (i.edge k).2 = v)) ∧
    ∀ k < i.1.2.1.length, ((i.edge k).1 = v ∨ (i.edge k).2 = v) → k ∈ i.rotation v))

instance (i : PlaneTurningCostInstance) : Decidable i.IsFourRegular :=
  inferInstanceAs (Decidable (∀ v < i.1.1, (i.rotation v).length = 4))

instance (i : PlaneTurningCostInstance) (v k k' : ℕ) : Decidable (i.AdjacentAt v k k') :=
  inferInstanceAs (Decidable (k ∈ i.rotation v ∧ k' ∈ i.rotation v ∧
    (i.next v k = k' ∨ i.next v k' = k)))

/-- Two vertices, two parallel edges, the pairing `{0, 1}` at vertex `0` costs `1`, bound `1`. -/
abbrev inst2 : TurningCostInstance := (2, [(0, 1), (0, 1)], [(0, 0, 1, 1, 1)], 1, 1)

/-- The same multigraph with no listed costs and bound `0`. -/
abbrev inst0 : TurningCostInstance := (2, [(0, 1), (0, 1)], [], 0, 1)

/-- One edge between two vertices. -/
abbrev instOdd : TurningCostInstance := (2, [(0, 1)], [], 0, 1)

/-- An instance with a loop. -/
abbrev instLoop : TurningCostInstance := (2, [(0, 0)], [], 0, 1)

/-- Nine parallel edges between two vertices. -/
abbrev instNine : TurningCostInstance := (2, List.replicate 9 (0, 1), [], 0, 1)

/-- Eight parallel edges between two vertices. -/
abbrev instEight : TurningCostInstance := (2, List.replicate 8 (0, 1), [], 0, 1)

/-- Two parallel edges, the pairing `{0, 1}` at vertex `0` costs `1`, bound `0`. -/
abbrev instBad : TurningCostInstance := (2, [(0, 1), (0, 1)], [(0, 0, 1, 1, 1)], 0, 1)

/-- Two parallel edges, the pairing `{0, 1}` at vertex `0` costs `1 / 2`, bound `1 / 2`. -/
abbrev instHalf : TurningCostInstance := (2, [(0, 1), (0, 1)], [(0, 0, 1, 1, 2)], 1, 2)

theorem inst2_valid : inst2.EdgesValid := by decide

theorem inst0_valid : inst0.EdgesValid := by decide

theorem instOdd_valid : instOdd.EdgesValid := by decide

theorem instNine_valid : instNine.EdgesValid := by decide

theorem instEight_valid : instEight.EdgesValid := by decide

theorem instBad_wellFormed : instBad.WellFormed := by decide

example : ¬ instLoop.EdgesValid := by decide

theorem inst2_wellFormed : inst2.WellFormed := by decide

theorem inst0_wellFormed : inst0.WellFormed := by decide

example : ¬ TurningCostInstance.WellFormed (2, [(0, 1)], [], 0, 0) := by decide

example : ¬ TurningCostInstance.WellFormed
    (2, [(0, 1), (0, 1)], [(0, 0, 1, 0, 1), (0, 1, 0, 2, 1)], 0, 1) := by
  decide

example : TurningCostInstance.WellFormed
    (2, [(0, 1), (0, 1)], [(0, 0, 1, 0, 1), (1, 1, 0, 2, 1)], 0, 1) := by
  decide

example : ¬ instLoop.WellFormed := by decide

example : (inst2.multigraph inst2_valid).ends 1 = s(0, 1) := by decide

example : (inst2.multigraph inst2_valid).ends 1 ≠ s(0, 0) := by decide

theorem inst2_pairCost : inst2.pairCost 0 0 1 = 1 := by
  simp [TurningCostInstance.pairCost]

example : inst2.pairCost 0 1 0 = 1 := by
  rw [TurningCostInstance.pairCost_comm, inst2_pairCost]

example : inst2.pairCost 1 0 1 = 0 := by
  simp [TurningCostInstance.pairCost]

example : inst2.costs 0 s(0, 1) = 1 :=
  inst2_pairCost

example : inst2.costs 1 s(0, 1) = 0 := by
  simp [TurningCostInstance.costs, TurningCostInstance.pairCost, inst2]

example : inst2.bound = 1 := by
  simp [TurningCostInstance.bound]

example : inst0.bound = 0 := by
  simp [TurningCostInstance.bound]

example : instHalf.pairCost 0 0 1 = 1 / 2 := by
  simp [TurningCostInstance.pairCost]

example : instHalf.pairCost 0 1 0 ≠ 1 := by
  simp [TurningCostInstance.pairCost]

example : instHalf.bound = 1 / 2 := by
  simp [TurningCostInstance.bound]

example : instHalf.bound ≠ 1 ∧ instHalf.bound ≠ 2 := by
  norm_num [TurningCostInstance.bound]

theorem inst0_zeroOne : inst0.IsZeroOne := by decide

example : ¬ inst2.IsZeroOne := by decide

example : ¬ TurningCostInstance.IsZeroOne (2, [(0, 1), (0, 1)], [(0, 0, 1, 2, 1)], 0, 1) := by
  decide

instance (v : Fin 2) : DecidablePred fun e => (inst0.multigraph inst0_valid).Inc v e := fun e =>
  inferInstanceAs (Decidable (v ∈ (inst0.multigraph inst0_valid).ends e))

instance (v : Fin 2) : DecidablePred fun e => (inst2.multigraph inst2_valid).Inc v e := fun e =>
  inferInstanceAs (Decidable (v ∈ (inst2.multigraph inst2_valid).ends e))

instance (h : instNine.EdgesValid) (v : Fin 2) :
    DecidablePred fun e => (instNine.multigraph h).Inc v e := fun e =>
  inferInstanceAs (Decidable (v ∈ (instNine.multigraph h).ends e))

instance (h : instOdd.EdgesValid) (v : Fin 2) :
    DecidablePred fun e => (instOdd.multigraph h).Inc v e := fun e =>
  inferInstanceAs (Decidable (v ∈ (instOdd.multigraph h).ends e))

theorem inst0_maxDegree : inst0.MaxDegreeLeEight := by
  refine ⟨inst0_valid, Finset.sup_le fun v _ => ?_⟩
  rw [← (inst0.multigraph inst0_valid).filter_inc_card v]
  fin_cases v <;> decide

instance (v : Fin 2) : DecidablePred fun e => (instEight.multigraph instEight_valid).Inc v e :=
  fun e => inferInstanceAs (Decidable (v ∈ (instEight.multigraph instEight_valid).ends e))

example : (instEight.multigraph instEight_valid).degree 0 = 8 := by
  rw [← (instEight.multigraph instEight_valid).filter_inc_card 0]
  decide

example : instEight.MaxDegreeLeEight := by
  refine ⟨instEight_valid, Finset.sup_le fun v _ => ?_⟩
  rw [← (instEight.multigraph instEight_valid).filter_inc_card v]
  fin_cases v <;> decide

example : ¬ instNine.MaxDegreeLeEight := by
  rintro ⟨h, hle⟩
  obtain rfl : h = instNine_valid := rfl
  have h0 := (instNine.multigraph instNine_valid).degree_le_maxDegree 0
  rw [← (instNine.multigraph instNine_valid).filter_inc_card 0] at h0
  have : (Finset.univ.filter fun e => (instNine.multigraph instNine_valid).Inc 0 e).card = 9 := by
    decide
  omega

theorem inst_connected (i : TurningCostInstance) (h : i.EdgesValid) (h2 : i.1 = 2)
    (hadj : (i.multigraph h).underlying.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
    (i.multigraph h).underlying.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨⟨0, by omega⟩⟩⟩
  have hu : u = ⟨0, by omega⟩ ∨ u = ⟨1, by omega⟩ := by
    rcases u with ⟨u, hu⟩
    simp only [Fin.mk.injEq]
    omega
  have hv : v = ⟨0, by omega⟩ ∨ v = ⟨1, by omega⟩ := by
    rcases v with ⟨v, hv⟩
    simp only [Fin.mk.injEq]
    omega
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

theorem inst_eulerian (i : TurningCostInstance) (h : i.EdgesValid) (h2 : i.1 = 2)
    (hadj : (i.multigraph h).underlying.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (heven : ∀ v, Even ((i.multigraph h).degree v)) : (i.multigraph h).IsEulerianGraph :=
  ⟨inst_connected i h h2 hadj, heven⟩

theorem inst2_circuit_ends (k : Fin 2) :
    (inst2.multigraph inst2_valid).ends k = s(0, 1) := by
  fin_cases k <;> decide

/-- The circuit through both edges of `inst2`. -/
def inst2Circuit : (inst2.multigraph inst2_valid).IndexedWalk 0 0 :=
  .cons 0 (inst2_circuit_ends 0) (.cons 1 ((inst2_circuit_ends 1).trans Sym2.eq_swap) (.nil 0))

theorem inst2Circuit_eulerian : inst2Circuit.IsEulerian := by
  rw [IndexedWalk.isEulerian_iff, IndexedWalk.isTrail_iff]
  exact ⟨by decide, by decide⟩

theorem inst2Circuit_turns : inst2Circuit.turns = [(1, s(0, 1)), (0, s(1, 0))] := by
  decide

theorem inst2Circuit_cost : inst2Circuit.turningCost inst2.costs = 1 := by
  rw [IndexedWalk.turningCost, inst2Circuit_turns]
  simp [TurningCostInstance.costs, TurningCostInstance.pairCost, inst2]

theorem inst2_isYes : inst2.IsYes := by
  refine ⟨inst2_wellFormed, inst_eulerian _ _ rfl
    ((inst2.multigraph inst2_valid).underlying_adj.mpr ⟨0, by decide⟩) fun v => ?_,
    0, inst2Circuit, inst2Circuit_eulerian, ?_⟩
  · rw [← (inst2.multigraph inst2_valid).filter_inc_card v]
    fin_cases v <;> decide
  · rw [inst2Circuit_cost]
    simp [TurningCostInstance.bound]

example : ¬ instLoop.IsYes := fun ⟨h, _⟩ => absurd h.1 (by decide)

example : ¬ instOdd.IsYes := by
  rintro ⟨h, ⟨-, heven⟩, -⟩
  have h0 := heven 0
  change Even ((instOdd.multigraph instOdd_valid).degree 0) at h0
  rw [← (instOdd.multigraph instOdd_valid).filter_inc_card 0] at h0
  revert h0
  decide

theorem inst0_ends (k : Fin 2) : (inst0.multigraph inst0_valid).ends k = s(0, 1) := by
  fin_cases k <;> decide

/-- The circuit through both edges of `inst0`. -/
def inst0Circuit : (inst0.multigraph inst0_valid).IndexedWalk 0 0 :=
  .cons 0 (inst0_ends 0) (.cons 1 ((inst0_ends 1).trans Sym2.eq_swap) (.nil 0))

theorem inst0_isYes : inst0.IsYes := by
  refine ⟨inst0_wellFormed, inst_eulerian _ _ rfl
    ((inst0.multigraph inst0_valid).underlying_adj.mpr ⟨0, by decide⟩) fun v => ?_,
    0, inst0Circuit, ?_, ?_⟩
  · rw [← (inst0.multigraph inst0_valid).filter_inc_card v]
    fin_cases v <;> decide
  · rw [IndexedWalk.isEulerian_iff, IndexedWalk.isTrail_iff]
    exact ⟨by decide, by decide⟩
  · have : inst0Circuit.turns = [(1, s(0, 1)), (0, s(1, 0))] := by decide
    rw [IndexedWalk.turningCost, this]
    simp [TurningCostInstance.costs, TurningCostInstance.pairCost, TurningCostInstance.bound,
      inst0]

theorem instBad_zeroOne : instBad.IsZeroOne := by decide

theorem instBad_costs (e f : Fin 2) (hne : e ≠ f) : instBad.costs 0 s(e, f) = 1 := by
  fin_cases e <;> fin_cases f
  · exact absurd rfl hne
  · simp [TurningCostInstance.costs, TurningCostInstance.pairCost]
  · simp [TurningCostInstance.costs, TurningCostInstance.pairCost]
  · exact absurd rfl hne

theorem instBad_not_isYes : ¬ instBad.IsYes := by
  rintro ⟨h, -, u, p, hp, hcost⟩
  obtain rfl : h = instBad_wellFormed := rfl
  have hT := isTransitionSystem_transitionSystem hp 0
  obtain ⟨s, ⟨hs, -⟩, -⟩ := hT.2 0 ((inc_iff _ _ _).mpr (by decide))
  obtain ⟨e, f, rfl, hne, -, -⟩ := hT.1 s hs
  have h1 : instBad.costs 0 s(e, f) ≤ ∑ s ∈ p.transitionSystem 0, instBad.costs 0 s :=
    Finset.single_le_sum (f := fun s => instBad.costs 0 s) (fun _ _ => by simp) hs
  have h2 : ∑ s ∈ p.transitionSystem 0, instBad.costs 0 s ≤
      ∑ v, ∑ s ∈ p.transitionSystem v, instBad.costs v s :=
    Finset.single_le_sum (f := fun v => ∑ s ∈ p.transitionSystem v, instBad.costs v s)
      (fun _ _ => by simp) (Finset.mem_univ _)
  rw [instBad_costs e f hne] at h1
  rw [turningCost_eq_sum_transitionSystem instBad.costs hp] at hcost
  have h3 := (h1.trans h2).trans hcost
  simp [TurningCostInstance.bound] at h3

example : zeroOneEulerianTurningCostDec (bitEncode instBad) = false := by
  simp only [zeroOneEulerianTurningCostDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => instBad_not_isYes h.2

example : eulerianTurningCostDec [] = false := rfl

example : eulerianTurningCostDec (bitEncode inst2) = true := by
  simp [eulerianTurningCostDec, inst2_isYes]

example : eulerianTurningCostDec (bitEncode instLoop) = false := by
  simp only [eulerianTurningCostDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun ⟨h, _⟩ => absurd h.1 (by decide)

example : zeroOneEulerianTurningCostDec (bitEncode inst0) = true := by
  simp [zeroOneEulerianTurningCostDec, inst0_isYes, inst0_zeroOne]

example : zeroOneEulerianTurningCostDec (bitEncode inst2) = false := by
  simp only [zeroOneEulerianTurningCostDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by decide)

example : zeroOneEulerianTurningCostMaxDegreeEightDec (bitEncode inst0) = true := by
  simp [zeroOneEulerianTurningCostMaxDegreeEightDec, inst0_isYes, inst0_zeroOne,
    inst0_maxDegree]

example : zeroOneEulerianTurningCostMaxDegreeEightDec (bitEncode inst2) = false := by
  simp only [zeroOneEulerianTurningCostMaxDegreeEightDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by decide)

/-! ### Plane instances -/

/-- Four parallel edges between two vertices, with opposite rotations at the two vertices. -/
abbrev quadPlane : PlaneTurningCostInstance :=
  ((2, [(0, 1), (0, 1), (0, 1), (0, 1)], [], 0, 1), [[0, 1, 2, 3], [3, 2, 1, 0]])

/-- The same multigraph with equal rotations at the two vertices, a torus embedding. -/
abbrev quadTorus : PlaneTurningCostInstance :=
  ((2, [(0, 1), (0, 1), (0, 1), (0, 1)], [], 0, 1), [[0, 1, 2, 3], [0, 1, 2, 3]])

example : quadPlane.rotation 1 = [3, 2, 1, 0] := rfl

example : quadPlane.rotation 5 = [] := rfl

example : quadPlane.edge 2 = (0, 1) := rfl

example : quadPlane.edge 7 = (0, 0) := rfl

theorem quadPlane_rotationSystem : quadPlane.IsRotationSystem := by decide

example : ¬ PlaneTurningCostInstance.IsRotationSystem ((2, [(0, 1)], [], 0, 1), [[0], [1]]) := by
  decide

theorem quadPlane_fourRegular : quadPlane.IsFourRegular := by decide

example : ¬ PlaneTurningCostInstance.IsFourRegular ((2, [(0, 1)], [], 0, 1), [[0], [0]]) := by
  decide

example : quadPlane.next 1 0 = 3 := by decide

example : quadPlane.next 0 3 = 0 := by decide

example : quadPlane.tail 0 = 0 ∧ quadPlane.tail 7 = 1 := by decide

example : (List.range 8).map quadPlane.faceStep = [7, 2, 1, 4, 3, 6, 5, 0] := by decide

example : (List.range 8).map quadTorus.faceStep = [3, 2, 5, 4, 7, 6, 1, 0] := by decide

example : quadPlane.numFaces = 4 := by decide

example : quadTorus.numFaces = 2 := by decide

theorem quadPlane_valid : quadPlane.1.EdgesValid := by decide

theorem quadPlane_isConnectedPlane : quadPlane.IsConnectedPlane :=
  ⟨by decide, by decide, ⟨quadPlane_valid, inst_connected _ _ rfl
    ((quadPlane.1.multigraph quadPlane_valid).underlying_adj.mpr ⟨0, by decide⟩)⟩, by decide⟩

theorem quadTorus_not_isConnectedPlane : ¬ quadTorus.IsConnectedPlane :=
  fun h => absurd h.2.2.2 (by decide)

/-- `quadPlane` and `quadTorus` side by side, on vertices `0, 1` and `2, 3`. -/
abbrev quadUnion : PlaneTurningCostInstance :=
  ((4, [(0, 1), (0, 1), (0, 1), (0, 1), (2, 3), (2, 3), (2, 3), (2, 3)], [], 0, 1),
    [[0, 1, 2, 3], [3, 2, 1, 0], [4, 5, 6, 7], [4, 5, 6, 7]])

example : quadUnion.numFaces = 6 := by decide

example : quadUnion.IsRotationSystem ∧ quadUnion.IsFourRegular ∧
    quadUnion.1.1 + quadUnion.numFaces = quadUnion.1.2.1.length + 2 := by
  decide

theorem quadUnion_valid : quadUnion.1.EdgesValid := by decide

theorem quadUnion_ends_side : ∀ (e : Fin 8) (x y : Fin 4),
    (quadUnion.1.multigraph quadUnion_valid).ends e = s(x, y) → (x.val < 2 ↔ y.val < 2) := by
  decide

theorem quadUnion_not_isConnectedPlane : ¬ quadUnion.IsConnectedPlane := by
  rintro ⟨-, -, ⟨h, hc⟩, -⟩
  obtain rfl : h = quadUnion_valid := rfl
  obtain ⟨w⟩ := hc.preconnected 0 2
  have key : ∀ (u v : Fin 4) (p : (quadUnion.1.multigraph quadUnion_valid).underlying.Walk u v),
      u.val < 2 → v.val < 2 := by
    intro u v p
    induction p with
    | nil => exact id
    | cons hadj p ih =>
      intro hu
      obtain ⟨e, he⟩ := (quadUnion.1.multigraph quadUnion_valid).underlying_adj.mp hadj
      exact ih ((quadUnion_ends_side e _ _ he).mp hu)
  exact absurd (key _ _ w (by decide)) (by decide)

/-- A triangle, with the two edges at each vertex in its rotation. -/
abbrev tri : PlaneTurningCostInstance :=
  ((3, [(0, 1), (1, 2), (2, 0)], [], 0, 1), [[0, 2], [0, 1], [1, 2]])

example : tri.IsRotationSystem := by decide

example : tri.next 0 1 = 2 := by decide

example : ¬ tri.AdjacentAt 0 1 2 := by decide

example : ¬ tri.AdjacentAt 0 2 1 := by decide

example : tri.AdjacentAt 0 0 2 ∧ tri.AdjacentAt 0 2 0 := by decide

example : quadPlane.AdjacentAt 0 0 1 := by decide

example : ¬ quadPlane.AdjacentAt 0 0 2 := by decide

instance (v : Fin 2) : DecidablePred fun e => (quadPlane.1.multigraph quadPlane_valid).Inc v e :=
  fun e => inferInstanceAs (Decidable (v ∈ (quadPlane.1.multigraph quadPlane_valid).ends e))

theorem quadPlane_ends (k : Fin 4) : (quadPlane.1.multigraph quadPlane_valid).ends k = s(0, 1) := by
  fin_cases k <;> decide

/-- The A-trail through the four edges in rotation order. -/
def quadATrail : (quadPlane.1.multigraph quadPlane_valid).IndexedWalk 0 0 :=
  .cons 0 (quadPlane_ends 0) (.cons 1 ((quadPlane_ends 1).trans Sym2.eq_swap)
    (.cons 2 (quadPlane_ends 2) (.cons 3 ((quadPlane_ends 3).trans Sym2.eq_swap) (.nil 0))))

/-- The Eulerian circuit through the four edges with crossing transitions. -/
def quadCrossing : (quadPlane.1.multigraph quadPlane_valid).IndexedWalk 0 0 :=
  .cons 0 (quadPlane_ends 0) (.cons 2 ((quadPlane_ends 2).trans Sym2.eq_swap)
    (.cons 1 (quadPlane_ends 1) (.cons 3 ((quadPlane_ends 3).trans Sym2.eq_swap) (.nil 0))))

example : ∀ t ∈ quadATrail.turns, ∃ a b : Fin 4, t.2 = s(a, b) ∧ quadPlane.AdjacentAt t.1 a b := by
  decide

example : ¬ ∀ t ∈ quadCrossing.turns,
    ∃ a b : Fin 4, t.2 = s(a, b) ∧ quadPlane.AdjacentAt t.1 a b := by
  decide

theorem quadPlane_isYes : quadPlane.IsYes := by
  refine ⟨by decide, inst_eulerian _ _ rfl
    ((quadPlane.1.multigraph quadPlane_valid).underlying_adj.mpr ⟨0, by decide⟩) fun v => ?_,
    quadPlane_isConnectedPlane, quadPlane_fourRegular, 0, quadATrail, ?_, by decide, ?_⟩
  · rw [← (quadPlane.1.multigraph quadPlane_valid).filter_inc_card v]
    fin_cases v <;> decide
  · rw [IndexedWalk.isEulerian_iff, IndexedWalk.isTrail_iff]
    exact ⟨by decide, by decide⟩
  · have : quadATrail.turns = [(1, s(0, 1)), (0, s(1, 2)), (1, s(2, 3)), (0, s(3, 0))] := by
      decide
    rw [IndexedWalk.turningCost, this]
    simp [TurningCostInstance.costs, TurningCostInstance.pairCost, TurningCostInstance.bound,
      quadPlane]

example : ¬ quadTorus.IsYes := fun h => quadTorus_not_isConnectedPlane h.2.2.1

/-- `quadPlane` with cost `1` on the four pairings consecutive at vertex `0` and bound `0`. -/
abbrev quadCross : PlaneTurningCostInstance :=
  ((2, [(0, 1), (0, 1), (0, 1), (0, 1)],
    [(0, 0, 1, 1, 1), (0, 1, 2, 1, 1), (0, 2, 3, 1, 1), (0, 3, 0, 1, 1)], 0, 1),
    [[0, 1, 2, 3], [3, 2, 1, 0]])

theorem quadCross_wellFormed : quadCross.1.WellFormed := by decide

theorem quadCross_costs (v : Fin 2) (a b : Fin 4) (hv : v = 0)
    (h : quadCross.AdjacentAt v a b) : quadCross.1.costs v s(a, b) = 1 := by
  subst hv
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd h (by decide)
    | simp [TurningCostInstance.costs, TurningCostInstance.pairCost]

theorem quadCross_not_isYes : ¬ quadCross.IsYes := by
  rintro ⟨h, -, -, -, u, p, hp, hadj, hcost⟩
  obtain rfl : h = quadCross_wellFormed := rfl
  have hT := isTransitionSystem_transitionSystem hp 0
  obtain ⟨s, ⟨hs, -⟩, -⟩ := hT.2 0 ((inc_iff _ _ _).mpr (by decide))
  have hs' := hs
  simp only [IndexedWalk.transitionSystem, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hs'
  obtain ⟨t, ⟨ht, ht0⟩, rfl⟩ := hs'
  obtain ⟨a, b, hab, hadj'⟩ := hadj t ht
  have hc := quadCross_costs t.1 a b ht0 hadj'
  rw [ht0, ← hab] at hc
  have h1 : quadCross.1.costs 0 t.2 ≤ ∑ s ∈ p.transitionSystem 0, quadCross.1.costs 0 s :=
    Finset.single_le_sum (f := fun s => quadCross.1.costs 0 s) (fun _ _ => by simp) hs
  have h2 : ∑ s ∈ p.transitionSystem 0, quadCross.1.costs 0 s ≤
      ∑ v, ∑ s ∈ p.transitionSystem v, quadCross.1.costs v s :=
    Finset.single_le_sum (f := fun v => ∑ s ∈ p.transitionSystem v, quadCross.1.costs v s)
      (fun _ _ => by simp) (Finset.mem_univ _)
  rw [hc] at h1
  rw [turningCost_eq_sum_transitionSystem quadCross.1.costs hp] at hcost
  have h3 := (h1.trans h2).trans hcost
  simp [TurningCostInstance.bound] at h3

example : planeATrailTurningCostDec (bitEncode quadPlane) = true := by
  simp [planeATrailTurningCostDec, quadPlane_isYes]

example : planeATrailTurningCostDec (bitEncode quadTorus) = false := by
  simp only [planeATrailTurningCostDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => quadTorus_not_isConnectedPlane h.2.2.1

end CSLibExtTest.EulerianTurningCostDecision
