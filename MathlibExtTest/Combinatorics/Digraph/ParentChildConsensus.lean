/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ParentChildConsensus
import MathlibExt.Combinatorics.Digraph.ParentChildClique
import Mathlib.Data.Fintype.Powerset
import MathlibExt.Combinatorics.Digraph.ParentChildProgram

/-! # Parent-child consensus: trees, optimization domains and linear cuts -/

public section

namespace ParentChildConsensus.Tests

open Finset

-- Four depth-three trees: 0 parents the selected branch j, j parents the hub 1,
-- and the hub parents the three remaining branches. All four inputs have the same root.
private def family (i : Fin 4) : Tree (Fin 6) :=
  let j : Fin 6 := ⟨i.val + 2, by omega⟩
  let p (v : Fin 6) := if v = 1 then j else if v = j then 0 else 1
  let d (v : Fin 6) : ℕ := if v = 0 then 0 else if v = j then 1 else if v = 1 then 2 else 3
  ofParent 0 p d (by
    have hj : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j] at this
    have h1 : j ≠ 1 := by intro h; have := congrArg Fin.val h; simp [j] at this
    intro v hv
    by_cases h : v = 1
    · simp [p, d, h, hj, Ne.symm h1]
    · by_cases g : v = j <;> simp [p, d, h, g, hj, h1, hv, Ne.symm h1])

private def hubTree : Tree (Fin 6) :=
  ofParent 0 (fun v ↦ if v = 1 then 0 else 1)
    (fun v ↦ if v = 0 then 0 else if v = 1 then 1 else 2) (by
      intro v hv
      by_cases h : v = 1 <;> simp [h, hv])

example : Function.Injective family := by decide +kernel
example : cost family univ hubTree = 16 := by decide +kernel
example : (0,1) ∉ support family univ := by decide +kernel

-- Candidate roots are free. An observed representative has higher cost than the hub tree.
example : cost family univ (family 0) = 18 := by decide +kernel

-- The high-frequency arcs enter four branches from the hub. Selecting all four would
-- leave no way for the (necessarily external) root 0 to reach that hub in the union.
private def high : Finset (Fin 6 × Fin 6) := {(1,2), (1,3), (1,4), (1,5)}

private theorem union_bound (R : Tree (Fin 6)) (hs : R.1 ⊆ support family univ) :
    18 ≤ cost family univ R := by
  obtain ⟨r, hr⟩ := R.property
  let G : Digraph (Fin 6) := ⟨fun u v ↦ (u,v) ∈ R.1⟩
  have no0 : ∀ p : Fin 6, (p,0) ∉ support family univ := by decide +kernel
  have root : r = 0 := by
    by_contra h
    obtain ⟨p, hp, -⟩ := hr.2.2.1 0 (Ne.symm h)
    exact no0 p (hs hp)
  subst r
  have reaches : Relation.ReflTransGen G.Adj 0 1 := hr.2.2.2 1
  obtain eq | ⟨v, (hv : (0,v) ∈ R.1), _⟩ := Relation.ReflTransGen.cases_head_iff.mp reaches
  · exact (absurd eq (by decide))
  have branch : ∀ v : Fin 6, (0,v) ∈ support family univ → (1,v) ∈ high ∧ v ≠ 0 := by
    decide +kernel
  obtain ⟨inHigh, hn⟩ := branch v (hs hv)
  have missing : (1,v) ∉ R.1 := fun h ↦ (by decide : (0 : Fin 6) ≠ 1)
    ((hr.2.2.1 v hn).unique hv h)
  have hcard : R.1.card = 5 := card_edges R
  have cardHigh : high.card = 4 := by decide
  have ltHigh : (R.1 ∩ high).card < high.card := card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun h ↦ missing
      (mem_inter.mp (h.symm ▸ inHigh : (1,v) ∈ R.1 ∩ high)).1⟩)
  have counts : ∀ e ∈ support family univ,
      frequency family univ e = 1 + (if e ∈ high then 2 else 0) := by decide +kernel
  have hw : weight family univ R = 5 + 2 * (R.1 ∩ high).card := by
    unfold weight
    rw [sum_congr rfl fun e he ↦ counts e (hs he), sum_add_distrib, ← sum_filter]
    have eq : R.1.filter (· ∈ high) = R.1 ∩ high := by ext; simp
    simp [eq, hcard, Nat.mul_comm]
  have balanced := cost_add_twice_weight family univ R
  change cost family univ R + 2 * weight family univ R = 40 at balanced
  omega

/-- Even for distinct, common-root inputs, union-restricted and unrestricted optima can differ. -/
theorem distinct_union_gap : ∃ T : Fin 4 → Tree (Fin 6), Function.Injective T ∧
    ¬ ∃ R : Tree (Fin 6), R.1 ⊆ support T univ ∧
      ∀ Q : Tree (Fin 6), cost T univ R ≤ cost T univ Q := by
  refine ⟨family, by decide +kernel, ?_⟩
  rintro ⟨R, hs, hm⟩
  have := union_bound R hs
  have := hm hubTree
  have : cost family univ hubTree = 16 := by decide +kernel
  omega

-- Fixed cluster sizes need not be distinct, and a clustering onto more than one label cannot
-- assign every observation to the same label.
example : ¬ Function.Surjective (fun _ : Fin 4 ↦ (0 : Fin 2)) := by decide
example : multiCost family id family = 0 := singleton_cost _

-- On a graph with no edges the signed threshold for a 3-clique is negative,
-- not truncated to zero. On one edge, selecting its two endpoints yields budget zero.
example : cliqueThreshold (⊥ : SimpleGraph (Fin 3)) 3 = -6 := by decide +kernel
example : cliqueThreshold (⊤ : SimpleGraph (Fin 2)) 2 = 0 := by decide +kernel

-- At the edge {0,1} of the complete three-vertex graph, the extra parent occurs in
-- the two endpoint trees, but not in the nonincident vertex's tree.
private def edge01 : ↥(⊤ : SimpleGraph (Fin 3)).edgeFinset := ⟨s(0, 1), by decide +kernel⟩

example : let arc : GadgetLabel (⊤ : SimpleGraph (Fin 3)) × GadgetLabel (⊤ : SimpleGraph (Fin 3)) :=
    (some none, some (some (.inr edge01)))
  arc ∈ (gadgetTree ⊤ 0).1 ∧ arc ∈ (gadgetTree ⊤ 1).1 ∧ arc ∉ (gadgetTree ⊤ 2).1 := by
  dsimp only
  simp only [extra_parent_iff]
  decide +kernel

private def unitTree : Tree (Fin 1) := ofParent 0 id (fun _ ↦ 0) (by decide)
private def unitPoint : Coordinates (Fin 1) (Fin 1) (Fin 1) :=
  ⟨fun _ _ ↦ true, fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ _ _ ↦ 0⟩

example : unitPoint.Feasible (fun _ ↦ unitTree) := by
  unfold Coordinates.Feasible
  decide +kernel
example : unitPoint.objective = 0 := by decide +kernel

-- The row is still assigned once, but with two columns the unused cluster fails Eq. 6.
private def emptyColumn : Coordinates (Fin 1) (Fin 2) (Fin 1) :=
  ⟨fun _ s ↦ decide (s = 0), fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ _ _ ↦ 0⟩

/-- Eq. 6 with a single observation rules out two nonempty columns, even though the row can
have a unique assignment. -/
example : ¬ emptyColumn.Feasible (fun _ ↦ unitTree) := by
  intro h
  have contra := h.2.1 1
  exact (by decide +kernel : ¬ (1 ≤ (univ.filter (emptyColumn.x · 1)).card)) contra

-- These two paths supply both arcs of a proposed two-cycle. Its indegrees pass Eq. 8, but
-- the nonempty cut {1,2} has no entering arc and contains no root.
private def paths (i : Fin 2) : Tree (Fin 3) :=
  let mid : Fin 3 := ⟨i.val + 1, by omega⟩
  ofParent 0 (fun v ↦ if v = mid then 0 else mid)
    (fun v ↦ if v = 0 then 0 else if v = mid then 1 else 2) (by
      have hm : mid ≠ 0 := by intro h; have := congrArg Fin.val h; simp [mid] at this
      intro v hv
      by_cases h : v = mid <;> simp [hv, hm, h])

private def cyclePoint : Coordinates (Fin 2) (Fin 1) (Fin 3) :=
  ⟨fun _ _ ↦ true, fun _ v ↦ if v = 0 then 1 else 0,
    fun _ e ↦ if e ∈ ({(1,2), (2,1)} : Finset (Fin 3 × Fin 3)) then 1 else 0,
    fun _ _ _ ↦ 0⟩

example : (∀ q, ∑ p, cyclePoint.y 0 (p,q) = 1 - cyclePoint.z 0 q) ∧
    (∀ e, cyclePoint.y 0 e ≤ if e ∈ support paths univ then 1 else 0) := by decide +kernel

example : ¬ cyclePoint.Feasible paths := by
  rintro ⟨_, _, _, _, _, _, _, cut, _⟩
  exact (by decide +kernel : ¬ (1 ≤
    (∑ e ∈ (support paths univ).filter (fun e ↦ e.1 ∉ ({1,2} : Finset (Fin 3)) ∧
      e.2 ∈ ({1,2} : Finset (Fin 3))), cyclePoint.y 0 e) +
    ∑ p ∈ ({1,2} : Finset (Fin 3)), cyclePoint.z 0 p))
    (cut 0 {1,2} (by decide))

end ParentChildConsensus.Tests
