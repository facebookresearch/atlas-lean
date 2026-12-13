/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.WeightedCactus
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for cycles, cacti, and cycle and tree edges

Two parallel edges between distinct vertices form one cycle, their graph is a cactus, and both
edges are cycle edges. Adding a pendant edge makes that edge a tree edge, not a cycle edge. With a
third parallel edge the graph is no cactus: two distinct two-edge cycles share an edge.
-/

@[expose] public section

open Graph WeightedCactus

namespace MathlibExtTest.Combinatorics.GraphWeightedCactus

/-- The multigraph on all of `V` in which edge `e` joins the two entries of `ends e`. -/
def ofEnds {V E : Type*} (ends : E → V × V) : Graph V E where
  vertexSet := Set.univ
  IsLink e x y := ends e = (x, y) ∨ ends e = (y, x)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (h | h) (h' | h')
    · exact Or.inl (Prod.ext_iff.mp (h.symm.trans h')).1
    · exact Or.inr (Prod.ext_iff.mp (h.symm.trans h')).1
    · exact Or.inr (Prod.ext_iff.mp (h.symm.trans h')).2
    · exact Or.inl (Prod.ext_iff.mp (h.symm.trans h')).2
  left_mem_of_isLink _ _ _ _ := trivial

theorem mem_edgeSet_ofEnds {V E : Type*} (ends : E → V × V) (e : E) : e ∈ E(ofEnds ends) :=
  ⟨(ends e).1, (ends e).2, Or.inl rfl⟩

/-! ### Two parallel edges -/

/-- Two parallel edges `0` and `1` between the vertices `0` and `1`. -/
def twoParallel : Graph (Fin 2) (Fin 2) := ofEnds fun _ ↦ (0, 1)

theorem twoParallel_isCycle_univ : IsCycle twoParallel Set.univ := by
  refine ⟨0, id, id, Function.injective_id, Function.injective_id, ?_, Set.range_id⟩
  intro i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every cycle of the two parallel edges uses both of them. -/
theorem twoParallel_eq_univ_of_isCycle {C : Set (Fin 2)} (h : IsCycle twoParallel C) :
    C = Set.univ := by
  obtain ⟨n, v, e, -, he, -, rfl⟩ := h
  have hle := Fintype.card_le_of_injective e he
  simp only [Fintype.card_fin] at hle
  obtain rfl : n = 0 := by omega
  have h01 : e 0 ≠ e 1 := fun h ↦ absurd (he h) (by decide)
  have key : ∀ a b y : Fin 2, a ≠ b → a ≠ y → b = y := by decide
  refine Set.eq_univ_of_forall fun y ↦ ?_
  by_cases h0 : e 0 = y
  · exact ⟨0, h0⟩
  · exact ⟨1, key _ _ _ h01 h0⟩

/-- The two parallel edges form one cycle. -/
example {C D : Set (Fin 2)} (hC : IsCycle twoParallel C) (hD : IsCycle twoParallel D) : C = D :=
  (twoParallel_eq_univ_of_isCycle hC).trans (twoParallel_eq_univ_of_isCycle hD).symm

/-- Their graph is a cactus. -/
theorem twoParallel_isCactus : IsCactus twoParallel := by
  refine ⟨⟨0, trivial⟩, ?_, ?_⟩
  · intro u _ v _
    have h01 : twoParallel.Adj 0 1 := ⟨0, Or.inl rfl⟩
    have h10 : twoParallel.Adj 1 0 := ⟨0, Or.inr rfl⟩
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h10
    · exact Relation.ReflTransGen.refl
  · intro _ C D hC hD _ _
    rw [twoParallel_eq_univ_of_isCycle hC, twoParallel_eq_univ_of_isCycle hD]

/-- Both edges are cycle edges. -/
example (e : Fin 2) : IsCycleEdge twoParallel e :=
  ⟨mem_edgeSet_ofEnds _ e, Set.univ, twoParallel_isCycle_univ, trivial⟩

/-! ### A pendant edge -/

/-- The two parallel edges `0` and `1` between `0` and `1`, and the pendant edge `2` from `1`
to `2`. -/
def withPendant : Graph (Fin 3) (Fin 3) := ofEnds ![(0, 1), (0, 1), (1, 2)]

/-- Only the pendant edge meets the vertex `2`. -/
theorem withPendant_eq_two {f x : Fin 3} (h : withPendant.IsLink f x 2) : f = 2 := by
  have h' : (![(0, 1), (0, 1), (1, 2)] : Fin 3 → Fin 3 × Fin 3) f = (x, 2) ∨
      (![(0, 1), (0, 1), (1, 2)] : Fin 3 → Fin 3 × Fin 3) f = (2, x) := h
  clear h
  fin_cases f <;> simp_all [Prod.ext_iff]

/-- The pendant edge is a tree edge, not a cycle edge. -/
theorem withPendant_isTreeEdge : IsTreeEdge withPendant 2 := by
  refine ⟨mem_edgeSet_ofEnds _ 2, ?_⟩
  rintro ⟨-, C, ⟨n, v, e, -, he, hlink, rfl⟩, ⟨i, hi⟩⟩
  have hne : ∀ j : Fin (n + 2), j + 1 ≠ j := by
    intro j h
    have h1 : (1 : Fin (n + 2)) = 0 := add_left_cancel (h.trans (add_zero j).symm)
    exact absurd (congrArg Fin.val h1) (by simp)
  have h2 := hlink i
  rw [hi] at h2
  rcases h2 with h | h
  · -- `v (i + 1) = 2`, so the next edge also meets `2`.
    have hv : v (i + 1) = 2 := (Prod.ext_iff.mp h).2.symm
    have hnext := hlink (i + 1)
    rw [hv] at hnext
    have := withPendant_eq_two (withPendant.isLink_comm.mp hnext)
    exact hne i (he (this.trans hi.symm))
  · -- `v i = 2`, so the previous edge also meets `2`.
    have hv : v i = 2 := (Prod.ext_iff.mp h).2.symm
    have hprev := hlink (i - 1)
    rw [sub_add_cancel, hv] at hprev
    have := withPendant_eq_two hprev
    exact hne (i - 1) (by rw [sub_add_cancel]; exact (he (this.trans hi.symm)).symm)

/-! ### Three parallel edges -/

/-- Three parallel edges `0`, `1` and `2` between the vertices `0` and `1`. -/
def threeParallel : Graph (Fin 2) (Fin 3) := ofEnds fun _ ↦ (0, 1)

theorem threeParallel_isCycle_pair (a b : Fin 3) (hab : a ≠ b) :
    IsCycle threeParallel (Set.range ![a, b]) := by
  refine ⟨0, ![0, 1], ![a, b], by decide, ?_, ?_, rfl⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- With a third parallel edge, the cycles `{0, 1}` and `{0, 2}` share the edge `0`, so the
graph is no cactus. -/
example : ¬ IsCactus threeParallel := by
  rintro ⟨-, -, h⟩
  have hCD := h 0 _ _ (threeParallel_isCycle_pair 0 1 (by decide))
    (threeParallel_isCycle_pair 0 2 (by decide)) ⟨0, rfl⟩ ⟨0, rfl⟩
  have h2 : (2 : Fin 3) ∈ Set.range ![(0 : Fin 3), 2] := ⟨1, rfl⟩
  rw [← hCD] at h2
  obtain ⟨i, hi⟩ := h2
  fin_cases i <;> simp at hi

/-! ### Full and half weights on the same cactus -/

private lemma pendant_cycle_set {C : Set (Fin 3)} (hC : IsCycle withPendant C) :
    C = {0, 1} := by
  have h2 : (2 : Fin 3) ∉ C := fun hc ↦
    withPendant_isTreeEdge.2 ⟨mem_edgeSet_ofEnds _ _, C, hC, hc⟩
  obtain ⟨n, _, e, _, he, _, rfl⟩ := hC
  have h01 : e 0 ≠ e 1 := fun h ↦ Fin.zero_ne_one (he h)
  have h0 : e 0 ≠ 2 := fun h ↦ h2 ⟨0, h⟩
  have h1 : e 1 ≠ 2 := fun h ↦ h2 ⟨1, h⟩
  have cover : ∀ a b x : Fin 3, a ≠ b → a ≠ 2 → b ≠ 2 → x ∈ ({0, 1} : Set (Fin 3)) →
      x = a ∨ x = b := by decide
  ext x
  constructor
  · intro hx
    have hx2 : x ≠ 2 := fun eq ↦ h2 (eq ▸ hx)
    fin_cases x <;> simp_all
  · intro hx
    obtain rfl | rfl := cover _ _ _ h01 h0 h1 hx
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma pendant_cactus : IsCactus withPendant := by
  refine ⟨⟨1, trivial⟩, ?_, fun _ _ _ hC hD _ _ ↦ (pendant_cycle_set hC).trans
    (pendant_cycle_set hD).symm⟩
  intro u _ v _
  have to_mid (a : Fin 3) : Relation.ReflTransGen withPendant.Adj a 1 := by
    fin_cases a
    · exact .single ⟨0, Or.inl rfl⟩
    · exact .refl
    · exact .single ⟨2, Or.inr rfl⟩
  let : Std.Symm withPendant.Adj := ⟨fun _ _ h ↦ h.symm⟩
  exact (to_mid u).trans (Std.Symm.symm _ _ (to_mid v))

-- Weights on the parallel edges are both 3, not 6. The pendant edge gets 6.
example : let w := (lambda_weighting withPendant pendant_cactus 6 (by norm_num)).val
    w ⟨0, mem_edgeSet_ofEnds _ 0⟩ = 3 ∧ w ⟨1, mem_edgeSet_ofEnds _ 1⟩ = 3 ∧
      w ⟨2, mem_edgeSet_ofEnds _ 2⟩ = 6 := by
  let w := lambda_weighting withPendant pendant_cactus 6 (by norm_num)
  have cycle : IsCycle withPendant (Set.range (![0, 1] : Fin 2 → Fin 3)) := by
    refine ⟨0, ![0, 1], ![0, 1], by decide, by decide, ?_, rfl⟩
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have half (j : Fin 3) (hj : j ∈ Set.range (![0, 1] : Fin 2 → Fin 3)) :
      w.val ⟨j, mem_edgeSet_ofEnds _ j⟩ = 3 := by
    calc _ = 6 / 2 := w.property.2 _ ⟨mem_edgeSet_ofEnds _ _, _, cycle, hj⟩
         _ = 3 := by norm_num
  exact ⟨half 0 ⟨0, rfl⟩, half 1 ⟨1, rfl⟩, w.property.1 _ withPendant_isTreeEdge⟩

end MathlibExtTest.Combinatorics.GraphWeightedCactus
