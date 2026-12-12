/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.QuotientSubcomplex

/-!
# Tests for quotient CW structures
-/

open Set Topology Topology.CWComplex Topology.CWComplex.Subcomplex

namespace MathlibExtTest.QuotientSubcomplex

universe u

local notation "U" => (univ : Set (Fin 3))

-- The discrete complex on three vertices, with the subcomplex consisting of vertices 0 and 1.
private def vertex (x : Fin 3) : cell U 0 := (⟨x, trivial⟩ : U)

private theorem cell_vertex (x : Fin 3) : openCell 0 (vertex x) = {x} := by
  rw [openCell_zero_eq_singleton]; rfl

private def two : Subcomplex U where
  carrier := {x | x ≠ 2}
  I n := {j | openCell n j ⊆ {x | x ≠ 2}}
  closed' := isClosed_discrete _
  union' := by
    rw [empty_union]; ext x; simp only [mem_iUnion, mem_ofPred_eq]; constructor
    · rintro ⟨_, j, h⟩; exact j.2 h
    · intro h; exact ⟨0, ⟨vertex x, by
        change openCell 0 (vertex x) ⊆ _
        rw [cell_vertex]; exact singleton_subset_iff.mpr h⟩,
        by rw [cell_vertex]; rfl⟩

private def collapse : C(Fin 3, Bool) := ⟨fun x ↦ decide (x = 2), continuous_of_discreteTopology⟩

-- Collapse two vertices to false and keep the third at true. These are genuinely different
-- cells in the resulting CW structure, and their characteristic maps take the stated values.
example : ∃ K : CWComplex (univ : Set Bool), letI := K
    ∃ i j : cell (univ : Set Bool) 0, i ≠ j ∧ map 0 i 0 = false ∧ map 0 j 0 = true := by
  have hs : Function.Surjective collapse := by
    rintro (_ | _); exacts [⟨0, by decide⟩, ⟨2, by decide⟩]
  have hq := (show IsOpenMap collapse from fun s _ ↦ isOpen_discrete _).isQuotientMap
    collapse.continuous hs
  have hk : ∀ x y, collapse x = collapse y ↔ x = y ∨ x ∈ two ∧ y ∈ two := by
    intro x y; change decide (x = 2) = decide (y = 2) ↔ x = y ∨ x ≠ 2 ∧ y ≠ 2
    by_cases hx : x = 2 <;> by_cases hy : y = 2 <;> simp_all [eq_comm]
  have hkeep : vertex 2 ∉ two.I 0 := by
    change ¬ openCell 0 (vertex 2) ⊆ {x | x ≠ 2}; simp [cell_vertex]
  obtain ⟨K, e, hmap, hpt, _⟩ := exists_quotientCWComplex two ⟨0, by change (0 : Fin 3) ≠ 2; decide⟩
    collapse hq hk
  let := K
  refine ⟨K, e 0 .vertex, e 0 (.kept (vertex 2) hkeep), ?_, hpt 0, hmap 0 _ hkeep 0⟩
  intro he; cases (e 0).injective he

-- Collapsing the 0-skeleton sends the boundary of every 1-disk to the new vertex, but not
-- its center. Use the given quotient topology; no regularity of the 1-cell is assumed.
example {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] (j : cell (univ : Set X) 1)
    (a : (skeleton (univ : Set X) 0 : Set X)) (q : C(X, Y)) (hq : IsQuotientMap q)
    (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ skeleton (univ : Set X) 0 ∧
      z ∈ skeleton (univ : Set X) 0) :
    ∃ K : CWComplex (univ : Set Y), letI := K
      ∃ j' : cell (univ : Set Y) 1, (∀ z ∈ Metric.sphere (0 : Fin 1 → ℝ) 1,
        map 1 j' z = q a) ∧ map 1 j' 0 ≠ q a := by
  let A := skeleton (univ : Set X) 0
  obtain ⟨K, e, hmap, _, _⟩ := exists_quotientCWComplex A a q hq hk
  let := K
  have ho := map_zero_mem_openCell 1 j
  have hnot : map 1 j 0 ∉ A :=
    (disjoint_skeleton_openCell (j := j) (by norm_num : (0 : ℕ∞) < (1 : ℕ))).notMem_of_mem_right ho
  have hj : j ∉ A.I 1 := fun h ↦ hnot (A.openCell_subset_of_mem h ho)
  refine ⟨K, e 1 (.kept j hj), fun z hz ↦ ?_, ?_⟩
  · rw [hmap, hk]; exact Or.inr ⟨cellFrontier_subset_skeleton 0 j ⟨z, hz, rfl⟩, a.2⟩
  · rw [hmap]; intro hqeq
    rcases (hk _ _).mp hqeq with he | ⟨hx, _⟩
    · exact hnot (he ▸ a.2)
    · exact hnot hx

-- The statement identifies the new skeleton with the image of the old one and supplies the
-- exact kernel on it. In particular the image carries the quotient topology, not just a bijection.
example {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] (A : Subcomplex (univ : Set X)) (a : A) (q : C(X, Y))
    (hq : IsQuotientMap q) (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A) (n : ℕ) :
    IsQuotientMap (fun x : (skeleton (univ : Set X) n : Set X) ↦
      (⟨q x, mem_image_of_mem q x.2⟩ : q '' (skeleton (univ : Set X) n : Set X))) := by
  obtain ⟨K, e, _, _, hs⟩ := exists_quotientCWComplex A a q hq hk
  exact (hs n).2.1

-- Use the actual quotient topology, without supplying any separation instance for the target.
-- The class of vertices 0 and 1 can be separated from the class of the surviving vertex 2.
example : let R := Setoid.ker collapse
    let q := Quotient.mk R
    q 0 = q 1 ∧ ∃ V W : Set (Quotient R), IsOpen V ∧ IsOpen W ∧ q 0 ∈ V ∧ q 2 ∈ W ∧
      Disjoint V W := by
  intro R q
  let f : C(Fin 3, Quotient R) := ⟨q, continuous_quotient_mk'⟩
  have hk : ∀ x z, f x = f z ↔ x = z ∨ x ∈ two ∧ z ∈ two := by
    intro x z; change Quotient.mk R x = Quotient.mk R z ↔ _
    rw [Quotient.eq]
    change decide (x = 2) = decide (z = 2) ↔ x = z ∨ x ≠ 2 ∧ z ≠ 2
    by_cases hx : x = 2 <;> by_cases hz : z = 2 <;> simp_all [eq_comm]
  have := quotientT4Space two f isQuotientMap_quotient_mk' hk
  have hne : q 0 ≠ q 2 := fun h ↦ by
    have he := Quotient.exact h
    change decide ((0 : Fin 3) = 2) = decide ((2 : Fin 3) = 2) at he
    contradiction
  exact ⟨Quotient.sound (show collapse 0 = collapse 1 by decide), t2_separation hne⟩

-- Installing the named data gives access to the standard skeleton API, not just to open cells.
-- This proves membership in the new skeleton using a representative in the old one.
example {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] (A : Subcomplex (univ : Set X)) (a : A) (q : C(X, Y))
    (hq : IsQuotientMap q) (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A) (n : ℕ) (y : Y) :
    letI := quotientCWComplex A a q hq hk
    letI := quotientT4Space A q hq hk
    y ∈ skeleton (univ : Set Y) n ↔ ∃ x ∈ skeleton (univ : Set X) n, q x = y := by
  let := quotientCWComplex A a q hq hk
  let := quotientT4Space A q hq hk
  change y ∈ (skeleton (univ : Set Y) n : Set Y) ↔ _
  rw [quotientCWComplex_skeleton A a q hq hk n]; rfl

-- The apex and the characteristic image of a surviving vertex compute without opening up the
-- witness used to choose the quotient CW structure.
example : let a : two := ⟨0, by change (0 : Fin 3) ≠ 2; decide⟩
    ∀ (hq : IsQuotientMap collapse)
      (hk : ∀ x z, collapse x = collapse z ↔ x = z ∨ x ∈ two ∧ z ∈ two)
      (h : vertex 2 ∉ two.I 0), letI := quotientCWComplex two a collapse hq hk
      map 0 (quotientCellEquiv two a collapse hq hk 0 .vertex) 0 ≠
        map 0 (quotientCellEquiv two a collapse hq hk 0 (.kept (vertex 2) h)) 0 := by
  intro a hq hk h
  let := quotientCWComplex two a collapse hq hk
  rw [quotientCellEquiv_vertex_map, quotientCellEquiv_kept_map]
  decide

end MathlibExtTest.QuotientSubcomplex
