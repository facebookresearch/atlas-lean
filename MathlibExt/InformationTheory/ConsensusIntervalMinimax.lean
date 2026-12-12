/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Minimax estimation from intervals of which only a quota must be correct.**
A real value is possible exactly when it lies in at least $k>0$ of the reported intervals.
If any value is possible, its smallest and largest possible values exist, even when the
possible set is disconnected. The smallest is a feasible reported left endpoint and the
largest a feasible right endpoint. For positive under- and overestimate prices, the unique
minimax action divides the span in their ratio; the theorem gives its worst loss and the
exact worst loss of every other action. Inconsistent intervals may be present.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.3, pp. 561–562 (minimax risk).
Proved here: the feasible endpoint characterization and the asymmetric minimax decision.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem consensus_interval_minimax {I : Type*} [Fintype I] (l r : I → ℝ) (k : ℕ)
    (hk : 0 < k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let F := {x : ℝ | k ≤ (univ.filter fun i => l i ≤ x ∧ x ≤ r i).card}
    let L := fun d x : ℝ => max (a*(x-d)) (b*(d-x))
    F.Nonempty → ∃ i j, IsLeast F (l i) ∧ IsGreatest F (r j) ∧
      (let c := (a*r j+b*l i)/(a+b)
       let V := a*b*(r j-l i)/(a+b)
       ∀ d, IsGreatest (L d '' F) (max (a*(r j-d)) (b*(d-l i))) ∧
         V ≤ max (a*(r j-d)) (b*(d-l i)) ∧ (max (a*(r j-d)) (b*(d-l i))=V ↔ d=c)) := by
  classical
  intro F L non
  have bracket (x : ℝ) (hx : x ∈ F) :
      (∃ i, l i ∈ F ∧ l i ≤ x) ∧ ∃ j, r j ∈ F ∧ x ≤ r j := by
    let S := univ.filter fun i => l i ≤ x ∧ x ≤ r i
    have card : k ≤ S.card := hx
    have ne := card_pos.mp (hk.trans_le card)
    obtain ⟨i,hi,top⟩ := exists_max_image S l ne
    obtain ⟨j,hj,bot⟩ := exists_min_image S r ne
    have spec z : z ∈ S ↔ l z ≤ x ∧ x ≤ r z := by simp [S]
    have li := (spec i).mp hi; have rj := (spec j).mp hj
    refine ⟨⟨i,?_,li.1⟩,j,?_,rj.2⟩
    · apply card.trans (card_le_card ?_); intro z hz
      exact mem_filter.mpr ⟨mem_univ _,top z hz,li.1.trans ((spec z).mp hz).2⟩
    · apply card.trans (card_le_card ?_); intro z hz
      exact mem_filter.mpr ⟨mem_univ _,((spec z).mp hz).1.trans rj.2,bot z hz⟩
  obtain ⟨x,hx⟩ := non; obtain ⟨⟨i,hi,_⟩,⟨j,hj,_⟩⟩ := bracket x hx
  let A := univ.filter fun i => l i ∈ F; let B := univ.filter fun j => r j ∈ F
  obtain ⟨u,hu,small⟩ := exists_min_image A l ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨v,hv,big⟩ := exists_max_image B r ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have low : IsLeast F (l u) := by
    refine ⟨(mem_filter.mp hu).2,?_⟩; intro y hy; obtain ⟨i,ok,le⟩ := (bracket y hy).1
    exact (small i (mem_filter.mpr ⟨mem_univ _,ok⟩)).trans le
  have high : IsGreatest F (r v) := by
    refine ⟨(mem_filter.mp hv).2,?_⟩; intro y hy; obtain ⟨j,ok,le⟩ := (bracket y hy).2
    exact le.trans (big j (mem_filter.mpr ⟨mem_univ _,ok⟩))
  refine ⟨u,v,low,high,?_⟩; intro c V d
  have den := add_pos ha hb
  have ca : a*(r v-c)=V := by dsimp only [c,V]; field_simp; ring
  have cb : b*(c-l u)=V := by dsimp only [c,V]; field_simp; ring
  have bound (x) (h : x ∈ F) : L d x ≤ max (a*(r v-d)) (b*(d-l u)) :=
    max_le_max (mul_le_mul_of_nonneg_left (sub_le_sub_right (high.2 h) _) ha.le)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (low.2 h) _) hb.le)
  refine ⟨⟨?_,fun _ ⟨y,hy,eq⟩ => eq ▸ bound y hy⟩,?_,?_⟩
  · rcases le_total (a*(r v-d)) (b*(d-l u)) with h|h
    · refine ⟨l u,low.1,le_antisymm (bound _ low.1) ?_⟩; rw [max_eq_right h]; exact le_max_right _ _
    · refine ⟨r v,high.1,le_antisymm (bound _ high.1) ?_⟩; rw [max_eq_left h]; exact le_max_left _ _
  · rcases le_total d c with h|h
    · exact (ca ▸ mul_le_mul_of_nonneg_left (sub_le_sub_left h _) ha.le).trans (le_max_left _ _)
    · exact (cb ▸ mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hb.le).trans (le_max_right _ _)
  · constructor
    · intro eq; have lo := (le_max_left _ _).trans eq.le; have hi := (le_max_right _ _).trans eq.le
      rw [←ca] at lo; rw [←cb] at hi
      exact le_antisymm (by linarith only [(mul_le_mul_iff_right₀ hb).mp hi])
        (by linarith only [(mul_le_mul_iff_right₀ ha).mp lo])
    · rintro rfl; rw [ca,cb,max_self]

end InformationTheory
