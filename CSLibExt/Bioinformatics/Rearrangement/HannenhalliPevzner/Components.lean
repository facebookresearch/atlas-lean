/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Diagram
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Hurdles
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Chords

/-!
# Components of the overlap graph as sets of positions

The component of a gray edge `t` in the overlap graph of `HannenhalliPevznerWanted` is the set of
gray edges reachable from it by overlaps. This module identifies it with the connected component of
the position `ep0 t` in the chord diagram of the gray matching (`mem_component_iff`), and its
`points` with the positions of that component (`mem_points_component_iff`), so that the results on
chord diagrams apply to the hurdles and fortresses of the statement.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

variable {n : ℕ} {π : List ℤ}

/-- The index of the gray edge through the position `x`. -/
def chd (n : ℕ) (π : List ℤ) (x : ℕ) : ℕ := img n π x / 2

theorem chd_le (h : SValid n π) {x : ℕ} (hx : x < 2 * n + 2) : chd n π x ≤ n := by
  have := img_lt h hx
  unfold chd; omega

/-- The gray edge through the position `x`, as an element of `Fin (n + 1)`. -/
def chdF (n : ℕ) (π : List ℤ) (x : ℕ) : Fin (n + 1) :=
  ⟨chd n π x % (n + 1), Nat.mod_lt _ n.succ_pos⟩

theorem chdF_val (h : SValid n π) {x : ℕ} (hx : x < 2 * n + 2) :
    (chdF n π x : ℕ) = chd n π x := by
  have := chd_le h hx
  unfold chdF; simp only
  exact Nat.mod_eq_of_lt (by omega)

theorem chd_ep0 (h : SValid n π) {t : ℕ} (ht : t ≤ n) : chd n π (ep0 n π t) = t := by
  unfold chd ep0
  rw [img_pos h (by omega)]; omega

theorem chd_ep1 (h : SValid n π) {t : ℕ} (ht : t ≤ n) : chd n π (ep1 n π t) = t := by
  unfold chd ep1
  rw [img_pos h (by omega)]; omega

theorem gray_ep0 (h : SValid n π) {t : ℕ} (ht : t ≤ n) : gray n π (ep0 n π t) = ep1 n π t := by
  unfold gray ep0 ep1
  rw [img_pos h (by omega)]
  congr 1
  rw [blk_eq]; split_ifs <;> omega

theorem gray_ep1 (h : SValid n π) {t : ℕ} (ht : t ≤ n) : gray n π (ep1 n π t) = ep0 n π t := by
  unfold gray ep0 ep1
  rw [img_pos h (by omega)]
  congr 1
  rw [blk_eq]; split_ifs <;> omega

/-- Every position is an end of the gray edge through it. -/
theorem pos_eq_ep (h : SValid n π) {x : ℕ} (hx : x < 2 * n + 2) :
    (x = ep0 n π (chd n π x) ∧ gray n π x = ep1 n π (chd n π x)) ∨
      (x = ep1 n π (chd n π x) ∧ gray n π x = ep0 n π (chd n π x)) := by
  have ht := chd_le h hx
  have hi := img_lt h hx
  have hx' : pos n π (img n π x) = x := pos_img h hx
  by_cases hev : img n π x % 2 = 0
  · left
    have e : img n π x = 2 * chd n π x := by unfold chd; omega
    have hx0 : x = ep0 n π (chd n π x) := by
      unfold ep0; rw [← e]; exact hx'.symm
    exact ⟨hx0, (congrArg (gray n π) hx0).trans (gray_ep0 h ht)⟩
  · right
    have e : img n π x = 2 * chd n π x + 1 := by unfold chd; omega
    have hx1 : x = ep1 n π (chd n π x) := by
      unfold ep1; rw [← e]; exact hx'.symm
    exact ⟨hx1, (congrArg (gray n π) hx1).trans (gray_ep1 h ht)⟩

theorem chd_gray (h : SValid n π) {x : ℕ} (hx : x < 2 * n + 2) :
    chd n π (gray n π x) = chd n π x := by
  rcases pos_eq_ep h hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, chd_ep1 h (chd_le h hx)]
  · rw [h2, chd_ep0 h (chd_le h hx)]

theorem clo_eq (h : SValid n π) {x : ℕ} (hx : x < 2 * n + 2) :
    clo (gray n π) x = min (ep0 n π (chd n π x)) (ep1 n π (chd n π x)) := by
  unfold clo
  rcases pos_eq_ep h hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, ← h1]
  · rw [h2, ← h1, min_comm]

theorem chi_eq (h : SValid n π) {x : ℕ} (hx : x < 2 * n + 2) :
    chi (gray n π) x = max (ep0 n π (chd n π x)) (ep1 n π (chd n π x)) := by
  unfold chi
  rcases pos_eq_ep h hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, ← h1]
  · rw [h2, ← h1, max_comm]

/-- Overlap of chords at positions is overlap of gray edges. -/
theorem covl_iff_overlap (h : SValid n π) {x y : ℕ} (hx : x < 2 * n + 2) (hy : y < 2 * n + 2) :
    COvl (gray n π) x y ↔ Overlap n π (chdF n π x) (chdF n π y) := by
  unfold COvl Overlap IsNontrivial
  rw [clo_eq h hx, clo_eq h hy, chi_eq h hx, chi_eq h hy]
  have e1 := chdF_val h hx
  have e2 := chdF_val h hy
  simp only [left, right, e1, e2, ep0, ep1]
  constructor
  · intro hc; refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨-, -, hc⟩; omega

theorem chdF_ep0 (h : SValid n π) (t : Fin (n + 1)) : chdF n π (ep0 n π t) = t := by
  apply Fin.ext
  rw [chdF_val h (ep0_lt h (by omega)), chd_ep0 h (by omega)]

theorem chdF_ep1 (h : SValid n π) (t : Fin (n + 1)) : chdF n π (ep1 n π t) = t := by
  apply Fin.ext
  rw [chdF_val h (ep1_lt h (by omega)), chd_ep1 h (by omega)]

theorem chdF_gray (h : SValid n π) {x : ℕ} (hx : x < 2 * n + 2) :
    chdF n π (gray n π x) = chdF n π x := by
  apply Fin.ext
  rw [chdF_val h ((matching_gray h).lt x hx), chdF_val h hx, chd_gray h hx]

theorem mem_component {t s : Fin (n + 1)} :
    s ∈ component n π t ↔ Relation.ReflTransGen (Overlap n π) t s := by
  classical
  unfold component
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The component of a gray edge is the connected component of its position. -/
theorem mem_component_iff (h : SValid n π) (t s : Fin (n + 1)) :
    s ∈ component n π t ↔ Conn (2 * n + 2) (gray n π) (ep0 n π t) (ep0 n π s) := by
  rw [mem_component]
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail s' s'' _ hs ih =>
      refine ih.trans (Conn.adj ⟨ep0_lt h (by omega), ep0_lt h (by omega), Or.inr ?_⟩)
      rw [covl_iff_overlap h (ep0_lt h (by omega)) (ep0_lt h (by omega)), chdF_ep0 h,
        chdF_ep0 h]
      exact hs
  · intro hc
    have key : ∀ y, Conn (2 * n + 2) (gray n π) (ep0 n π t) y →
        Relation.ReflTransGen (Overlap n π) (chdF n π (ep0 n π t)) (chdF n π y) := by
      intro y hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q _ hs ih =>
        obtain ⟨hpN, hqN, hs'⟩ := hs
        rcases hs' with rfl | hov
        · rw [chdF_gray h hpN]; exact ih
        · exact ih.tail ((covl_iff_overlap h hpN hqN).mp hov)
    have := key _ hc
    rwa [chdF_ep0, chdF_ep0] at this

/-- The positions of the component of a gray edge. -/
theorem mem_points_component_iff (h : SValid n π) (t : Fin (n + 1)) (x : ℕ) :
    x ∈ points n π (component n π t) ↔
      x < 2 * n + 2 ∧ Conn (2 * n + 2) (gray n π) (ep0 n π t) x := by
  unfold points
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨s, hs, hx⟩
    rw [mem_component_iff h] at hs
    have hsN : (s : ℕ) ≤ n := Nat.lt_succ_iff.mp s.2
    have hl : left n π s = ep0 n π s ∨ left n π s = ep1 n π s := by
      unfold left ep0 ep1; omega
    have hr : right n π s = ep0 n π s ∨ right n π s = ep1 n π s := by
      unfold right ep0 ep1; omega
    have hs1 : Conn (2 * n + 2) (gray n π) (ep0 n π t) (ep1 n π s) := by
      rw [← gray_ep0 h hsN]
      exact hs.partner' (matching_gray h) (ep0_lt h hsN)
    have hsN' : ep1 n π s < 2 * n + 2 := ep1_lt h hsN
    rcases hx with rfl | rfl
    · rcases hl with e | e <;> rw [e]
      · exact ⟨ep0_lt h hsN, hs⟩
      · exact ⟨hsN', hs1⟩
    · rcases hr with e | e <;> rw [e]
      · exact ⟨ep0_lt h hsN, hs⟩
      · exact ⟨hsN', hs1⟩
  · rintro ⟨hx, hc⟩
    refine ⟨chdF n π x, ?_, ?_⟩
    · rw [mem_component_iff h]
      have key : ∀ y, Conn (2 * n + 2) (gray n π) (ep0 n π t) y →
          Conn (2 * n + 2) (gray n π) (ep0 n π t) (ep0 n π (chdF n π y)) := by
        intro y hy
        have hyN := hy.lt (ep0_lt h (by omega))
        rcases pos_eq_ep h hyN with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have : ep0 n π (chdF n π y) = y := by rw [chdF_val h hyN]; exact e1.symm
          rw [this]; exact hy
        · have : ep0 n π (chdF n π y) = gray n π y := by rw [chdF_val h hyN]; exact e2.symm
          rw [this]; exact hy.partner' (matching_gray h) hyN
      exact key x hc
    · have hl : left n π (chdF n π x) = min (ep0 n π (chd n π x)) (ep1 n π (chd n π x)) := by
        unfold left ep0 ep1; rw [chdF_val h hx]
      have hr : right n π (chdF n π x) = max (ep0 n π (chd n π x)) (ep1 n π (chd n π x)) := by
        unfold right ep0 ep1; rw [chdF_val h hx]
      rcases pos_eq_ep h hx with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [hl, hr]; omega
      · rw [hl, hr]; omega

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
