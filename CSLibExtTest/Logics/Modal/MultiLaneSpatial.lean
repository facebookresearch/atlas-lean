/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MultiLaneSpatial
import Mathlib.Tactic.NormNum

/-! # Regression tests for multi-lane spatial logic -/

namespace Cslib.Modal.MLSL.Tests

private def snapshot : TrafficSnapshot 2 ℕ where
  positive := by decide
  res _ := {0}
  clm c := if c = 0 then {1} else ∅
  pos c := if c = 1 then 1 else 0
  speed _ := 0
  accel _ := 0
  disjoint c := by
    by_cases h : c = 0 <;> simp [h]
  res_nonempty _ := by simp
  clm_bound c := by
    by_cases h : c = 0 <;> simp [h]
  total_bound c := by
    by_cases h : c = 0 <;> simp [h]
  clm_adjacent c hc := by
    by_cases h : c = 0
    · exact ⟨0, 1, rfl, by simp [h]⟩
    · simp [h] at hc
  finite_changing := by
    refine (Set.finite_singleton (0 : ℕ)).subset ?_
    intro c hc
    by_contra h
    have hne : c ≠ 0 := fun e => h (Set.mem_singleton_iff.mpr e)
    simp [hne] at hc

-- Distinct owners can perceive different lengths of the same car.
private def sensor : Sensor 2 ℕ := fun owner _ _ =>
  if owner = 0 then ⟨2, by norm_num⟩ else ⟨1, by norm_num⟩

private def oneLane (l : Lane 2) (a b : ℝ) (h : a ≤ b) (owner : ℕ) : View 2 ℕ where
  lanes := {l}
  laneInterval := by simpa only [Finset.coe_singleton] using Set.ordConnected_singleton
  left := a
  right := b
  ordered := h
  owner := owner

private def allLanes (a b : ℝ) (h : a ≤ b) : View 2 ℕ where
  lanes := Finset.univ
  laneInterval := by simpa only [Finset.coe_univ] using Set.ordConnected_univ
  left := a
  right := b
  ordered := h
  owner := 0

private def twoLanes : View 2 ℕ where
  lanes := {0, 1}
  laneInterval := by
    have he : (({0, 1} : Finset (Lane 2)) : Set (Lane 2)) = Set.Icc 0 1 := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_Icc]
      constructor
      · rintro (rfl | rfl) <;> decide
      · intro hx
        have hle : x.val ≤ 1 := hx.2
        have hh : x.val = 0 ∨ x.val = 1 := by omega
        exact hh.imp Fin.ext Fin.ext
    rw [he]
    exact Set.ordConnected_Icc
  left := 0
  right := 2
  ordered := by norm_num
  owner := 0

private def noLanes : View 2 ℕ where
  lanes := ∅
  laneInterval := by simpa only [Finset.coe_empty] using Set.ordConnected_empty
  left := 0
  right := 2
  ordered := by norm_num
  owner := 0

private def reservedView : View 2 ℕ := oneLane 0 1 2 (by norm_num) 0
private def claimedView : View 2 ℕ := oneLane 1 1 2 (by norm_num) 0
private def wideView : View 2 ℕ := allLanes 0 2 (by norm_num)

private def emptyAssignment : Assignment 2 ℕ [] := fun v => nomatch v

private def exactLength (a : ℝ) : Formula 2 [] := .eq .length (.realConst a)
private def zeroWidth : Formula 2 [] := .eq .width (.laneConst 0)

example : (Formula.reserve .ego).Satisfies snapshot sensor reservedView emptyAssignment := by
  change reservedView.Reserved snapshot sensor 0
  refine ⟨by decide, by norm_num [reservedView, oneLane], by decide, ?_⟩
  change Set.Icc (1 : ℝ) 2 = Set.Icc 0 (0 + 2) ∩ Set.Icc 1 2
  ext x
  simp only [Set.mem_Icc, Set.mem_inter_iff, zero_add]
  exact ⟨fun hx => ⟨⟨le_trans (by norm_num) hx.1, hx.2⟩, hx⟩, And.right⟩

example : (Formula.claim .ego).Satisfies snapshot sensor claimedView emptyAssignment := by
  change claimedView.Claimed snapshot sensor 0
  refine ⟨by decide, by norm_num [claimedView, oneLane], by decide, ?_⟩
  change Set.Icc (1 : ℝ) 2 = Set.Icc 0 (0 + 2) ∩ Set.Icc 1 2
  ext x
  simp only [Set.mem_Icc, Set.mem_inter_iff, zero_add]
  exact ⟨fun hx => ⟨⟨le_trans (by norm_num) hx.1, hx.2⟩, hx⟩, And.right⟩

example : ¬ (Formula.claim .ego).Satisfies snapshot sensor reservedView emptyAssignment := by
  intro h
  change reservedView.Claimed snapshot sensor 0 at h
  have bad : (∅ : Finset (Lane 2)) = {0} := h.2.2.1
  exact Finset.empty_ne_singleton _ bad

example : ¬ (Formula.reserve .ego).Satisfies snapshot sensor claimedView emptyAssignment := by
  intro h
  change claimedView.Reserved snapshot sensor 0 at h
  have bad : (∅ : Finset (Lane 2)) = {1} := h.2.2.1
  exact Finset.empty_ne_singleton _ bad

example : ¬ (oneLane 0 0 2 (by norm_num) 1).Reserved snapshot sensor 0 := by
  intro h
  have ht : (2 : ℝ) ∈ (oneLane 0 0 2 (by norm_num) 1).extension := by
    change (2 : ℝ) ∈ Set.Icc 0 2
    exact ⟨by norm_num, le_rfl⟩
  have clipped := h.2.2.2 ▸ ht
  change (2 : ℝ) ∈ Set.Icc 0 (0 + 1) ∩ Set.Icc 0 2 at clipped
  have bound : (2 : ℝ) ≤ 0 + 1 := clipped.1.2
  norm_num at bound

example : ¬ (oneLane 0 1 1 le_rfl 0).Reserved snapshot sensor 0 := by
  intro h
  exact (lt_irrefl (1 : ℝ)) h.2.1

example : ¬ wideView.Reserved snapshot sensor 0 := by
  intro h
  have bad : (3 : ℕ) = 1 := h.1
  omega

example : ¬ noLanes.Claimed snapshot sensor 0 := by
  intro h
  have bad : (0 : ℕ) = 1 := h.1
  omega

-- Width is three even though the greatest lane index is two; addition is not modulo three.
example : (Formula.eq .width (.addLane (.laneConst 2) (.laneConst 1))).Satisfies
    snapshot sensor wideView emptyAssignment := rfl

example : ¬ (Formula.eq .width (.laneConst 0)).Satisfies
    snapshot sensor wideView emptyAssignment := by
  change ¬ (3 : ℕ) = 0
  decide

example : (Formula.horizontal (exactLength 0) (exactLength 2)).Satisfies
    snapshot sensor wideView emptyAssignment := by
  change ∃ A B, wideView.HorizontalChop A B ∧ A.right - A.left = 0 ∧ B.right - B.left = 2
  refine ⟨allLanes 0 0 le_rfl, wideView, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · change (0 : ℝ) - 0 = 0
    norm_num
  · change (2 : ℝ) - 0 = 2
    norm_num

example : ¬ (Formula.horizontal (exactLength 2) (exactLength 2)).Satisfies
    snapshot sensor wideView emptyAssignment := by
  change ¬ ∃ A B, wideView.HorizontalChop A B ∧ A.right - A.left = 2 ∧ B.right - B.left = 2
  rintro ⟨A, B, ⟨_, _, _, _, ha, hcut, hb⟩, hA, hB⟩
  change A.left = 0 at ha
  change B.right = 2 at hb
  have hright : A.right = 2 := by simpa only [ha, sub_zero] using hA
  rw [← hcut, hright, hb, sub_self] at hB
  norm_num at hB

example : Formula.Satisfies snapshot sensor
    (.vertical zeroWidth (.eq .width (.addLane (.laneConst 2) (.laneConst 1))))
    wideView emptyAssignment := by
  refine ⟨noLanes, wideView, ?_, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact Finset.empty_union _
  · exact Finset.disjoint_empty_left _
  · intro a h _ _
    exact (Finset.notMem_empty a h).elim

private def lowerView : View 2 ℕ := oneLane 0 0 2 (by norm_num) 0
private def upperView : View 2 ℕ := oneLane 1 0 2 (by norm_num) 0

private theorem splitTwo : twoLanes.VerticalChop lowerView upperView := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, ?_⟩
  intro a ha b hb
  have ha' : a = 0 := Finset.mem_singleton.mp ha
  have hb' : b = 1 := Finset.mem_singleton.mp hb
  subst a b
  decide

-- These two pieces cover exactly the whole view. Reversing them fails only because of order.
example : ¬ twoLanes.VerticalChop upperView lowerView := by
  rintro ⟨_, _, _, _, _, _, _, _, ordered⟩
  have bad : (1 : Lane 2) < 0 := ordered 1 (Finset.mem_singleton_self _) 0
    (Finset.mem_singleton_self _)
  exact (by decide : ¬ (1 : Lane 2) < 0) bad

-- Reservation must be tested below the claim, not the other way around.
private theorem reserveBelowClaim : Formula.Satisfies snapshot sensor
    (.vertical (.reserve .ego) (.claim .ego)) twoLanes emptyAssignment := by
  refine ⟨lowerView, upperView, splitTwo, ?_, ?_⟩
  · refine ⟨by decide, by norm_num [lowerView, oneLane], by decide, ?_⟩
    change Set.Icc (0 : ℝ) 2 = Set.Icc 0 (0 + 2) ∩ Set.Icc 0 2
    rw [zero_add, Set.inter_self]
  · refine ⟨by decide, by norm_num [upperView, oneLane], by decide, ?_⟩
    change Set.Icc (0 : ℝ) 2 = Set.Icc 0 (0 + 2) ∩ Set.Icc 0 2
    rw [zero_add, Set.inter_self]

example : ¬ lowerView.HorizontalChop (oneLane 0 0 0 le_rfl 1) lowerView := by
  rintro ⟨_, _, owner, _, _, _, _⟩
  change (1 : ℕ) = 0 at owner
  omega

-- A car binder extends the assignment; a nested lane binder must retain that car.
private def scopedCar : Formula 2 [] :=
  .all .car (.all .lane (.eq (.var (.there .here)) .ego))

example : ¬ scopedCar.Satisfies snapshot sensor wideView emptyAssignment := by
  intro h
  have he := h 1 (0 : Lane 2)
  change (1 : ℕ) = 0 at he
  omega

example : Formula.Satisfies snapshot sensor
    (.all .lane (.eq (.var .here) (.addLane (.laneConst 0) (.var .here))))
    wideView emptyAssignment := by
  intro i
  change i.val = 0 + i.val
  omega

example : ¬ Formula.Satisfies snapshot sensor (.vertical (.claim .ego) (.reserve .ego))
    twoLanes emptyAssignment := by
  rintro ⟨A, B, ⟨_, _, _, _, ownerA, _, _, _, ordered⟩, ha, hb⟩
  change A.Claimed snapshot sensor A.owner at ha
  change B.Reserved snapshot sensor B.owner at hb
  change A.owner = 0 at ownerA
  rw [ownerA] at ha
  have ha' : (1 : Lane 2) ∈ A.lanes := by
    obtain ⟨a, haL⟩ := Finset.card_eq_one.mp ha.1
    have haMem : a ∈ A.lanes := haL.symm ▸ Finset.mem_singleton_self a
    have haClaim := Finset.mem_inter.mp (ha.2.2.1.symm ▸ haMem)
    have heq : a = 1 := Finset.mem_singleton.mp haClaim.1
    exact heq ▸ haMem
  have hb' : (0 : Lane 2) ∈ B.lanes := by
    have hk := Finset.card_eq_one.mp hb.1
    obtain ⟨b, hbL⟩ := hk
    have hbMem : b ∈ B.lanes := hbL.symm ▸ Finset.mem_singleton_self b
    have hbRes := Finset.mem_inter.mp (hb.2.2.1.symm ▸ hbMem)
    have heq : b = 0 := Finset.mem_singleton.mp hbRes.1
    exact heq ▸ hbMem
  exact (by decide : ¬ (1 : Lane 2) < 0) (ordered 1 ha' 0 hb')

example : Satisfiable (.vertical (.reserve .ego) (.claim .ego) : Formula 2 []) :=
  ⟨sensor, snapshot, twoLanes, emptyAssignment, reserveBelowClaim⟩

example : ¬ Satisfiable (.bot : Formula 2 []) := by
  rintro ⟨_, _, _, _, h⟩
  exact h

-- Reservation and length two, written using the formula's implication and falsity basis.
private def reserveLengthTwo : Formula 2 [] :=
  .imp (.imp (.reserve .ego) (.imp (exactLength 2) .bot)) .bot

example : Satisfiable reserveLengthTwo := by
  refine ⟨sensor, snapshot, lowerView, emptyAssignment, ?_⟩
  intro h
  apply h
  · change lowerView.Reserved snapshot sensor 0
    refine ⟨by decide, by norm_num [lowerView, oneLane], by decide, ?_⟩
    change Set.Icc (0 : ℝ) 2 = Set.Icc 0 (0 + 2) ∩ Set.Icc 0 2
    rw [zero_add, Set.inter_self]
  · change (2 : ℝ) - 0 = 2
    norm_num

private def unitSensor : Sensor 2 ℕ := fun _ _ _ => ⟨1, by norm_num⟩

-- No snapshot or view can make the same formula true for the unit-length sensor.
example : ¬ ∃ S : TrafficSnapshot 2 ℕ, ∃ V : View 2 ℕ, ∃ ρ : Assignment 2 ℕ [],
    reserveLengthTwo.Satisfies S unitSensor V ρ := by
  rintro ⟨S, V, ρ, h⟩
  apply h
  intro hres hlen
  change V.Reserved S unitSensor V.owner at hres
  change V.right - V.left = (2 : ℝ) at hlen
  have left_mem : V.left ∈ V.extension := ⟨le_rfl, V.ordered⟩
  have right_mem : V.right ∈ V.extension := ⟨V.ordered, le_rfl⟩
  have left_clipped := hres.2.2.2 ▸ left_mem
  have right_clipped := hres.2.2.2 ▸ right_mem
  have hlo : S.pos V.owner ≤ V.left := left_clipped.1.1
  have hhi : V.right ≤ S.pos V.owner + 1 := right_clipped.1.2
  have bound : V.right - V.left ≤ (1 : ℝ) := calc
    V.right - V.left ≤ S.pos V.owner + 1 - V.left := sub_le_sub_right hhi _
    _ ≤ V.left + 1 - V.left := by
      rw [add_comm (S.pos V.owner) 1, add_comm V.left 1]
      exact sub_le_sub_right (add_le_add_right hlo 1) _
    _ = 1 := by rw [add_comm V.left]; simp
  rw [hlen] at bound
  norm_num at bound

example : ¬ (oneLane 0 0 1 (by norm_num) 0).Reserved snapshot sensor 1 := by
  intro h
  have ha : (0 : ℝ) ∈ (oneLane 0 0 1 (by norm_num) 0).extension := by
    change (0 : ℝ) ∈ Set.Icc 0 1
    exact ⟨le_rfl, by norm_num⟩
  have clipped := h.2.2.2 ▸ ha
  have bound : (1 : ℝ) ≤ 0 := clipped.1.1
  norm_num at bound

example : ¬ Formula.Satisfies snapshot sensor (.all .real (.eq (.var .here) (.realConst 0)))
    wideView emptyAssignment := by
  intro h
  have hz : (-1 : ℝ) = 0 := h (-1)
  norm_num at hz

example : ¬ Formula.Satisfies snapshot sensor
    (.all .lane (.imp (.eq (.var .here) (.laneConst 2)) .bot)) wideView emptyAssignment := by
  intro h
  exact h (2 : Lane 2) rfl

-- Two empty lane sets cannot cover a view with three lanes.
example : ¬ (Formula.vertical zeroWidth zeroWidth).Satisfies snapshot sensor wideView
    emptyAssignment := by
  rintro ⟨A, B, ⟨_, _, _, _, _, _, hcover, _, _⟩, hA, hB⟩
  change A.lanes.card = 0 at hA
  change B.lanes.card = 0 at hB
  rw [Finset.card_eq_zero.mp hA, Finset.card_eq_zero.mp hB, Finset.empty_union] at hcover
  have h0 : (0 : Lane 2) ∈ wideView.lanes := Finset.mem_univ _
  rw [← hcover] at h0
  exact Finset.notMem_empty _ h0

-- The width of a full view is greater than every lane index on the road.
example : (Formula.all .lane (.imp (.eq (.var .here) .width) .bot)).Satisfies
    snapshot sensor wideView emptyAssignment := by
  intro i h
  change i.val = wideView.lanes.card at h
  have hc : wideView.lanes.card = 3 := rfl
  have hi := i.isLt
  omega

-- With no lanes no car is visible, yet the quantifier still includes car 1.
example : ¬ (Formula.all .car (.eq (.var .here) .ego)).Satisfies snapshot sensor noLanes
    emptyAssignment := by
  intro h
  have h1 := h 1
  change (1 : ℕ) = 0 at h1
  omega

-- A horizontal chop keeps every lane, even in a point subview.
example : ¬ (Formula.horizontal zeroWidth (.imp .bot .bot)).Satisfies snapshot sensor wideView
    emptyAssignment := by
  rintro ⟨A, B, ⟨hlanes, _, _, _, _, _, _⟩, hA, _⟩
  change A.lanes.card = 0 at hA
  have hc : wideView.lanes.card = 3 := rfl
  rw [hlanes] at hA
  omega

-- A vertical chop cannot shrink the real interval.
example : ¬ (Formula.vertical (exactLength 0) (.imp .bot .bot)).Satisfies snapshot sensor
    wideView emptyAssignment := by
  rintro ⟨A, B, ⟨hl, _, hr, _, _, _, _, _, _⟩, hA, _⟩
  change A.right - A.left = 0 at hA
  rw [hl, hr] at hA
  change (2 : ℝ) - 0 = 0 at hA
  norm_num at hA

example : ¬ noLanes.Reserved snapshot sensor 0 := by
  intro h
  have bad : (0 : ℕ) = 1 := h.1
  omega

example : ¬ (oneLane 1 1 1 le_rfl 0).Claimed snapshot sensor 0 := by
  intro h
  exact (lt_irrefl (1 : ℝ)) h.2.1

-- A claim cannot skip the lane next to its reservation.
example (S : TrafficSnapshot 2 ℕ) (c : ℕ) (hr : S.res c = {0}) (hc : S.clm c = {2}) : False := by
  obtain ⟨l, r, hlr, hu⟩ := S.clm_adjacent c (by rw [hc]; exact Finset.singleton_nonempty _)
  rw [hr, hc] at hu
  have key : ∀ l r : Lane 2, l.val + 1 = r.val →
      ({0} ∪ {2} : Finset (Lane 2)) ≠ {l, r} := by decide
  exact key l r hlr hu

end Cslib.Modal.MLSL.Tests
