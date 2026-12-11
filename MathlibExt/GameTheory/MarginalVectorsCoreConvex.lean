/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BondarevaShapley
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Marginal vectors in the core imply convexity

A normalized transferable-utility game on a finite nonempty player set is convex
(supermodular) when the marginal vector of every arrival order is a core allocation.
Given two coalitions, the core inequality for the first coalition is evaluated at the
arrival order that lists the intersection, then the one-sided differences, then all
remaining players; the marginal contributions telescope over initial segments of the
order, which yields the supermodularity inequality.

Source: Hans Peters, *Game Theory: A Multi-Leveled Approach*, second edition, Springer (2015),
chapter 18, §18.2, Definition 18.4 and the proof of Theorem 18.6(b), pp. 329–331,
https://doi.org/10.1007/978-3-662-46950-7_18.
-/

open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted

namespace MathlibExt.GameTheory.MarginalVectorsCoreConvexWanted

/-- Players strictly before position `k` in the arrival order `σ`. -/
private def initSeg {Player : Type*} [Fintype Player]
    (σ : Fin (Fintype.card Player) ≃ Player) (k : ℕ) : Finset Player :=
  Finset.univ.filter (fun j => (σ.symm j).val < k)

/-- No player arrives before position `0`. -/
private theorem initSeg_zero {Player : Type*} [Fintype Player]
    (σ : Fin (Fintype.card Player) ≃ Player) : initSeg σ 0 = ∅ := by
  ext j
  simp [initSeg]

/-- Players before position `k + 1` are the player at `k` plus those before `k`. -/
private theorem initSeg_succ {Player : Type*} [Fintype Player] [DecidableEq Player]
    (σ : Fin (Fintype.card Player) ≃ Player) (k : ℕ) (hk : k < Fintype.card Player) :
    initSeg σ (k + 1) = insert (σ ⟨k, hk⟩) (initSeg σ k) := by
  ext j
  simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hlt
    have hcases : (σ.symm j).val < k ∨ (σ.symm j).val = k := by omega
    cases hcases with
    | inl h => exact Or.inr h
    | inr h =>
      left
      have h2 : σ.symm j = ⟨k, hk⟩ := Fin.ext_iff.mpr h
      calc j = σ (σ.symm j) := (Equiv.apply_symm_apply σ j).symm
        _ = σ ⟨k, hk⟩ := by rw [h2]
  · rintro (rfl | hlt)
    · rw [Equiv.symm_apply_apply]
      change k < k + 1
      omega
    · omega

/-- The player at position `k` does not arrive before `k`. -/
private theorem initSeg_notmem {Player : Type*} [Fintype Player]
    (σ : Fin (Fintype.card Player) ≃ Player) (k : ℕ) (hk : k < Fintype.card Player) :
    σ ⟨k, hk⟩ ∉ initSeg σ k := by
  intro h
  simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply] at h
  exact Nat.lt_irrefl k h

/-- Predecessors of the player at `k` are exactly the players before `k`. -/
private theorem pred_initSeg {Player : Type*} [Fintype Player]
    (σ : Fin (Fintype.card Player) ≃ Player) (k : ℕ) (hk : k < Fintype.card Player) :
    {j : Player | σ.symm j < σ.symm (σ ⟨k, hk⟩)} = ↑(initSeg σ k) := by
  rw [Equiv.symm_apply_apply]
  ext j
  simp [initSeg, Fin.lt_def]

/-- Marginal contributions telescope over initial segments of the arrival order. -/
private theorem sum_marg_initSeg {Player : Type*} [Fintype Player]
    (σ : Fin (Fintype.card Player) ≃ Player) (v : CoopGame Player) (k : ℕ) :
    ∑ i ∈ initSeg σ k, (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
      v.charFun {j | σ.symm j < σ.symm i})
      = v.charFun ↑(initSeg σ k) - v.charFun ∅ := by
  classical
  induction k with
  | zero =>
    have h0 : initSeg σ 0 = ∅ := initSeg_zero σ
    rw [h0, Finset.sum_empty, Finset.coe_empty, v.empty, sub_self]
  | succ k ih =>
    by_cases hkn : k < Fintype.card Player
    · have hins := initSeg_succ σ k hkn
      have hnotin := initSeg_notmem σ k hkn
      have hP : {j : Player | σ.symm j < σ.symm (σ ⟨k, hkn⟩)} = ↑(initSeg σ k) :=
        pred_initSeg σ k hkn
      have hinsSet : insert (σ ⟨k, hkn⟩) (↑(initSeg σ k) : Set Player)
          = ↑(initSeg σ (k + 1)) := by
        rw [hins, Finset.coe_insert]
      have hterm : v.charFun (insert (σ ⟨k, hkn⟩)
            {j : Player | σ.symm j < σ.symm (σ ⟨k, hkn⟩)}) -
          v.charFun {j : Player | σ.symm j < σ.symm (σ ⟨k, hkn⟩)}
          = v.charFun ↑(initSeg σ (k + 1)) - v.charFun ↑(initSeg σ k) := by
        rw [hP, hinsSet]
      conv_lhs => rw [hins, Finset.sum_insert hnotin, ih]
      change (v.charFun (insert (σ ⟨k, hkn⟩)
          {j : Player | σ.symm j < σ.symm (σ ⟨k, hkn⟩)}) -
        v.charFun {j : Player | σ.symm j < σ.symm (σ ⟨k, hkn⟩)}) +
        (v.charFun ↑(initSeg σ k) - v.charFun ∅)
        = v.charFun ↑(initSeg σ (k + 1)) - v.charFun ∅
      rw [hterm]
      ring
    · have heq : initSeg σ (k + 1) = initSeg σ k := by
        ext j
        simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
        have hj := (σ.symm j).isLt
        constructor <;> intro h <;> omega
      rw [heq]
      exact ih

/-- Initial segments grow with the position bound. -/
private theorem initSeg_mono {Player : Type*} [Fintype Player]
    (σ : Fin (Fintype.card Player) ≃ Player) {a b : ℕ} (h : a ≤ b) :
    initSeg σ a ⊆ initSeg σ b := by
  intro j hj
  simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact Nat.lt_of_lt_of_le hj h

/-- Marginal contributions over a block between two positions give the worth difference. -/
private theorem sum_marg_sdiff {Player : Type*} [Fintype Player] [DecidableEq Player]
    (σ : Fin (Fintype.card Player) ≃ Player) (v : CoopGame Player) (a b : ℕ) (h : a ≤ b) :
    ∑ i ∈ (initSeg σ b) \ (initSeg σ a), (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
      v.charFun {j | σ.symm j < σ.symm i})
      = v.charFun ↑(initSeg σ b) - v.charFun ↑(initSeg σ a) := by
  have hsub : initSeg σ a ⊆ initSeg σ b := initSeg_mono σ h
  have hsd : ∑ i ∈ (initSeg σ b) \ (initSeg σ a), (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
      v.charFun {j | σ.symm j < σ.symm i}) + ∑ i ∈ initSeg σ a,
      (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
        v.charFun {j | σ.symm j < σ.symm i})
      = ∑ i ∈ initSeg σ b, (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
        v.charFun {j | σ.symm j < σ.symm i}) :=
    Finset.sum_sdiff hsub
  have ha := sum_marg_initSeg σ v a
  have hb := sum_marg_initSeg σ v b
  linarith

/-- Sorting a player into the first of four blocks containing them. -/
private def blockToFun {Player : Type*} [Fintype Player] [DecidableEq Player]
    (A B C D : Finset Player) (hunion : A ∪ B ∪ C ∪ D = Finset.univ) (j : Player) :
    ↥A ⊕ (↥B ⊕ (↥C ⊕ ↥D)) :=
  if hA : j ∈ A then Sum.inl ⟨j, hA⟩
  else if hB : j ∈ B then Sum.inr (Sum.inl ⟨j, hB⟩)
  else if hC : j ∈ C then Sum.inr (Sum.inr (Sum.inl ⟨j, hC⟩))
  else Sum.inr (Sum.inr (Sum.inr ⟨j, by
    have hj : j ∈ A ∪ B ∪ C ∪ D := by rw [hunion]; exact Finset.mem_univ j
    simp only [Finset.mem_union, hA, hB, hC, or_false, false_or] at hj
    exact hj⟩))

/-- Forgetting the block of a player in a sum of subtypes. -/
private def blockInvFun {Player : Type*} (A B C D : Finset Player) :
    ↥A ⊕ (↥B ⊕ (↥C ⊕ ↥D)) → Player :=
  Sum.elim Subtype.val (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val))

/-- Sorting then forgetting is the identity. -/
private theorem block_left_inv {Player : Type*} [Fintype Player] [DecidableEq Player]
    (A B C D : Finset Player) (hunion : A ∪ B ∪ C ∪ D = Finset.univ) (j : Player) :
    blockInvFun A B C D (blockToFun A B C D hunion j) = j := by
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> by_cases hC : j ∈ C <;>
    simp [blockToFun, blockInvFun, hA, hB, hC]

/-- Forgetting then sorting is the identity on disjoint blocks. -/
private theorem block_right_inv {Player : Type*} [Fintype Player] [DecidableEq Player]
    (A B C D : Finset Player) (hunion : A ∪ B ∪ C ∪ D = Finset.univ)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (s : ↥A ⊕ (↥B ⊕ (↥C ⊕ ↥D))) :
    blockToFun A B C D hunion (blockInvFun A B C D s) = s := by
  cases s with
  | inl a =>
    obtain ⟨val, mem⟩ := a
    simp [blockToFun, blockInvFun, mem]
  | inr s2 =>
    cases s2 with
    | inl b =>
      obtain ⟨val, mem⟩ := b
      have hnA : val ∉ A := Finset.disjoint_right.mp hAB mem
      simp [blockToFun, blockInvFun, hnA, mem]
    | inr s3 =>
      cases s3 with
      | inl c =>
        obtain ⟨val, mem⟩ := c
        have hnA : val ∉ A := Finset.disjoint_right.mp hAC mem
        have hnB : val ∉ B := Finset.disjoint_right.mp hBC mem
        simp [blockToFun, blockInvFun, hnA, hnB, mem]
      | inr d =>
        obtain ⟨val, mem⟩ := d
        have hnA : val ∉ A := Finset.disjoint_right.mp hAD mem
        have hnB : val ∉ B := Finset.disjoint_right.mp hBD mem
        have hnC : val ∉ C := Finset.disjoint_right.mp hCD mem
        simp [blockToFun, blockInvFun, hnA, hnB, hnC]

/-- The equivalence between players and the sum of the four blocks. -/
private def blockEquiv {Player : Type*} [Fintype Player] [DecidableEq Player]
    (A B C D : Finset Player) (hunion : A ∪ B ∪ C ∪ D = Finset.univ)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    Player ≃ ↥A ⊕ (↥B ⊕ (↥C ⊕ ↥D)) :=
  ⟨blockToFun A B C D hunion, blockInvFun A B C D,
    block_left_inv A B C D hunion,
    block_right_inv A B C D hunion hAB hAC hAD hBC hBD hCD⟩

/-- Applying the block equivalence sorts the player. -/
private theorem blockEquiv_apply {Player : Type*} [Fintype Player] [DecidableEq Player]
    {A B C D : Finset Player} {hunion : A ∪ B ∪ C ∪ D = Finset.univ}
    {hAB : Disjoint A B} {hAC : Disjoint A C} {hAD : Disjoint A D}
    {hBC : Disjoint B C} {hBD : Disjoint B D} {hCD : Disjoint C D} (j : Player) :
    blockEquiv A B C D hunion hAB hAC hAD hBC hBD hCD j
      = blockToFun A B C D hunion j := rfl

/-- A player in the first block sorts into the left summand. -/
private theorem blockToFun_of_mem_A {Player : Type*} [Fintype Player] [DecidableEq Player]
    {A B C D : Finset Player} {hunion : A ∪ B ∪ C ∪ D = Finset.univ}
    {j : Player} (hj : j ∈ A) :
    blockToFun A B C D hunion j = Sum.inl ⟨j, hj⟩ := by
  simp only [blockToFun, dite_eq_left hj]

/-- A player only in the second block sorts into the second summand. -/
private theorem blockToFun_of_mem_B {Player : Type*} [Fintype Player] [DecidableEq Player]
    {A B C D : Finset Player} {hunion : A ∪ B ∪ C ∪ D = Finset.univ}
    {j : Player} (hnA : j ∉ A) (hj : j ∈ B) :
    blockToFun A B C D hunion j = Sum.inr (Sum.inl ⟨j, hj⟩) := by
  simp only [blockToFun, dite_eq_right hnA, dite_eq_left hj]

/-- A player only in the third block sorts into the third summand. -/
private theorem blockToFun_of_mem_C {Player : Type*} [Fintype Player] [DecidableEq Player]
    {A B C D : Finset Player} {hunion : A ∪ B ∪ C ∪ D = Finset.univ}
    {j : Player} (hnA : j ∉ A) (hnB : j ∉ B) (hj : j ∈ C) :
    blockToFun A B C D hunion j = Sum.inr (Sum.inr (Sum.inl ⟨j, hj⟩)) := by
  simp only [blockToFun, dite_eq_right hnA, dite_eq_right hnB, dite_eq_left hj]

/-- A player in none of the first three blocks sorts into the last summand. -/
private theorem blockToFun_of_mem_D {Player : Type*} [Fintype Player] [DecidableEq Player]
    {A B C D : Finset Player} {hunion : A ∪ B ∪ C ∪ D = Finset.univ}
    {j : Player} (hnA : j ∉ A) (hnB : j ∉ B) (hnC : j ∉ C) :
    ∃ h : j ∈ D, blockToFun A B C D hunion j
      = Sum.inr (Sum.inr (Sum.inr ⟨j, h⟩)) := by
  have hjD : j ∈ D := by
    have hj : j ∈ A ∪ B ∪ C ∪ D := by rw [hunion]; exact Finset.mem_univ j
    simp only [Finset.mem_union, hnA, hnB, hnC, or_false, false_or] at hj
    exact hj
  exact ⟨hjD, by
    simp only [blockToFun, dite_eq_right hnA, dite_eq_right hnB, dite_eq_right hnC]⟩

/-- Enumerating each block by an initial segment of naturals. -/
private noncomputable def blockFinEquiv {Player : Type*}
    (A B C D : Finset Player) :
    ↥A ⊕ (↥B ⊕ (↥C ⊕ ↥D)) ≃ Fin A.card ⊕ (Fin B.card ⊕ (Fin C.card ⊕ Fin D.card)) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe A)).sumCongr
    ((Fintype.equivFinOfCardEq (Fintype.card_coe B)).sumCongr
      ((Fintype.equivFinOfCardEq (Fintype.card_coe C)).sumCongr
        (Fintype.equivFinOfCardEq (Fintype.card_coe D))))

/-- The block enumeration preserves the first summand. -/
private theorem blockFinEquiv_inl {Player : Type*}
    {A B C D : Finset Player} (x : ↥A) :
    blockFinEquiv A B C D (Sum.inl x)
      = Sum.inl ((Fintype.equivFinOfCardEq (Fintype.card_coe A)) x) := by
  simp only [blockFinEquiv, Equiv.sumCongr_apply, Sum.map_inl]

/-- The block enumeration preserves the second summand. -/
private theorem blockFinEquiv_inr_inl {Player : Type*}
    {A B C D : Finset Player} (x : ↥B) :
    blockFinEquiv A B C D (Sum.inr (Sum.inl x))
      = Sum.inr (Sum.inl ((Fintype.equivFinOfCardEq (Fintype.card_coe B)) x)) := by
  simp only [blockFinEquiv, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl]

/-- The block enumeration preserves the third summand. -/
private theorem blockFinEquiv_inr_inr_inl {Player : Type*}
    {A B C D : Finset Player} (x : ↥C) :
    blockFinEquiv A B C D (Sum.inr (Sum.inr (Sum.inl x)))
      = Sum.inr (Sum.inr (Sum.inl ((Fintype.equivFinOfCardEq (Fintype.card_coe C)) x))) := by
  simp only [blockFinEquiv, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl]

/-- The block enumeration preserves the last summand. -/
private theorem blockFinEquiv_inr_inr_inr {Player : Type*}
    {A B C D : Finset Player} (x : ↥D) :
    blockFinEquiv A B C D (Sum.inr (Sum.inr (Sum.inr x)))
      = Sum.inr (Sum.inr (Sum.inr ((Fintype.equivFinOfCardEq (Fintype.card_coe D)) x))) := by
  simp only [blockFinEquiv, Equiv.sumCongr_apply, Sum.map_inr]

/-- Concatenating four initial segments of naturals. -/
private def blockFinOrder (a b c d : ℕ) :
    Fin a ⊕ (Fin b ⊕ (Fin c ⊕ Fin d)) ≃ Fin (a + (b + (c + d))) :=
  (Equiv.sumCongr (Equiv.refl (Fin a))
    ((Equiv.sumCongr (Equiv.refl (Fin b)) finSumFinEquiv).trans finSumFinEquiv)).trans
    finSumFinEquiv

/-- Positions in the first concatenated block. -/
private theorem val_full_inl {a b c d n : ℕ} (h : a + (b + (c + d)) = n) (x : Fin a) :
    (((blockFinOrder a b c d).trans (finCongr h)) (Sum.inl x)).val = x.val := by
  simp only [Equiv.trans_apply, blockFinOrder, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.refl_apply, finSumFinEquiv_apply_left, Fin.val_castAdd, finCongr_apply_coe]

/-- Positions in the second concatenated block. -/
private theorem val_full_inr_inl {a b c d n : ℕ} (h : a + (b + (c + d)) = n) (y : Fin b) :
    (((blockFinOrder a b c d).trans (finCongr h)) (Sum.inr (Sum.inl y))).val
      = a + (y : ℕ) := by
  simp only [Equiv.trans_apply, blockFinOrder, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
    Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
    Fin.val_natAdd, finCongr_apply_coe]

/-- Positions in the third concatenated block. -/
private theorem val_full_inr_inr_inl {a b c d n : ℕ} (h : a + (b + (c + d)) = n) (z : Fin c) :
    (((blockFinOrder a b c d).trans (finCongr h)) (Sum.inr (Sum.inr (Sum.inl z)))).val
      = a + (b + (z : ℕ)) := by
  simp only [Equiv.trans_apply, blockFinOrder, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
    Fin.val_natAdd, finCongr_apply_coe]

/-- Positions in the last concatenated block. -/
private theorem val_full_inr_inr_inr {a b c d n : ℕ} (h : a + (b + (c + d)) = n) (w : Fin d) :
    (((blockFinOrder a b c d).trans (finCongr h)) (Sum.inr (Sum.inr (Sum.inr w)))).val
      = a + (b + (c + (w : ℕ))) := by
  simp only [Equiv.trans_apply, blockFinOrder, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, Fin.val_natAdd, finCongr_apply_coe]

/-- An arrival order listing four blocks of a partition in turn. -/
private theorem exists_arrival_order {Player : Type*} [Fintype Player]
    [DecidableEq Player] (A B C D : Finset Player)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hunion : A ∪ B ∪ C ∪ D = Finset.univ) :
    ∃ σ : Fin (Fintype.card Player) ≃ Player,
      (∀ j, (σ.symm j).val < A.card ↔ j ∈ A) ∧
      (∀ j, (σ.symm j).val < A.card + B.card ↔ j ∈ A ∪ B) ∧
      (∀ j, (σ.symm j).val < A.card + B.card + C.card ↔ j ∈ A ∪ B ∪ C) := by
  have hAB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hABC_D : Disjoint (A ∪ B ∪ C) D :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩
  have hcard : A.card + (B.card + (C.card + D.card)) = Fintype.card Player := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_univ] at h
    rw [Finset.card_union_of_disjoint hABC_D, Finset.card_union_of_disjoint hAB_C,
      Finset.card_union_of_disjoint hAB] at h
    omega
  set P := blockEquiv A B C D hunion hAB hAC hAD hBC hBD hCD with hPdef
  set R := blockFinEquiv A B C D with hRdef
  set Q := (blockFinOrder A.card B.card C.card D.card).trans (finCongr hcard) with hQdef
  set σ : Fin (Fintype.card Player) ≃ Player := Q.symm.trans (R.symm.trans P.symm) with hσdef
  have hcomp : ∀ j, σ.symm j = Q (R (P j)) := by
    intro j
    simp only [hσdef, Equiv.symm_trans_apply, Equiv.symm_symm]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro j
    rw [hcomp]
    constructor
    · intro hlt
      by_cases hjA : j ∈ A
      · exact hjA
      · exfalso
        by_cases hjB : j ∈ B
        · have hPj : P j = Sum.inr (Sum.inl ⟨j, hjB⟩) := by
            rw [hPdef, blockEquiv_apply, blockToFun_of_mem_B hjA hjB]
          rw [hPj, hRdef, blockFinEquiv_inr_inl, hQdef, val_full_inr_inl] at hlt
          omega
        · by_cases hjC : j ∈ C
          · have hPj : P j = Sum.inr (Sum.inr (Sum.inl ⟨j, hjC⟩)) := by
              rw [hPdef, blockEquiv_apply, blockToFun_of_mem_C hjA hjB hjC]
            rw [hPj, hRdef, blockFinEquiv_inr_inr_inl, hQdef,
              val_full_inr_inr_inl] at hlt
            omega
          · obtain ⟨hD, hPj'⟩ := blockToFun_of_mem_D hjA hjB hjC
            have hPj : P j = Sum.inr (Sum.inr (Sum.inr ⟨j, hD⟩)) := by
              rw [hPdef, blockEquiv_apply]
              exact hPj'
            rw [hPj, hRdef, blockFinEquiv_inr_inr_inr, hQdef,
              val_full_inr_inr_inr] at hlt
            omega
    · intro hjA
      have hPj : P j = Sum.inl ⟨j, hjA⟩ := by
        rw [hPdef, blockEquiv_apply, blockToFun_of_mem_A hjA]
      rw [hPj, hRdef, blockFinEquiv_inl, hQdef, val_full_inl]
      exact ((Fintype.equivFinOfCardEq (Fintype.card_coe A)) ⟨j, hjA⟩).isLt
  · intro j
    rw [hcomp]
    constructor
    · intro hlt
      by_cases hjA : j ∈ A
      · exact Finset.mem_union.mpr (Or.inl hjA)
      · by_cases hjB : j ∈ B
        · exact Finset.mem_union.mpr (Or.inr hjB)
        · exfalso
          by_cases hjC : j ∈ C
          · have hPj : P j = Sum.inr (Sum.inr (Sum.inl ⟨j, hjC⟩)) := by
              rw [hPdef, blockEquiv_apply, blockToFun_of_mem_C hjA hjB hjC]
            rw [hPj, hRdef, blockFinEquiv_inr_inr_inl, hQdef,
              val_full_inr_inr_inl] at hlt
            omega
          · obtain ⟨hD, hPj'⟩ := blockToFun_of_mem_D hjA hjB hjC
            have hPj : P j = Sum.inr (Sum.inr (Sum.inr ⟨j, hD⟩)) := by
              rw [hPdef, blockEquiv_apply]
              exact hPj'
            rw [hPj, hRdef, blockFinEquiv_inr_inr_inr, hQdef,
              val_full_inr_inr_inr] at hlt
            omega
    · intro hj
      rw [Finset.mem_union] at hj
      cases hj with
      | inl hjA =>
        have hPj : P j = Sum.inl ⟨j, hjA⟩ := by
          rw [hPdef, blockEquiv_apply, blockToFun_of_mem_A hjA]
        rw [hPj, hRdef, blockFinEquiv_inl, hQdef, val_full_inl]
        have heA := ((Fintype.equivFinOfCardEq (Fintype.card_coe A)) ⟨j, hjA⟩).isLt
        omega
      | inr hjB =>
        have hnA : j ∉ A := Finset.disjoint_right.mp hAB hjB
        have hPj : P j = Sum.inr (Sum.inl ⟨j, hjB⟩) := by
          rw [hPdef, blockEquiv_apply, blockToFun_of_mem_B hnA hjB]
        rw [hPj, hRdef, blockFinEquiv_inr_inl, hQdef, val_full_inr_inl]
        have heB := ((Fintype.equivFinOfCardEq (Fintype.card_coe B)) ⟨j, hjB⟩).isLt
        omega
  · intro j
    rw [hcomp]
    constructor
    · intro hlt
      by_cases hjA : j ∈ A
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hjA)))
      · by_cases hjB : j ∈ B
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hjB)))
        · by_cases hjC : j ∈ C
          · exact Finset.mem_union.mpr (Or.inr hjC)
          · exfalso
            obtain ⟨hD, hPj'⟩ := blockToFun_of_mem_D hjA hjB hjC
            have hPj : P j = Sum.inr (Sum.inr (Sum.inr ⟨j, hD⟩)) := by
              rw [hPdef, blockEquiv_apply]
              exact hPj'
            rw [hPj, hRdef, blockFinEquiv_inr_inr_inr, hQdef,
              val_full_inr_inr_inr] at hlt
            omega
    · intro hj
      rw [Finset.mem_union] at hj
      cases hj with
      | inl hjAB =>
        rw [Finset.mem_union] at hjAB
        cases hjAB with
        | inl hjA =>
          have hPj : P j = Sum.inl ⟨j, hjA⟩ := by
            rw [hPdef, blockEquiv_apply, blockToFun_of_mem_A hjA]
          rw [hPj, hRdef, blockFinEquiv_inl, hQdef, val_full_inl]
          have heA := ((Fintype.equivFinOfCardEq (Fintype.card_coe A)) ⟨j, hjA⟩).isLt
          omega
        | inr hjB =>
          have hnA : j ∉ A := Finset.disjoint_right.mp hAB hjB
          have hPj : P j = Sum.inr (Sum.inl ⟨j, hjB⟩) := by
            rw [hPdef, blockEquiv_apply, blockToFun_of_mem_B hnA hjB]
          rw [hPj, hRdef, blockFinEquiv_inr_inl, hQdef, val_full_inr_inl]
          have heB := ((Fintype.equivFinOfCardEq (Fintype.card_coe B)) ⟨j, hjB⟩).isLt
          omega
      | inr hjC =>
        have hnA : j ∉ A := Finset.disjoint_right.mp hAC hjC
        have hnB : j ∉ B := Finset.disjoint_right.mp hBC hjC
        have hPj : P j = Sum.inr (Sum.inr (Sum.inl ⟨j, hjC⟩)) := by
          rw [hPdef, blockEquiv_apply, blockToFun_of_mem_C hnA hnB hjC]
        rw [hPj, hRdef, blockFinEquiv_inr_inr_inl, hQdef, val_full_inr_inr_inl]
        have heC := ((Fintype.equivFinOfCardEq (Fintype.card_coe C)) ⟨j, hjC⟩).isLt
        omega

/-- A normalized transferable-utility game on a finite nonempty player set is convex if
the marginal vector of every arrival order is a core allocation. An arrival order `σ`
enumerates the players by `Fin (Fintype.card Player)`; the predecessors of `i` are the players
`j` with `σ.symm j < σ.symm i`. Normalization is bundled in `CoopGame.empty`. Convexity means
supermodularity of the characteristic function on all coalitions.

Source: Hans Peters, *Game Theory: A Multi-Leveled Approach*, second edition, Springer (2015),
chapter 18, §18.2, Definition 18.4 and the proof of Theorem 18.6(b), pp. 329–331,
https://doi.org/10.1007/978-3-662-46950-7_18. -/
public theorem convex_of_marginal_vectors_mem_core
    {Player : Type*} [Fintype Player] [Nonempty Player] [DecidableEq Player]
    (v : CoopGame Player)
    (hcore : ∀ σ : Fin (Fintype.card Player) ≃ Player,
      IsCoreAllocation v (fun i =>
        v.charFun (insert i {j | σ.symm j < σ.symm i}) -
          v.charFun {j | σ.symm j < σ.symm i})) :
    ∀ S T : Set Player,
      v.charFun S + v.charFun T ≤ v.charFun (S ∪ T) + v.charFun (S ∩ T)
    := by
  classical
  intro S T
  set A : Finset Player := (S ∩ T).toFinset with hAdef
  set B : Finset Player := (T \ S).toFinset with hBdef
  set C : Finset Player := (S \ T).toFinset with hCdef
  set E : Finset Player := A ∪ B ∪ C with hEdef
  set D : Finset Player := Finset.univ \ E with hDdef
  have memA : ∀ j : Player, j ∈ A ↔ j ∈ S ∧ j ∈ T := fun j => by
    simp [hAdef, Set.mem_toFinset]
  have memB : ∀ j : Player, j ∈ B ↔ j ∈ T ∧ j ∉ S := fun j => by
    simp [hBdef, Set.mem_toFinset]
  have memC : ∀ j : Player, j ∈ C ↔ j ∈ S ∧ j ∉ T := fun j => by
    simp [hCdef, Set.mem_toFinset]
  have hAE : A ⊆ E := fun j hj => by simp [hEdef, hj]
  have hBE : B ⊆ E := fun j hj => by simp [hEdef, hj]
  have hCE : C ⊆ E := fun j hj => by simp [hEdef, hj]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    rw [memA] at hjA
    rw [memB] at hjB
    exact hjB.2 hjA.1
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro j hjA hjC
    rw [memA] at hjA
    rw [memC] at hjC
    exact hjC.2 hjA.2
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro j hjB hjC
    rw [memB] at hjB
    rw [memC] at hjC
    exact hjC.2 hjB.1
  have hAD : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro j hjA hjD
    rw [hDdef, Finset.mem_sdiff] at hjD
    exact hjD.2 (hAE hjA)
  have hBD : Disjoint B D := by
    rw [Finset.disjoint_left]
    intro j hjB hjD
    rw [hDdef, Finset.mem_sdiff] at hjD
    exact hjD.2 (hBE hjB)
  have hCD : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro j hjC hjD
    rw [hDdef, Finset.mem_sdiff] at hjD
    exact hjD.2 (hCE hjC)
  have hunion : A ∪ B ∪ C ∪ D = Finset.univ := by
    have hsub : A ∪ B ∪ C ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.sdiff_union_of_subset hsub
    rw [hDdef, hEdef, Finset.union_comm]
    exact h
  have hTAB : T.toFinset = A ∪ B := by
    ext j
    simp only [Set.mem_toFinset, Finset.mem_union, memA, memB]
    by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp [hjS, hjT]
  have hSTAB : (S ∪ T).toFinset = A ∪ B ∪ C := by
    ext j
    simp only [Set.mem_toFinset, Finset.mem_union, memA, memB, memC, Set.mem_union]
    by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp [hjS, hjT]
  have hSAC : S.toFinset = A ∪ C := by
    ext j
    simp only [Set.mem_toFinset, Finset.mem_union, memA, memC]
    by_cases hjT : j ∈ T <;> simp [hjT]
  have hcoeA : (↑A : Set Player) = S ∩ T := by rw [hAdef, Set.coe_toFinset]
  have hcoeS : (↑(S.toFinset) : Set Player) = S := Set.coe_toFinset _
  obtain ⟨σ, hiffA, hiffAB, hiffABC⟩ :=
    exists_arrival_order A B C D hAB hAC hAD hBC hBD hCD hunion
  have hAeq : initSeg σ A.card = A := by
    ext j
    simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiffA j
  have hABeq : initSeg σ (A.card + B.card) = A ∪ B := by
    ext j
    simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiffAB j
  have hABCeq : initSeg σ (A.card + B.card + C.card) = A ∪ B ∪ C := by
    ext j
    simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiffABC j
  have hsumA : ∑ i ∈ A, (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
      v.charFun {j | σ.symm j < σ.symm i})
      = v.charFun (S ∩ T) - v.charFun ∅ := by
    have h := sum_marg_initSeg σ v A.card
    rw [hAeq, hcoeA] at h
    exact h
  have hCdiff : C
      = initSeg σ (A.card + B.card + C.card) \ initSeg σ (A.card + B.card) := by
    rw [hABCeq, hABeq, ← hSTAB, ← hTAB]
    ext j
    simp only [Finset.mem_sdiff, Set.mem_toFinset, memC, Set.mem_union]
    by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp [hjS, hjT]
  have hsumC : ∑ i ∈ C, (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
      v.charFun {j | σ.symm j < σ.symm i})
      = v.charFun (S ∪ T) - v.charFun T := by
    have h := sum_marg_sdiff σ v (A.card + B.card) (A.card + B.card + C.card)
      (Nat.le_add_right _ _)
    rw [← hCdiff, hABCeq, hABeq, ← hSTAB, ← hTAB] at h
    simp only [Set.coe_toFinset] at h
    exact h
  have hsumS : ∑ i ∈ S.toFinset, (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
      v.charFun {j | σ.symm j < σ.symm i})
      = (v.charFun (S ∩ T) - v.charFun ∅) + (v.charFun (S ∪ T) - v.charFun T) := by
    have hU : ∑ i ∈ A ∪ C, (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
        v.charFun {j | σ.symm j < σ.symm i})
        = (∑ i ∈ A, (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
          v.charFun {j | σ.symm j < σ.symm i})) +
          (∑ i ∈ C, (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
            v.charFun {j | σ.symm j < σ.symm i})) :=
      Finset.sum_union hAC
    rw [hSAC, hU, hsumA, hsumC]
  have hcore' := hcore σ
  simp only [IsCoreAllocation] at hcore'
  obtain ⟨-, hcoal⟩ := hcore'
  have hcoreS : v.charFun ↑(S.toFinset) ≤ ∑ i ∈ S.toFinset,
      (v.charFun (insert i {j | σ.symm j < σ.symm i}) -
        v.charFun {j | σ.symm j < σ.symm i}) :=
    hcoal S.toFinset
  rw [hcoeS, hsumS] at hcoreS
  have hempty : v.charFun ∅ = 0 := v.empty
  linarith

end MathlibExt.GameTheory.MarginalVectorsCoreConvexWanted
