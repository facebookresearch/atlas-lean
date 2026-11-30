/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NontransferableUtility
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.ApproximateCore

private theorem capped_cylinder {Player : Type*} (cap : Finset Player → ℝ)
    {S : Finset Player} {x y : Player → ℝ} (h : ∀ i ∈ S, x i = y i) :
    (∀ i ∈ S, x i ≤ cap S) ↔ ∀ i ∈ S, y i ≤ cap S :=
  forall₂_congr fun i hi => by rw [h i hi]

private def capped {Player : Type*} (cap : Finset Player → ℝ) : NTUGame Player where
  feasible S := {x | ∀ i ∈ S, x i ≤ cap S}
  cylinder := capped_cylinder cap

private theorem mem_capped {Player : Type*} {cap : Finset Player → ℝ}
    {S : Finset Player} {x : Player → ℝ} :
    x ∈ (capped cap).feasible S ↔ ∀ i ∈ S, x i ≤ cap S :=
  NTUGame.mem_feasible_mk (h := capped_cylinder cap)

private abbrev zeroGame : NTUGame (Fin 2) := capped fun _ => 0

private def zeroPayoff : Fin 2 → ℝ := fun _ => 0

private def raiseOutside : Fin 2 → ℝ := Function.update zeroPayoff 1 42

-- Changing player 1's payoff preserves feasibility for {0}, but not for the grand coalition.
example : raiseOutside ∈ zeroGame.feasible {0} ∧ raiseOutside ∉ zeroGame.feasible univ := by
  refine ⟨mem_capped.mpr ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    rw [raiseOutside, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    exact le_rfl
  · intro h
    have h1 : raiseOutside 1 ≤ 0 := mem_capped.mp h 1 (Finset.mem_univ _)
    norm_num [raiseOutside] at h1

example : zeroPayoff ∈ zeroGame.feasible {0} ↔ raiseOutside ∈ zeroGame.feasible {0} := by
  apply zeroGame.cylinder
  intro i hi
  rw [Finset.mem_singleton.mp hi, raiseOutside,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]

-- Zero is feasible and no member of any coalition can obtain strictly more than zero.
example : zeroPayoff ∈ zeroGame.core := by
  apply NTUGame.mem_core_iff.mpr
  refine ⟨mem_capped.mpr fun _ _ => le_rfl, fun S hS y hy => ?_⟩
  obtain ⟨i, hi⟩ := hS
  exact ⟨i, hi, mem_capped.mp hy i hi⟩

-- The empty coalition cannot block, even with its vacuously satisfied cap.
example : ¬ zeroGame.Blocks ∅ zeroPayoff := NTUGame.not_blocks_empty

-- The feasible allocation (-1, 0) is blocked by player 0 alone. The grand coalition
-- cannot block it: improving only player 0 is not enough.
example :
    let x := Function.update zeroPayoff 0 (-1)
    x ∈ zeroGame.feasible univ ∧ zeroGame.Blocks {0} x ∧
      ¬ zeroGame.Blocks univ x ∧ x ∉ zeroGame.core := by
  dsimp only
  have hfeasible : Function.update zeroPayoff 0 (-1) ∈ zeroGame.feasible univ := by
    apply mem_capped.mpr
    intro i _
    by_cases hi : i = 0
    · subst i
      norm_num
    · rw [Function.update_of_ne hi]
      exact le_rfl
  have h0 : ∀ i ∈ ({0} : Finset (Fin 2)), Function.update zeroPayoff 0 (-1) i < zeroPayoff i := by
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    norm_num [zeroPayoff]
  have hS : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty _
  have hy : zeroPayoff ∈ zeroGame.feasible {0} := mem_capped.mpr fun _ _ => le_rfl
  refine ⟨hfeasible, (NTUGame.blocks_iff_of_nonempty hS).mpr ⟨zeroPayoff, hy, h0⟩, ?_, ?_⟩
  · intro h
    have hu : (univ : Finset (Fin 2)).Nonempty := ⟨1, Finset.mem_univ _⟩
    obtain ⟨y, hfy, hxy⟩ := (NTUGame.blocks_iff_of_nonempty hu).mp h
    have hlt := hxy 1 (Finset.mem_univ _)
    rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hlt
    exact hlt.not_ge (mem_capped.mp hfy 1 (Finset.mem_univ _))
  · intro hx
    obtain ⟨i, hi, hle⟩ := (NTUGame.mem_core_iff.mp hx).2 {0} hS zeroPayoff hy
    exact (h0 i hi).not_ge hle

-- When both payoffs are -1, the grand coalition can strictly improve both.
example : zeroGame.Blocks univ (fun _ => -1) := by
  have hu : (univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  exact (NTUGame.blocks_iff_of_nonempty hu).mpr
    ⟨zeroPayoff, mem_capped.mpr fun _ _ => le_rfl, fun _ _ => by norm_num [zeroPayoff]⟩

-- Any collection whose weights cover each player must contain a coalition for each.
example : zeroGame.IsBalanced := by
  apply NTUGame.isBalanced_iff.mpr
  intro B w _ hw x hx
  apply mem_capped.mpr
  intro j _
  have hne : (B.filter (j ∈ ·)).Nonempty := by
    by_contra! h
    have hzero (S : Finset (Fin 2)) (hS : S ∈ univ.filter (j ∈ ·)) :
        (if S ∈ B then w S else 0) = 0 := by
      have hS' : S ∉ B := by
        intro hB
        exact (Finset.notMem_empty S) (h ▸ Finset.mem_filter.mpr ⟨hB, (Finset.mem_filter.mp hS).2⟩)
      simp [hS']
    have hcov := hw.coverage j
    rw [Finset.sum_eq_zero hzero] at hcov
    exact zero_ne_one hcov
  obtain ⟨S, hS⟩ := hne
  exact mem_capped.mp (hx S (Finset.mem_filter.mp hS).1) j (Finset.mem_filter.mp hS).2

private abbrev lowGrandGame : NTUGame (Fin 2) :=
  capped fun S => if S = univ then -1 else 0

private def singletons : Finset (Finset (Fin 2)) := {{0}, {1}}

-- The two singleton weights of 1 cover both players. Their feasible sets contain (0, 0),
-- which is not feasible for the grand coalition of the game with grand cap -1.
example : ¬ lowGrandGame.IsBalanced := by
  intro h
  have hcover (i : Fin 2) : (singletons.filter (i ∈ ·)).card = 1 := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have he : singletons.filter ((0 : Fin 2) ∈ ·) = {{0}} := by decide
      rw [he, Finset.card_singleton]
    · have he : singletons.filter ((1 : Fin 2) ∈ ·) = {{1}} := by decide
      rw [he, Finset.card_singleton]
  have hsing (S : Finset (Fin 2)) (hS : S ∈ singletons) : zeroPayoff ∈ lowGrandGame.feasible S := by
    have hne : S ≠ univ := by
      rintro rfl
      exact (by decide : (univ : Finset (Fin 2)) ∉ singletons) hS
    apply mem_capped.mpr
    intro j _
    simp [zeroPayoff, hne]
  have hempty : (∅ : Finset (Fin 2)) ∉ singletons := by decide
  have hfeasible := (NTUGame.isBalanced_iff.mp h) singletons (fun _ => 1)
    hempty (isBalancedWeights_indicator hempty hcover) zeroPayoff hsing
  have h0 : (0 : ℝ) ≤ -1 := by
    simpa [zeroPayoff] using mem_capped.mp hfeasible (0 : Fin 2) (Finset.mem_univ _)
  norm_num at h0

-- With no players, the grand coalition is empty, but its feasibility condition still matters.
private def noFeasible : NTUGame (Fin 0) := ⟨fun _ => ∅, fun _ => Iff.rfl⟩

private theorem not_mem_noFeasible (S : Finset (Fin 0)) (x : Fin 0 → ℝ) :
    x ∉ noFeasible.feasible S :=
  fun hx => Set.notMem_empty x ((NTUGame.mem_feasible_mk (h := fun _ => Iff.rfl)).mp hx)

example (x : Fin 0 → ℝ) : x ∉ noFeasible.core :=
  fun hx => not_mem_noFeasible _ x (NTUGame.mem_core_iff.mp hx).1

example : ¬ noFeasible.IsBalanced := by
  intro h
  apply not_mem_noFeasible univ (fun i => Fin.elim0 i)
  have hempty : (∅ : Finset (Fin 0)) ∉ (∅ : Finset (Finset (Fin 0))) := Finset.notMem_empty _
  exact (NTUGame.isBalanced_iff.mp h) ∅ (fun _ => 1)
    hempty (isBalancedWeights_indicator hempty fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun S hS => (Finset.notMem_empty S hS).elim)

section TransferableUtility

variable (v : CoopGame (Fin 1)) (hworth : v.charFun Set.univ = 2)

-- In a one-player TU game of worth 2, the player can block utility 1.
example : v.toNTUGame.Blocks univ (fun _ => 1) := by
  apply (v.blocks_toNTUGame_iff univ _).mpr
  rw [Finset.coe_univ, Fin.sum_univ_one, hworth]
  norm_num

-- The empty coalition has zero worth and zero total utility, regardless of the allocation.
example (x : Fin 1 → ℝ) : ¬ v.toNTUGame.Blocks ∅ x := by
  rw [v.blocks_toNTUGame_iff ∅ x, Finset.sum_empty, Finset.coe_empty, v.empty]
  exact lt_irrefl 0

-- At exactly 2 the payoff is feasible, and every feasible alternative is at most 2.
include hworth in
private theorem atWorth_mem_core : (fun _ => (2 : ℝ)) ∈ v.toNTUGame.core := by
  apply NTUGame.mem_core_iff.mpr
  refine ⟨CoopGame.mem_feasible_toNTUGame.mpr ?_, fun S hS y hy => ?_⟩
  · rw [Finset.coe_univ, Fin.sum_univ_one, hworth]
  · have hu : S = univ := by
      obtain ⟨i, hi⟩ := hS
      exact Finset.eq_univ_of_forall fun j => (Subsingleton.elim j i) ▸ hi
    subst S
    refine ⟨0, Finset.mem_univ _, ?_⟩
    have hy' := CoopGame.mem_feasible_toNTUGame.mp hy
    simpa only [Fin.sum_univ_one, Finset.coe_univ, hworth] using hy'

-- Client, forward direction: the same independently checked NTU vector is in the TU core.
example : BondarevaShapleyWanted.IsCoreAllocation v (fun _ => (2 : ℝ)) :=
  (v.mem_core_toNTUGame_iff _).mp (atWorth_mem_core v hworth)

-- Client, reverse direction: check the TU bounds without appealing to the embedding.
example : (fun _ => (2 : ℝ)) ∈ v.toNTUGame.core := by
  apply (v.mem_core_toNTUGame_iff _).mpr
  apply (BondarevaShapleyWanted.isCoreAllocation_iff_sum_le v _).mpr
  refine ⟨by rw [Fin.sum_univ_one, hworth], fun S hS => ?_⟩
  obtain ⟨i, hi⟩ := hS
  have hu : S = univ := Finset.eq_univ_of_forall fun j => (Subsingleton.elim j i) ▸ hi
  rw [hu, Finset.coe_univ, Fin.sum_univ_one, hworth]

end TransferableUtility

section ProperCoalition

private def pairedPlayers : Finset (Fin 3) := {0, 1}

-- The two coalition members get u each; the outside player gets 10.
private def withOutsider (u : ℝ) (i : Fin 3) : ℝ := if i = 2 then 10 else u

private theorem sum_pairedPlayers (u : ℝ) :
    (∑ i ∈ pairedPlayers, withOutsider u i) = u + u := by
  have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [pairedPlayers, Finset.sum_insert h01, withOutsider, h02, h12]

variable (v : CoopGame (Fin 3)) (hworth : v.charFun (pairedPlayers : Set (Fin 3)) = 4)

-- (2, 2, 10) fits the coalition's budget exactly; (3, 3, 10) exceeds it.
example : withOutsider 2 ∈ v.toNTUGame.feasible pairedPlayers := by
  apply CoopGame.mem_feasible_toNTUGame.mpr
  norm_num [sum_pairedPlayers, hworth]

example : withOutsider 3 ∉ v.toNTUGame.feasible pairedPlayers := by
  rw [CoopGame.mem_feasible_toNTUGame]
  norm_num [sum_pairedPlayers, hworth]

-- (1, 1, 10) leaves room for both members to improve; (2, 2, 10) does not.
example : v.toNTUGame.Blocks pairedPlayers (withOutsider 1) := by
  apply (v.blocks_toNTUGame_iff pairedPlayers _).mpr
  norm_num [sum_pairedPlayers, hworth]

example : ¬ v.toNTUGame.Blocks pairedPlayers (withOutsider 2) := by
  rw [v.blocks_toNTUGame_iff pairedPlayers]
  norm_num [sum_pairedPlayers, hworth]

end ProperCoalition
