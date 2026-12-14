/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BoundedRetimingIslandsOfTwoStreamShuffles
public meta import MathlibExt.Combinatorics.Words.BoundedRetimingIslandsOfTwoStreamShuffles

import Mathlib.Tactic
open ShuffleRetiming

private def left (i : Fin 5) := min i.val 2
private def right (i : Fin 5) := i.val-2
private def valid := legal (·%2) (·%2) (·%2) 4 2
example : valid left ∧ valid right := by unfold valid legal; decide

private theorem onlyTwo (p : Fin 5 → ℕ) (h : valid p) : p = left ∨ p = right := by
  obtain ⟨start,stop,steps⟩ := h
  have a := steps 0; have b := steps 1; have c := steps 2; have d := steps 3
  change p 4 = 2 at stop
  change (p 1 = p 0 + 1 ∧ 0 = p 0 % 2) ∨ (p 1 = p 0 ∧ 0 = (0-p 0)%2) at a
  change (p 2 = p 1 + 1 ∧ 1 = p 1 % 2) ∨ (p 2 = p 1 ∧ 1 = (1-p 1)%2) at b
  change (p 3 = p 2 + 1 ∧ 0 = p 2 % 2) ∨ (p 3 = p 2 ∧ 0 = (2-p 2)%2) at c
  change (p 4 = p 3 + 1 ∧ 1 = p 3 % 2) ∨ (p 4 = p 3 ∧ 1 = (3-p 3)%2) at d
  rcases a with a|a
  · left; funext i; fin_cases i <;> dsimp [left] <;> omega
  · right; funext i; fin_cases i <;> dsimp [right] <;> omega

example : ¬ Chain (fun u v => valid u ∧ valid v ∧ window 3 u v) left right := by
  intro path
  have hp : valid left := by unfold valid legal; decide
  have hq : valid right := by unfold valid legal; decide
  obtain ⟨u,v,⟨hu,hv,w⟩,lo,hi⟩ := (islands _ _ _ 4 2 3 left right hp hq).1.mp path 2 1
    (by decide) (by decide)
  have ueq := (onlyTwo u hu).resolve_left (fun eq => by subst u; exact (by decide : ¬left 2 < 1) lo)
  have veq := (onlyTwo v hv).resolve_right (fun eq => by
    subst v; exact (by decide : ¬1 ≤ right 2) hi)
  subst u; subst v; obtain ⟨a,b,_,n,gap,stay⟩ := w
  have s := stay 1; have t := stay 3
  have p : right 1 ≠ left 1 := by decide
  have q : right 3 ≠ left 3 := by decide
  change (1 ≤ a ∨ b ≤ 1 → _) at s; change (3 ≤ a ∨ b ≤ 3 → _) at t; omega
