/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-!
# An executable list of all coalitions of `n` players

`coalitions n` lists every coalition of the players `Fin n` exactly once, one for each sublist of
`0, 1, …, n - 1`. It is the enumeration order the table algorithm `shapleyTable` walks; sums over it
are sums over all coalitions (`sum_coalitions`), it has `2 ^ n` entries (`length_coalitions`), and
exactly `2 ^ (n - 1)` coalitions contain a given player (`card_filter_mem`).
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset

/-- **All coalitions of `n` players, as a list.** One coalition for each sublist of the players
`0, 1, …, n - 1` taken in order. -/
def coalitions (n : ℕ) : List (Finset (Fin n)) :=
  (List.finRange n).sublists.map List.toFinset

theorem mem_coalitions {n : ℕ} (S : Finset (Fin n)) : S ∈ coalitions n := by
  refine List.mem_map.2 ⟨(List.finRange n).filter (· ∈ S), ?_, ?_⟩
  · exact List.mem_sublists.2 List.filter_sublist
  · ext j
    simp

theorem nodup_coalitions (n : ℕ) : (coalitions n).Nodup := by
  refine (List.nodup_sublists.2 (List.nodup_finRange n)).map_on ?_
  intro x hx y hy hxy
  have hx' := List.mem_sublists.1 hx
  have hy' := List.mem_sublists.1 hy
  have hnx := (List.nodup_finRange n).sublist hx'
  have hny := (List.nodup_finRange n).sublist hy'
  refine ((List.nodup_finRange n).perm_iff_eq_of_sublist hx' hy').1 ?_
  refine (List.perm_ext_iff_of_nodup hnx hny).2 fun a => ?_
  rw [← List.mem_toFinset, hxy, List.mem_toFinset]

/-- **There are `2 ^ n` coalitions of `n` players.** For any `n : ℕ`,
`(coalitions n).length = 2 ^ n`. -/
theorem length_coalitions (n : ℕ) : (coalitions n).length = 2 ^ n := by
  simp [coalitions, List.length_sublists]

theorem toFinset_coalitions (n : ℕ) : (coalitions n).toFinset = univ := by
  ext S
  simp [mem_coalitions]

/-- **A sum over the coalition list equals the sum over all coalitions.** For any `n : ℕ` and
`f : Finset (Fin n) → M`, `((coalitions n).map f).sum = ∑ S, f S`. -/
theorem sum_coalitions {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Finset (Fin n) → M) :
    ((coalitions n).map f).sum = ∑ S, f S := by
  rw [← List.sum_toFinset f (nodup_coalitions n), toFinset_coalitions]

/-- **Number of coalitions containing a fixed player.** For any player `i : Fin n`, the number of
coalitions `S : Finset (Fin n)` with `i ∈ S` is `2 ^ (n - 1)`. -/
theorem card_filter_mem {n : ℕ} (i : Fin n) :
    (univ.filter fun S : Finset (Fin n) => i ∈ S).card = 2 ^ (n - 1) := by
  have hbij : (univ.filter fun S : Finset (Fin n) => i ∉ S).card =
      (univ.filter fun S : Finset (Fin n) => i ∈ S).card := by
    refine card_bij (fun S _ => insert i S) (by simp) ?_ ?_
    · intro S hS T hT h
      simp only [mem_filter, mem_univ, true_and] at hS hT
      rw [← erase_insert hS, h, erase_insert hT]
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      exact ⟨T.erase i, by simp, insert_erase hT⟩
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
    (p := fun S => i ∈ S)
  rw [card_univ, Fintype.card_finset, Fintype.card_fin, hbij] at htot
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ i).elim0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  rw [pow_add, pow_one] at htot
  omega

end Cslib.Algorithms.Lean.CoalitionalGames
