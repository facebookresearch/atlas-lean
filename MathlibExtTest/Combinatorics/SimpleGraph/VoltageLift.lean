/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.VoltageLift
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

open SimpleGraph SimpleGraph.VoltageLift

private abbrev tri := completeGraph (Fin 3)
private def tour : tri.Walk 0 0 := Walk.ofSupport [0, 1, 2, 0] (by decide) (by decide)
private theorem simple : tour.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]; decide +kernel
private abbrev C := Multiplicative (ZMod 6)
private instance : Fintype C := inferInstanceAs (Fintype (ZMod 6))
private def two : C := Multiplicative.ofAdd 2
private def alpha := fromIncreasing tri (fun x y => if x = 1 ∧ y = 2 then two else 1)

example : (derived alpha).Covers tri := covers alpha
example : net alpha tour = two ∧ firstReturn alpha tour = 3 := by decide +kernel
example : ((lift alpha tour 1).support.map (fun x => (x.1, Multiplicative.toAdd x.2))) =
    [(0, 0), (1, 0), (2, 2), (0, 2)] := by decide +kernel
private theorem period : orderOf (net alpha tour) = 3 := by rw [← firstReturn_eq]; decide +kernel
example : (circuit alpha tour 1).IsCycle ∧ (circuit alpha tour 1).length = 9 := by
  refine ⟨circuit_isCycle alpha _ simple _, ?_⟩; rw [circuit_length, period]; decide +kernel
example : Nat.card (Set.range (cycleSet alpha tour)) = 2 := by
  rw [cycle_count alpha tour simple, period, Nat.card_eq_fintype_card]; decide +kernel

-- The only nonidentity dart labels are 2 and its inverse in Z/6. The triangle itself
-- realizes 2, so the full cover, not just the preimage of a designated walk, has two components.
private theorem localC : localGroup alpha 0 = Subgroup.zpowers two := by
  apply le_antisymm
  · apply localGroup_le; intro d
    change (if d.fst < d.snd then (if d.fst = 1 ∧ d.snd = 2 then two else 1) else
      (if d.snd = 1 ∧ d.fst = 2 then two else 1)⁻¹) ∈ Subgroup.zpowers two
    split_ifs <;> simp
  · apply Subgroup.zpowers_le.mpr; exact (mem_localGroup ..).mpr ⟨tour, by decide +kernel⟩
example : Nat.card (derived alpha).ConnectedComponent = 2 := by
  rw [component_count alpha 0 (fun x y => by by_cases h : x = y; · exact h ▸ Reachable.refl _
                                             exact (show tri.Adj x y from h).reachable), localC,
    Subgroup.index_eq_card_div, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_zpowers]
  have ord : orderOf two = 3 := (by decide +kernel : net alpha tour = two) ▸ period
  rw [ord]; decide +kernel

-- Multiplication is not commutative: swapping the two nontrivial dart labels
-- changes the image of 0 in S₃, even though the underlying triangle is the same.
private abbrev P := Equiv.Perm (Fin 3)
private def a : P := Equiv.swap 0 1
private def b : P := Equiv.swap 1 2
private def beta := fromIncreasing tri (fun x y =>
  if x = 0 ∧ y = 1 then a else if x = 1 ∧ y = 2 then b else 1)
example : net beta tour = a * b := by rfl
example : net beta tour ≠ b * a := by
  intro h; have eq := congrArg (fun f : P => f 0) h
  change (1 : Fin 3) = 2 at eq; contradiction

-- Non-normal local subgroup: put only the transposition a on the closing voltage.
-- From sheet b, the root fiber contains b*a but not a*b. This checks which side of
-- the subgroup indexes components, independently of the abstract coset cardinality.
private def twist := fromIncreasing tri (fun x y => if x = 1 ∧ y = 2 then a else 1)
example : (derived twist).Reachable (0, b) (0, b * a) :=
  (reachable_iff ..).mpr ⟨tour, rfl⟩
example : ¬(derived twist).Reachable (0, b) (0, a * b) := by
  have bound : localGroup twist 0 ≤ Subgroup.zpowers a := by
    apply localGroup_le; intro d
    change (if d.fst < d.snd then (if d.fst = 1 ∧ d.snd = 2 then a else 1) else
      (if d.snd = 1 ∧ d.fst = 2 then a else 1)⁻¹) ∈ Subgroup.zpowers a
    split_ifs <;> simp
  intro reach
  have mem := bound ((root_reachable twist 0 b (a * b)).mp reach)
  obtain ⟨i, m, eq⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp mem)
  have ord : orderOf a = 2 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  rw [Finset.mem_range, ord] at m
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    have h := congrArg (fun f : P => f 0) eq <;> contradiction

-- Infinite-order net voltage has no positive return lap. The totalized `circuit`
-- takes zero laps here, even though the base triangle is a simple cycle.
private abbrev infiniteLabel : Assignment tri (Multiplicative ℤ) :=
  fromIncreasing tri (fun x y => if x = 1 ∧ y = 2 then Multiplicative.ofAdd 1 else 1)
example : tour.IsCycle ∧ (circuit infiniteLabel tour 1).length = 0 ∧
    ∀ k : ℕ, 0 < k → (1 : Multiplicative ℤ) * net infiniteLabel (laps tour k) ≠ 1 := by
  have netOne : net infiniteLabel tour = Multiplicative.ofAdd (1 : ℤ) := by decide +kernel
  have ord : orderOf (net infiniteLabel tour) = 0 := by
    rw [netOne, orderOf_ofAdd_eq_addOrderOf]
    exact addOrderOf_eq_zero_iff'.mpr (by intro k hk; simp [Nat.ne_of_gt hk])
  refine ⟨simple, by rw [circuit_length, ord, Nat.zero_mul], ?_⟩
  intro k hk returns
  have d := (returns_iff infiniteLabel tour 1 k).mp returns
  simp only [ord, zero_dvd_iff] at d
  omega
