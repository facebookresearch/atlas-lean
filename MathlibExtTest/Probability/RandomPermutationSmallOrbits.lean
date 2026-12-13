/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomPermutationSmallOrbits
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum

/-! # Orbit census for two permutations on four labels -/

open Finset Equiv
open MathlibExt.Probability.RandomPermutationSmallOrbits
namespace MathlibExtTest.RandomPermutationSmallOrbits
private abbrev V := Fin 4
private abbrev T := Fin 2 → Perm V
private def fixed (p : T) := (univ.filter (fun x : V ↦ p 0 x = x ∧ p 1 x = x)).card
private def cut (p : T) := ∃ s : Finset V, s.Nonempty ∧ s.card ≤ 2 ∧
  ∀ i v, p i v ∈ s ↔ v ∈ s
private instance (p : T) : Decidable (cut p) := by unfold cut; infer_instance
private lemma meaning (p : T) : cut p ↔ ¬ ∀ x y, (graph p).Reachable x y :=
  (intransitive_iff (by decide) p).symm
private def hist (k : ℕ) := (univ.filter (fun p : T ↦ fixed p = k)).card
private def residual := (univ.filter (fun p : T ↦ fixed p = 0 ∧ cut p)).card
private def trans := (univ.filter (fun p : T ↦ ¬ cut p)).card

-- Four fixed labels give four singletons. Two fixed labels leave one two-orbit;
-- one fixed label leaves a three-orbit. Without a fixed label, the only proper split is 2+2.
example : Fintype.card T = 576 := by rw [Fintype.card_fun, Fintype.card_perm]; decide
example : hist 4 = 1 ∧ hist 2 = 18 ∧ hist 1 = 104 ∧ hist 3 = 0 := by decide +kernel
example : residual = 27 ∧ trans = 426 := by decide +kernel

private lemma fixed_zero (p : T) : fixed p = 0 ↔ ¬ ∃ x, ∀ i, p i x = x := by
  simp [fixed, Fin.forall_fin_two, card_eq_zero, eq_empty_iff_forall_notMem]

example : probability (failure (d := 2) (n := 4) 2) = 27 / 576 := by
  classical
  have eq (p : T) : failure 2 p ↔ fixed p = 0 ∧ cut p := by
    rw [without_fixed_iff, fixed_zero, meaning, and_comm]
  have h := event_count (failure (d := 2) (n := 4) 2)
  have cards : Nat.card {p : T // failure 2 p} = residual := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight eq), Nat.card_eq_fintype_card,
      Fintype.card_subtype]; unfold residual; apply congrArg Finset.card
    apply Finset.ext; intro p; simp only [mem_filter]
  rw [cards, show residual = 27 by decide +kernel] at h
  norm_num [Nat.factorial] at h; linarith

-- Independent check using the named-orbit recurrence rather than a cut search.
private lemma t4 : transProb 2 4 = 426 / 576 := by
  have a := recurrence 2 0; norm_num at a
  have b := recurrence 2 1; norm_num [sum_range_succ, Nat.choose, a] at b
  have c := recurrence 2 2; norm_num [sum_range_succ, Nat.choose, a, b] at c
  exact (recurrence 2 3).trans (by norm_num [sum_range_succ, Nat.choose, a, b, c])
example : transProb 2 4 = 71 / 96 := t4.trans (by norm_num)

-- For this *specified* balanced cut the two restrictions must both be transitive.
-- There are three unordered cuts of shape 2+2, so the nine pairs per cut give 27, not 54.
private def side : Finset V := {0,1}
example : probability (fun p : T ↦ (∃ x, orbit p x = side) ∧ ∃ y, orbit p y = sideᶜ) = 9/576 := by
  rw [specified_split 2 side (by decide) (by decide)]
  have a := recurrence 2 0; norm_num at a
  have b := recurrence 2 1; norm_num [sum_range_succ, Nat.choose, a] at b
  have size : side.card = 2 := by decide
  rw [size]; norm_num [Nat.choose, b]

-- Identity generators have singleton orbits rather than a two-orbit, even though every pair
-- of labels forms an invariant set.
example : ∀ x : V, orbit (fun _ : Fin 2 ↦ Equiv.refl V) x = {x} := by
  intro x; apply Finset.ext; intro y; rw [mem_orbit_iff, mem_singleton]
  constructor
  · intro h; exact mem_singleton.mp (h {x} (mem_singleton_self _) (by simp))
  · rintro rfl; exact fun _ h _ ↦ h

end MathlibExtTest.RandomPermutationSmallOrbits
