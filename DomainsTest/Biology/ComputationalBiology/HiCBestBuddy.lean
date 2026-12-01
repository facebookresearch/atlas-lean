/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HiCBestBuddy
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Tests for best-buddy edge weights of Hi-C scaffold graphs
-/

open Domains.Biology.ComputationalBiology.HiCBestBuddy

/-! Two contigs `0` and `1`, each with a beginning `(k, false)` and an end `(k, true)` and one cut
site, so the ends are `Fin 2 × Bool` and `Prod.fst` gives the contig of an end. The read-pair
counts `N₀` are `6` between the end of contig `0` and the beginning of contig `1`, `4` between the
beginning of contig `0` and the end of contig `1`, and `1` otherwise, so the four edges have
weights `3`, `2`, `1 / 2` and `1 / 2`. -/

local notation "N₀" => (fun e ↦ ite (e = s((0, true), (1, false))) 6
  (ite (e = s((0, false), (1, true))) 4 1) : Sym2 (Fin 2 × Bool) → ℕ)

local notation "C₀" => (fun _ ↦ 1 : Fin 2 → ℕ)

/-- The edge from the end of contig `0` to the beginning of contig `1` has weight `6 / 2 = 3`, and
its competing edges, from the end of contig `0` to the end of contig `1` and from the beginning of
contig `0` to the beginning of contig `1`, have weight `1 / 2`; so its best-buddy weight is `6`. -/
example : bestBuddyWeight Prod.fst N₀ C₀ (0, true) (1, false) = 6 := by
  have hN : ∀ x y : Fin 2 × Bool, s(x, y) ≠ s((0, true), (1, false)) →
      (x ∈ s((0, true), (1, false)) ∨ y ∈ s((0, true), (1, false))) →
        ite (s(x, y) = s((0, true), (1, false))) 6 (ite (s(x, y) = s((0, false), (1, true))) 4 1) =
          1 := by
    decide
  rw [bestBuddyWeight, IsGreatest.csSup_eq (a := 1 / 2)]
  · norm_num
  refine ⟨⟨(0, true), (1, true), by decide, by decide, by decide, by norm_num⟩, ?_⟩
  rintro _ ⟨x, y, -, hne, hmem, rfl⟩
  rw [hN x y hne hmem]
  norm_num

/-- The best-buddy weights of the four edges, from the end of contig `0` to the beginning of
contig `1`, from the beginning of `0` to the end of `1`, between the beginnings and between the
ends, are `6`, `4`, `1 / 6` and `1 / 6`. They follow from the third clause of
`bestBuddyWeight_spec`, whose hypotheses hold for the stored values `m₁ u = W u (a u)`, with
`a u = (1 - u.1, !u.2)` the end joined to `u` by the heavier edge, and `m₂ u = W u (b u)`, with
`b u = (1 - u.1, u.2)` the other end of the other contig. -/
private theorem bestBuddyWeight_edges :
    ([((0, true), (1, false)), ((0, false), (1, true)), ((0, false), (1, false)),
      ((0, true), (1, true))] : List ((Fin 2 × Bool) × (Fin 2 × Bool))).map
        (fun e ↦ bestBuddyWeight Prod.fst N₀ C₀ e.1 e.2) = [6, 4, 1 / 6, 1 / 6] := by
  set W : Fin 2 × Bool → Fin 2 × Bool → ℝ := fun x y ↦ N₀ s(x, y) / (C₀ x.1 + C₀ y.1) with hW
  have hle {x y z : Fin 2 × Bool} (h : N₀ s(x, y) ≤ N₀ s(x, z)) : W x y ≤ W x z :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  have ha : ∀ u y : Fin 2 × Bool, y.1 ≠ u.1 → N₀ s(u, y) ≤ N₀ s(u, (1 - u.1, !u.2)) := by
    decide
  have hb : ∀ u y : Fin 2 × Bool, y ≠ (1 - u.1, !u.2) → y.1 ≠ u.1 →
      N₀ s(u, y) ≤ N₀ s(u, (1 - u.1, u.2)) := by
    decide
  have hm : ∀ u : Fin 2 × Bool,
      IsGreatest {w | ∃ y, y.1 ≠ u.1 ∧ W u y = w} (W u (1 - u.1, !u.2)) ∧
        ∃ a, a.1 ≠ u.1 ∧ W u a = W u (1 - u.1, !u.2) ∧
          IsGreatest {w | ∃ y, y ≠ a ∧ y.1 ≠ u.1 ∧ W u y = w} (W u (1 - u.1, u.2)) := by
    intro u
    refine ⟨⟨⟨_, by revert u; decide, rfl⟩, ?_⟩, _, by revert u; decide, rfl,
      ⟨⟨_, by revert u; decide, by revert u; decide, rfl⟩, ?_⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hle (ha u y hy)
    · rintro _ ⟨y, hya, hy, rfl⟩
      exact hle (hb u y hya hy)
  have h := congrArg Cslib.Algorithms.Lean.TimeM.ret
    ((bestBuddyWeight_spec Prod.fst N₀ C₀ W fun _ _ ↦ rfl).2.2 _ _ hm
      [((0, true), (1, false)), ((0, false), (1, true)), ((0, false), (1, false)),
        ((0, true), (1, true))] (by decide))
  refine h.symm.trans ?_
  norm_num [List.mapM_cons, hW, Sym2.eq_iff]

/-- Non-vacuity of the first clause: the edge from the end of contig `0` to the beginning of
contig `1` is retained, as its best-buddy weight `6` exceeds `1`, so it is heavier than the
competing edge from the end of contig `0` to the end of contig `1`. -/
example : (N₀ s((0, true), (1, true)) : ℝ) / (C₀ 0 + C₀ 1) <
    N₀ s((0, true), (1, false)) / (C₀ 0 + C₀ 1) := by
  have h := bestBuddyWeight_edges
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact (bestBuddyWeight_spec Prod.fst N₀ C₀ _ fun _ _ ↦ rfl).1 (0, true) (1, false) (by decide)
    (by rw [h.1]; norm_num) (0, true) (1, true) (by decide) (by decide) (by decide)

/-- Non-vacuity of the matching clause: the edges from the end of contig `0` to the beginning of
contig `1` and from the beginning of `0` to the end of `1` are both retained, with best-buddy
weights `6` and `4`, and they share no end. -/
example : ∀ z ∈ s(((0 : Fin 2), true), ((1 : Fin 2), false)),
    z ∉ s(((0 : Fin 2), false), ((1 : Fin 2), true)) := by
  have h := bestBuddyWeight_edges
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact (bestBuddyWeight_spec Prod.fst N₀ C₀ _ fun _ _ ↦ rfl).2.1 (0, true) (1, false) (0, false)
    (1, true) (by decide) (by decide) (by rw [h.1]; norm_num) (by rw [h.2.1]; norm_num)
    (by decide)

/-- Retention needs `BB(u, v) > 1`, not `≥ 1`: with one read pair between every two ends, every
edge has weight `1 / 2` and best-buddy weight `1`, so no edge is strictly heavier than its
competitors and none is retained. -/
example : bestBuddyWeight Prod.fst (fun _ ↦ 1 : Sym2 (Fin 2 × Bool) → ℕ) C₀ (0, true) (1, false) =
    1 := by
  rw [bestBuddyWeight, IsGreatest.csSup_eq (a := 1 / 2)]
  · norm_num
  refine ⟨⟨(0, true), (1, true), by decide, by decide, by decide, by norm_num⟩, ?_⟩
  rintro _ ⟨x, y, -, -, -, rfl⟩
  norm_num

/-- The case the page leaves unspecified: with read pairs only between the end of contig `0` and
the beginning of contig `1`, that edge has weight `3` but every competing edge has weight `0`, so
its best-buddy weight is undefined on the page; Lean's `x / 0 = 0` makes it `0`, and the edge is
not retained. -/
example : bestBuddyWeight Prod.fst
    (fun e ↦ ite (e = s((0, true), (1, false))) 6 0 : Sym2 (Fin 2 × Bool) → ℕ) C₀
    (0, true) (1, false) = 0 := by
  rw [bestBuddyWeight, IsGreatest.csSup_eq (a := 0), div_zero]
  refine ⟨⟨(0, true), (1, true), by decide, by decide, by decide, by norm_num [Sym2.eq_iff]⟩, ?_⟩
  rintro _ ⟨x, y, -, hne, -, rfl⟩
  simp [hne]
