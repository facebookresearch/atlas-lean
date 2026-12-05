/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessRosesHelperValueFive
import MathlibExt.GameTheory.SpragueGrundyValues

/-!
# P&R Helper positions of Sprague–Grundy values six and seven

Let `x ≤ y ≤ z` be natural numbers. Theorem 13 of Friedman's paper lists the positions `[x, y, z]`
of P&R Helper that have Sprague–Grundy value six, that is, are equivalent to the Nim heap `*6`:
the triples `[x, x + 2, x + 5]` of `U` (`z < x + y`, `y ≤ 2x + 1`) with `x ≡ 1 (mod 8)`, and the
triples of `D` (`z ≥ x + y`, `y > 2x`) of parity `[O, O, E]`. It lists those of value seven: the
triples of `D` of parity `[O, O, O]`. In particular no position of `U` has value seven.

The proof applies `equiv_nimHeap_iff_mem_of_forall_mem_iff` with the set `V₆` of sorted triples
that Theorem 13 lists for the value six, and then with the set `V₇` of those it lists for the
value seven. Every triple of `V₆` has parity `[O, O, E]` and every triple of `V₇` has parity
`[O, O, O]`, while every legal move changes the parity of some coordinate, so no legal move joins
two triples of `V₆` or two triples of `V₇`. By the criteria for the values zero to five, every
sorted triple of `R` or `L` has one of those values, a triple of `D` that has none of them has
parity `[O, O, E]` or `[O, O, O]`, and a triple of `U` that has none of them lies in `V₆`, by
`princessRosesHelper_five_or_six_of_mem_U`. Hence a sorted triple outside `V₆` of none of the
values zero to five lies in `D` and has parity `[O, O, O]`, and the move to `[x, y, z - 1]` leads
into `V₆`; and every sorted triple of none of the values zero to six lies in `V₇`.

## Main results

* `MetaMathlibExt.princessRosesHelper_equiv_nimHeap_six_iff_of_mem_U`: for `x ≤ y ≤ z` in `U`,
  the positions of P&R Helper equivalent to `*6`, and the absence of positions equivalent to
  `*7`.

## Implementation notes

The value-six and value-seven criteria on `D`,
`MetaMathlibExt.princessRosesHelper_equiv_nimHeap_six_iff_of_mem_D` and
`MetaMathlibExt.princessRosesHelper_equiv_nimHeap_seven_iff_of_mem_D`, are public for the part of
Theorem 13 about the region `D`.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 3.2, Theorem 13 (seventh and eighth bullets, p. 13).
  <https://math.colgate.edu/~integers/aag4/aag4.pdf>
-/

namespace MetaMathlibExt

open SpragueGrundy

-- The sorted triples of value six in Theorem 13: those of `U` (`z < x + y`, `y ≤ 2x + 1`) of the
-- form `[x, x + 2, x + 5]` with `x ≡ 1 (mod 8)`, and those of `D` (`z ≥ x + y`, `y > 2x`) of
-- parity `[O, O, E]`.
private def ValueSix (x y z : ℕ) : Prop :=
  (z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1) ∨
    (x + y ≤ z ∧ 2 * x < y ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 0)

-- The sorted triples of value seven in Theorem 13: those of `D` of parity `[O, O, O]`.
private def ValueSeven (x y z : ℕ) : Prop :=
  x + y ≤ z ∧ 2 * x < y ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1

/-! ### No move joins two triples of value six, or two of value seven -/

-- Every triple of `ValueSix` has parity `[O, O, E]`, and every legal move changes the parity of
-- some coordinate.
private theorem not_valueSix_of_mem_moves {x y z x' y' z' : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hm : (x', y', z') ∈ princessRosesHelperMoves (x, y, z)) (h : ValueSix x y z) :
    ¬ ValueSix x' y' z' := by
  have hm' := (mem_princessRosesHelperMoves_of_le hxy hyz).mp hm
  simp only [Prod.mk.injEq] at hm'
  unfold ValueSix at h ⊢
  rcases hm' with ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, hlt, rfl, rfl, rfl⟩ |
      ⟨hx, hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ |
      ⟨hlt, rfl, rfl, rfl⟩ <;>
    omega

-- Every triple of `ValueSeven` has parity `[O, O, O]`, and every legal move changes the parity of
-- some coordinate.
private theorem not_valueSeven_of_mem_moves {x y z x' y' z' : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hm : (x', y', z') ∈ princessRosesHelperMoves (x, y, z)) (h : ValueSeven x y z) :
    ¬ ValueSeven x' y' z' := by
  have hm' := (mem_princessRosesHelperMoves_of_le hxy hyz).mp hm
  simp only [Prod.mk.injEq] at hm'
  unfold ValueSeven at h ⊢
  rcases hm' with ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, hlt, rfl, rfl, rfl⟩ |
      ⟨hx, hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ |
      ⟨hlt, rfl, rfl, rfl⟩ <;>
    omega

/-! ### Sorted triples of none of the values zero to five -/

-- In `U`, a sorted triple of none of the values zero to five is `[x, x + 2, x + 5]` with
-- `x ≡ 1 (mod 8)`.
private theorem six_of_mem_U_of_forall_lt_six {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hU : z < x + y ∧ y ≤ 2 * x + 1)
    (h : ∀ m < 6, ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) :
    y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1 := by
  rcases princessRosesHelper_five_or_six_of_mem_U x y z hxy hyz hU (fun m hm => h m (by omega))
    with h' | h'
  · exact (h 5 (by decide)
      ((princessRosesHelper_equiv_nimHeap_five_iff_of_mem_U x y z hxy hyz hU).2 h')).elim
  · exact h'

-- In `R`, every sorted triple has one of the values zero to five: it is all even or `[E, O, O]`,
-- or `y + z - x` modulo 4 and the parity of `x` give it the value one, three, four or five.
private theorem false_of_mem_R_of_forall_lt_six {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hR : z < x + y ∧ 2 * x + 1 < y)
    (h : ∀ m < 6, ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) : False := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  clear h
  rw [princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz, Nat.even_iff, Nat.even_iff,
    Nat.even_iff] at h0
  rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add x y z hxy hyz hR.1, Prod.mk.injEq,
    Prod.mk.injEq] at h1
  simp only [not_or] at h1
  obtain ⟨-, -, -, -, h1⟩ := h1
  rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R x y z hxy hyz hR, Nat.even_iff,
    Nat.odd_iff, Nat.odd_iff] at h2
  rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_R x y z hxy hyz hR] at h3
  rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_R x y z hxy hyz hR, Nat.odd_iff] at h4
  rw [princessRosesHelper_equiv_nimHeap_five_iff_of_mem_R x y z hxy hyz hR, Nat.odd_iff] at h5
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    omega

-- In `L`, every sorted triple has one of the values zero to five: for odd `y`, `y + 2z - 2x` is
-- odd, which gives it the value two or three, and each parity pattern with `y` even gives it the
-- value zero, one, four or five.
private theorem false_of_mem_L_of_forall_lt_six {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hL : x + y ≤ z ∧ y ≤ 2 * x)
    (h : ∀ m < 6, ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) : False := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  clear h
  rw [princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz, Nat.even_iff, Nat.even_iff,
    Nat.even_iff] at h0
  rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hL.1, Nat.even_iff,
    Nat.even_iff, Nat.odd_iff] at h1
  rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L x y z hxy hyz hL] at h2
  rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_L x y z hxy hyz hL] at h3
  rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_L x y z hxy hyz hL, Nat.odd_iff,
    Nat.even_iff, Nat.odd_iff] at h4
  rw [princessRosesHelper_equiv_nimHeap_five_iff_of_mem_L x y z hxy hyz hL, Nat.odd_iff,
    Nat.even_iff, Nat.even_iff] at h5
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · clear h2 h3
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
      omega
  · clear h0 h1 h4 h5
    omega

-- In `D`, a sorted triple of none of the values zero to five has `x` and `y` odd: every other
-- parity pattern gives it one of those values.
private theorem odd_odd_of_mem_D_of_forall_lt_six {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hD : x + y ≤ z ∧ 2 * x < y)
    (h : ∀ m < 6, ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) :
    x % 2 = 1 ∧ y % 2 = 1 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  clear h
  rw [princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz, Nat.even_iff, Nat.even_iff,
    Nat.even_iff] at h0
  rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hD.1, Nat.even_iff,
    Nat.even_iff, Nat.odd_iff] at h1
  rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D x y z hxy hyz hD, Nat.even_iff,
    Nat.odd_iff, Nat.odd_iff] at h2
  rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_D x y z hxy hyz hD, Nat.even_iff,
    Nat.odd_iff, Nat.even_iff] at h3
  rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_D x y z hxy hyz hD, Nat.odd_iff,
    Nat.even_iff, Nat.odd_iff] at h4
  rw [princessRosesHelper_equiv_nimHeap_five_iff_of_mem_D x y z hxy hyz hD, Nat.odd_iff,
    Nat.even_iff, Nat.even_iff] at h5
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
    omega

/-! ### The sorted triples of value six -/

-- No triple of value six in `U` has any of the values zero to five there.
private theorem not_lt_six_of_six_of_mem_U {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hU : z < x + y ∧ y ≤ 2 * x + 1) (h : y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1) {m : ℕ}
    (hm : m < 6) : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m) := by
  intro he
  obtain ⟨rfl, rfl, hx⟩ := h
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [princessRosesHelper_equiv_nimHeap_zero_iff _ _ _ hxy hyz, Nat.even_iff, Nat.even_iff,
      Nat.even_iff] at he
    omega
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add _ _ _ hxy hyz hU.1, Prod.mk.injEq,
      Prod.mk.injEq] at he
    omega
  · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U _ _ _ hxy hyz hU] at he
    simp only [Nat.odd_iff, Nat.even_iff] at he
    omega
  · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_U _ _ _ hxy hyz hU] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Nat.odd_iff,
      Nat.even_iff] at he
    omega
  · -- The triple meets the seventh exception of case (f) of the value four.
    rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_U _ _ _ hxy hyz hU] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Nat.even_iff] at he
    rcases he with he | he | he | he | he | ⟨-, -, -, he⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact he (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨trivial, trivial, hx⟩)))))))
  · rw [princessRosesHelper_equiv_nimHeap_five_iff_of_mem_U _ _ _ hxy hyz hU] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    omega

-- A triple of `D` with `x` and `y` odd has none of the values zero to five there: its parity,
-- `[O, O, E]` or `[O, O, O]`, is none of the parities of those values in `D`.
private theorem not_lt_six_of_mem_D {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hD : x + y ≤ z ∧ 2 * x < y) (hx : x % 2 = 1) (hy : y % 2 = 1) {m : ℕ} (hm : m < 6) :
    ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m) := by
  intro he
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz, Nat.even_iff] at he
    omega
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hD.1,
      Nat.even_iff] at he
    omega
  · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D x y z hxy hyz hD, Nat.even_iff] at he
    omega
  · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_D x y z hxy hyz hD,
      Nat.even_iff] at he
    omega
  · rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_D x y z hxy hyz hD, Nat.even_iff] at he
    obtain ⟨-, he, -⟩ := he
    omega
  · rw [princessRosesHelper_equiv_nimHeap_five_iff_of_mem_D x y z hxy hyz hD, Nat.even_iff] at he
    obtain ⟨-, he, -⟩ := he
    omega

-- From a sorted triple outside `ValueSix` of none of the values zero to five, a move reaches
-- `ValueSix`: such a triple lies in `D` and has parity `[O, O, O]`, and the move to
-- `[x, y, z - 1]` reaches parity `[O, O, E]` in `D`.
private theorem exists_valueSix_mem_moves {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ∀ m < 6, ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) (h6 : ¬ ValueSix x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueSix x' y' z' := by
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · exact (h6 (.inl ⟨hUR, hU, six_of_mem_U_of_forall_lt_six hxy hyz ⟨hUR, hU⟩ h⟩)).elim
    · exact (false_of_mem_R_of_forall_lt_six hxy hyz ⟨hUR, hR⟩ h).elim
  · rcases le_or_gt y (2 * x) with hL | hD
    · exact (false_of_mem_L_of_forall_lt_six hxy hyz ⟨hLD, hL⟩ h).elim
    · obtain ⟨hx, hy⟩ := odd_odd_of_mem_D_of_forall_lt_six hxy hyz ⟨hLD, hD⟩ h
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz
      · exact (h6 (.inr ⟨hLD, hD, hx, hy, hz⟩)).elim
      · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
          .inr ⟨by omega, hD, hx, hy, by omega⟩⟩

-- The sorted triples of value six are those of `ValueSix`.
private theorem princessRosesHelper_equiv_nimHeap_six_iff_valueSix {x y z : ℕ} (hxy : x ≤ y)
    (hyz : y ≤ z) : Equiv (princessRosesHelper (x, y, z)) (nimHeap 6) ↔ ValueSix x y z := by
  refine equiv_nimHeap_iff_mem_of_forall_mem_iff (princessRosesHelper (x, y, z)) 6
    {p | p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2} {p | ValueSix p.1 p.2.1 p.2.2} ?_ ?_
    (p := (x, y, z)) ⟨hxy, hyz⟩
  · rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ hq
    obtain ⟨-, -, -, hab, hbc, -⟩ := mem_princessRosesHelperMoves.mp hq
    exact ⟨hab, hbc⟩
  · rintro ⟨a, b, c⟩ ⟨hab, hbc⟩
    dsimp only at hab hbc
    -- Changing the start of the helper game gives the helper game started there.
    change ValueSix a b c ↔ (∀ m < 6, ¬ Equiv (princessRosesHelper (a, b, c)) (nimHeap m)) ∧
      ∀ q ∈ princessRosesHelperMoves (a, b, c), ¬ ValueSix q.1 q.2.1 q.2.2
    constructor
    · intro hV
      refine ⟨fun m hm => ?_, fun ⟨a', b', c'⟩ hq => not_valueSix_of_mem_moves hab hbc hq hV⟩
      rcases hV with ⟨hUR, hU, hV⟩ | ⟨hLD, hD, hx, hy, -⟩
      · exact not_lt_six_of_six_of_mem_U hab hbc ⟨hUR, hU⟩ hV hm
      · exact not_lt_six_of_mem_D hab hbc ⟨hLD, hD⟩ hx hy hm
    · rintro ⟨h, hnone⟩
      by_contra hV
      obtain ⟨a', b', c', hq, hV'⟩ := exists_valueSix_mem_moves hab hbc h hV
      exact hnone (a', b', c') hq hV'

/-! ### The sorted triples of value seven -/

-- Every sorted triple of none of the values zero to six lies in `ValueSeven`: in `U` it would
-- have the value six, in `R` and `L` it would have one of the values zero to five, and in `D` it
-- has `x` and `y` odd, and `z` odd as parity `[O, O, E]` gives it the value six.
private theorem valueSeven_of_forall_lt_seven {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ∀ m < 7, ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) : ValueSeven x y z := by
  have h6 := mt (princessRosesHelper_equiv_nimHeap_six_iff_valueSix hxy hyz).2 (h 6 (by decide))
  have h' : ∀ m < 6, ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m) :=
    fun m hm => h m (by omega)
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · exact (h6 (.inl ⟨hUR, hU, six_of_mem_U_of_forall_lt_six hxy hyz ⟨hUR, hU⟩ h'⟩)).elim
    · exact (false_of_mem_R_of_forall_lt_six hxy hyz ⟨hUR, hR⟩ h').elim
  · rcases le_or_gt y (2 * x) with hL | hD
    · exact (false_of_mem_L_of_forall_lt_six hxy hyz ⟨hLD, hL⟩ h').elim
    · obtain ⟨hx, hy⟩ := odd_odd_of_mem_D_of_forall_lt_six hxy hyz ⟨hLD, hD⟩ h'
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz
      · exact (h6 (.inr ⟨hLD, hD, hx, hy, hz⟩)).elim
      · exact ⟨hLD, hD, hx, hy, hz⟩

-- The sorted triples of value seven are those of `ValueSeven`.
private theorem princessRosesHelper_equiv_nimHeap_seven_iff_valueSeven {x y z : ℕ} (hxy : x ≤ y)
    (hyz : y ≤ z) : Equiv (princessRosesHelper (x, y, z)) (nimHeap 7) ↔ ValueSeven x y z := by
  refine equiv_nimHeap_iff_mem_of_forall_mem_iff (princessRosesHelper (x, y, z)) 7
    {p | p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2} {p | ValueSeven p.1 p.2.1 p.2.2} ?_ ?_
    (p := (x, y, z)) ⟨hxy, hyz⟩
  · rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ hq
    obtain ⟨-, -, -, hab, hbc, -⟩ := mem_princessRosesHelperMoves.mp hq
    exact ⟨hab, hbc⟩
  · rintro ⟨a, b, c⟩ ⟨hab, hbc⟩
    dsimp only at hab hbc
    -- Changing the start of the helper game gives the helper game started there.
    change ValueSeven a b c ↔ (∀ m < 7, ¬ Equiv (princessRosesHelper (a, b, c)) (nimHeap m)) ∧
      ∀ q ∈ princessRosesHelperMoves (a, b, c), ¬ ValueSeven q.1 q.2.1 q.2.2
    constructor
    · intro hV
      refine ⟨fun m hm => ?_, fun ⟨a', b', c'⟩ hq => not_valueSeven_of_mem_moves hab hbc hq hV⟩
      obtain ⟨hLD, hD, hx, hy, hz⟩ := hV
      rcases (by omega : m < 6 ∨ m = 6) with hm' | rfl
      · exact not_lt_six_of_mem_D hab hbc ⟨hLD, hD⟩ hx hy hm'
      · rw [princessRosesHelper_equiv_nimHeap_six_iff_valueSix hab hbc]
        rintro (⟨h, -⟩ | ⟨-, -, -, -, h⟩) <;> omega
    · exact fun ⟨h, _⟩ => valueSeven_of_forall_lt_seven hab hbc h

/-- **P&R Helper positions of Sprague–Grundy value 6 or 7 on region U.** For natural numbers
$x \le y \le z$ with $z < x + y$ and $y \le 2x + 1$ (the region $U$), the P&R Helper game started
at $[x, y, z]$ is equivalent to the Nim heap of size $6$ (that is, has Sprague–Grundy value $6$)
if and only if $y = x + 2$, $z = x + 5$ and $x \equiv 1 \pmod 8$; and it is never equivalent to
the Nim heap of size $7$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 13 (`integers-2026-G4-thm-13`), values `6` and `7`
on `U`. -/
public theorem princessRosesHelper_equiv_nimHeap_six_iff_of_mem_U (x y z : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hU : z < x + y ∧ y ≤ 2 * x + 1) :
    (Equiv (princessRosesHelper (x, y, z)) (nimHeap 6) ↔
        y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1) ∧
      ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 7) := by
  refine ⟨?_, ?_⟩
  · rw [princessRosesHelper_equiv_nimHeap_six_iff_valueSix hxy hyz]
    constructor
    · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
      · exact h
      · omega
    · exact fun h => .inl ⟨hU.1, hU.2, h⟩
  · rw [princessRosesHelper_equiv_nimHeap_seven_iff_valueSeven hxy hyz]
    rintro ⟨h, -⟩
    omega

-- For `x ≤ y ≤ z` with `z ≥ x + y` and `y > 2x` (the region `D`), `[x, y, z]` has value six
-- exactly when it has parity `[O, O, E]` (Theorem 13, seventh bullet). It is public for the
-- statement of Theorem 13 about the region `D`.
public theorem princessRosesHelper_equiv_nimHeap_six_iff_of_mem_D (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hD : x + y ≤ z ∧ 2 * x < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 6) ↔ Odd x ∧ Odd y ∧ Even z := by
  rw [princessRosesHelper_equiv_nimHeap_six_iff_valueSix hxy hyz, Nat.odd_iff, Nat.odd_iff,
    Nat.even_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, h⟩)
    · omega
    · exact h
  · exact fun h => .inr ⟨hD.1, hD.2, h⟩

-- For `x ≤ y ≤ z` with `z ≥ x + y` and `y > 2x` (the region `D`), `[x, y, z]` has value seven
-- exactly when it has parity `[O, O, O]` (Theorem 13, eighth bullet). It is public for the
-- statement of Theorem 13 about the region `D`.
public theorem princessRosesHelper_equiv_nimHeap_seven_iff_of_mem_D (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hD : x + y ≤ z ∧ 2 * x < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 7) ↔ Odd x ∧ Odd y ∧ Odd z := by
  rw [princessRosesHelper_equiv_nimHeap_seven_iff_valueSeven hxy hyz, Nat.odd_iff, Nat.odd_iff,
    Nat.odd_iff]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hD.1, hD.2, h⟩⟩

end MetaMathlibExt
