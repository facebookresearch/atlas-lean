/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessRosesHelperValueFour
import MathlibExt.GameTheory.SpragueGrundyValues

/-!
# P&R Helper positions of Sprague–Grundy value five

Let `x ≤ y ≤ z` be natural numbers. Theorem 13 of Friedman's paper lists the positions `[x, y, z]`
of P&R Helper that have Sprague–Grundy value five, that is, are equivalent to the Nim heap `*5`,
region by region: seven cases on `U` (`z < x + y`, `y ≤ 2x + 1`), the conditions that `x` is odd
and `y + z - x ≡ 2 (mod 4)` on `R` (`z < x + y`, `y > 2x + 1`), and the parity pattern
`[O, E, E]` on `L ∪ D` (`z ≥ x + y`).

A position has value five exactly when it has none of the values zero to four and none of its
options has value five (`equiv_nimHeap_iff_mem_of_forall_mem_iff`). The sorted triples of the
values zero to four are known from `PrincessRosesHelper` and `PrincessRosesHelperValueOne` to
`PrincessRosesHelperValueFour`. The proof checks three facts about the set `V` of sorted triples
that Theorem 13 lists for the value five: no triple of `V` has any of the values zero to four, no
legal move joins two triples of `V`, and from every other sorted triple of none of those values
some legal move leads into `V`. Such a triple lies in `U` or in `D`. In `U` it is
`[x, x + 2, x + 5]` with `x ≡ 1 (mod 8)`, by `princessRosesHelper_five_or_six_of_mem_U`, and the
move to `[x - 1, x + 1, x + 4]` leads into `V`. In `D` it has parity `[O, O, E]` or `[O, O, O]`,
and the move to `[x, y - 1, z]`, respectively `[x, y - 1, z - 1]`, leads to parity `[O, E, E]` in
`L ∪ D`.

## Main results

* `MetaMathlibExt.princessRosesHelper_equiv_nimHeap_five_iff_of_mem_U`: for `x ≤ y ≤ z` in `U`,
  the positions of P&R Helper equivalent to `*5`.

## Implementation notes

The value-five criteria on `R`, `L` and `D`,
`MetaMathlibExt.princessRosesHelper_equiv_nimHeap_five_iff_of_mem_R`, `…_of_mem_L` and
`…_of_mem_D`, are public for the parts of Theorem 13 about the other values, since a position in
one region can have options in another.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 3.2, Theorem 13 (sixth bullet, p. 13).
  <https://math.colgate.edu/~integers/aag4/aag4.pdf>
-/

namespace MetaMathlibExt

open SpragueGrundy

-- The sorted triples of value five in the region `U` (`z < x + y`, `y ≤ 2x + 1`): the cases of
-- Theorem 13, in order, with the first split into its two triples. For `x ≤ y`,
-- `(y + z) % 8 = (x + 7) % 8` says `y + z - x ≡ 7 (mod 8)`; `z + 2 < x + y` says
-- `x + y - z > 2`, and `z + 3 = x + y` says `z = x + y - 3`. The statement avoids truncated
-- subtraction, which `omega` splits on.
private def ValueFiveU (x y z : ℕ) : Prop :=
  (x = 3 ∧ y = 4 ∧ z = 4) ∨
    (x = 7 ∧ y = 8 ∧ z = 9) ∨
    (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8) ∨
    (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
    (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) ∨
    (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1) ∨
    ((y + z) % 8 = (x + 7) % 8 ∧ x + 4 < z ∧ y = x + 2 ∧ z + 2 < x + y) ∨
    ((y + z) % 8 = (x + 7) % 8 ∧ z + 3 = x + y ∧ x + 2 < y ∧ y ≤ 2 * x)

-- The sorted triples of value five in Theorem 13: those of `U`, those of `R` (`z < x + y`,
-- `y > 2x + 1`) with `x` odd and `y + z - x ≡ 2 (mod 4)`, and those of `L ∪ D` (`z ≥ x + y`) of
-- parity `[O, E, E]`.
private def ValueFive (x y z : ℕ) : Prop :=
  (z < x + y ∧ y ≤ 2 * x + 1 ∧ ValueFiveU x y z) ∨
    (z < x + y ∧ 2 * x + 1 < y ∧ x % 2 = 1 ∧ (y + z) % 4 = (x + 2) % 4) ∨
    (x + y ≤ z ∧ x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 0)

section constructors

variable {x y z : ℕ}

private theorem valueFive_a₁ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 3 ∧ y = 4 ∧ z = 4) :
    ValueFive x y z :=
  .inl ⟨h.1, h.2.1, .inl h.2.2⟩

private theorem valueFive_a₂ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 7 ∧ y = 8 ∧ z = 9) :
    ValueFive x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inl h.2.2)⟩

private theorem valueFive_b (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧
    x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8) : ValueFive x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inl h.2.2))⟩

private theorem valueFive_c (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧
    x ≠ 3 ∧ x ≠ 7) : ValueFive x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inl h.2.2)))⟩

private theorem valueFive_d (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) :
    ValueFive x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inl h.2.2))))⟩

private theorem valueFive_e (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1) :
    ValueFive x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inl h.2.2)))))⟩

private theorem valueFive_f (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 7) % 8 ∧
    x + 4 < z ∧ y = x + 2 ∧ z + 2 < x + y) : ValueFive x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inl h.2.2))))))⟩

private theorem valueFive_g (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 7) % 8 ∧
    z + 3 = x + y ∧ x + 2 < y ∧ y ≤ 2 * x) : ValueFive x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr h.2.2))))))⟩

private theorem valueFive_R
    (h : z < x + y ∧ 2 * x + 1 < y ∧ x % 2 = 1 ∧ (y + z) % 4 = (x + 2) % 4) : ValueFive x y z :=
  .inr (.inl h)

private theorem valueFive_LD (h : x + y ≤ z ∧ x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 0) :
    ValueFive x y z :=
  .inr (.inr h)

end constructors

-- On `U`, `ValueFive` says what Theorem 13 lists for the value five, with its two triples written
-- out.
private theorem valueFive_iff_rhs_of_mem_U {x y z : ℕ} (hxy : x ≤ y)
    (hU : z < x + y ∧ y ≤ 2 * x + 1) :
    ValueFive x y z ↔
      ((x = 3 ∧ y = 4 ∧ z = 4) ∨ (x = 7 ∧ y = 8 ∧ z = 9)) ∨
        (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8) ∨
        (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
        (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) ∨
        (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1) ∨
        ((y + z - x) % 8 = 7 ∧ x + 4 < z ∧ y = x + 2 ∧ 2 < x + y - z) ∨
        ((y + z - x) % 8 = 7 ∧ z = x + y - 3 ∧ x + 2 < y ∧ y ≤ 2 * x) := by
  have hsub : x ≤ y + z := Nat.le_add_right_of_le hxy
  constructor
  · intro h
    unfold ValueFive ValueFiveU at h
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, h.2.1, h.2.2.1, by omega⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, h.2.2.1, h.2.2.2⟩)))))
    · exfalso
      omega
    · exfalso
      omega
  · rintro ((h | h) | h | h | h | h | h | h)
    · exact valueFive_a₁ ⟨hU.1, hU.2, h⟩
    · exact valueFive_a₂ ⟨hU.1, hU.2, h⟩
    · exact valueFive_b ⟨hU.1, hU.2, h⟩
    · exact valueFive_c ⟨hU.1, hU.2, h⟩
    · exact valueFive_d ⟨hU.1, hU.2, h⟩
    · exact valueFive_e ⟨hU.1, hU.2, h⟩
    · exact valueFive_f ⟨hU.1, hU.2, by omega, h.2.1, h.2.2.1, by omega⟩
    · exact valueFive_g ⟨hU.1, hU.2, by omega, by omega, h.2.2.1, h.2.2.2⟩

/-! ### No move joins two triples of value five -/

-- Each lemma below fixes one move, from `p` to `q = (a, b, c)`, and compares every case of
-- `ValueFive` at `p` with every case at `q`; writing `p` as `q` plus the move avoids truncated
-- subtraction.

private theorem not_valueFive_of_add_one_add_one_add_one {a b c : ℕ}
    (h : ValueFive (a + 1) (b + 1) (c + 1)) : ¬ ValueFive a b c := by
  intro h'
  unfold ValueFive ValueFiveU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFive_of_add_one {a b c : ℕ}
    (h : ValueFive (a + 1) b c) : ¬ ValueFive a b c := by
  intro h'
  unfold ValueFive ValueFiveU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFive_of_add_one_add_two_add_one {a b c : ℕ}
    (h : ValueFive (a + 1) (b + 2) (c + 1)) : ¬ ValueFive a b c := by
  intro h'
  unfold ValueFive ValueFiveU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFive_of_add_one_add_one_add_two {a b c : ℕ} (hbc : b ≤ c)
    (h : ValueFive (a + 1) (b + 1) (c + 2)) : ¬ ValueFive a b c := by
  intro h'
  unfold ValueFive ValueFiveU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFive_of_add_zero_add_one_add_zero {a b c : ℕ} (hbc : b ≤ c)
    (h : ValueFive a (b + 1) c) : ¬ ValueFive a b c := by
  intro h'
  unfold ValueFive ValueFiveU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFive_of_add_zero_add_one_add_one {a b c : ℕ} (hbc : b ≤ c)
    (h : ValueFive a (b + 1) (c + 1)) : ¬ ValueFive a b c := by
  intro h'
  unfold ValueFive ValueFiveU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFive_of_add_zero_add_zero_add_one {a b c : ℕ} (hbc : b ≤ c)
    (h : ValueFive a b (c + 1)) : ¬ ValueFive a b c := by
  intro h'
  unfold ValueFive ValueFiveU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

-- No legal move leads from a triple of value five to another one.
private theorem not_valueFive_of_mem_moves {x y z x' y' z' : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hm : (x', y', z') ∈ princessRosesHelperMoves (x, y, z)) (h : ValueFive x y z) :
    ¬ ValueFive x' y' z' := by
  have hm' := (mem_princessRosesHelperMoves_of_le hxy hyz).mp hm
  simp only [Prod.mk.injEq] at hm'
  rcases hm' with ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, hlt, rfl, rfl, rfl⟩ |
      ⟨hx, hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFive_of_add_one_add_one_add_one h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using not_valueFive_of_add_one h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 2 := ⟨y - 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFive_of_add_one_add_two_add_one h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 2 := ⟨z - 2, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFive_of_add_one_add_one_add_two (by omega) h
  · obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFive_of_add_zero_add_one_add_zero (by omega) h
  · obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFive_of_add_zero_add_one_add_one (by omega) h
  · obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFive_of_add_zero_add_zero_add_one (by omega) h

/-! ### Reaching value five

From a sorted triple outside `ValueFive` of none of the values zero to four, a move reaches
`ValueFive`. -/

-- The residues used to choose a move, proved apart from the facts of each branch.
private theorem mod_four_cases (s : ℕ) : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by
  omega


-- In `U`, a sorted triple of none of the values zero to four that is not in `ValueFive` is
-- `[x, x + 2, x + 5]` with `x ≡ 1 (mod 8)` (`princessRosesHelper_five_or_six_of_mem_U`); the move
-- to `[x - 1, x + 1, x + 4]` reaches the case `f` of `ValueFive`.
private theorem exists_valueFive_of_mem_U {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1)
    (h : ∀ m < 5, ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) (h5 : ¬ ValueFive x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueFive x' y' z' := by
  rcases princessRosesHelper_five_or_six_of_mem_U x y z hxy hyz ⟨hUR, hU⟩ h with h' | h'
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h'
    exact (h5 ((valueFive_iff_rhs_of_mem_U hxy ⟨hUR, hU⟩).2 h')).elim
  · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFive_f ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

-- In `R`, the facts leave no sorted triple outside `ValueFive`: with `y + z - x ≡ 0` or
-- `≡ 2 (mod 4)` and `x` even, `y + z` is even, so the triple is `[E, O, O]` or all even.
private theorem false_of_mem_R {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (hUR : z < x + y)
    (hR : 2 * x + 1 < y) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1e : ¬ ((y + z - x) % 4 = 1 ∧ x + 1 < z)) (h2 : ¬ (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1))
    (h3 : ¬ ((y + z - x) % 4 = 3)) (h4 : ¬ (x % 2 = 1 ∧ (y + z - x) % 4 = 0))
    (h5 : ¬ ValueFive x y z) : False := by
  have h₅ := mt valueFive_R h5
  clear h5
  rcases mod_four_cases (y + z - x) with hs | hs | hs | hs
  · rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · clear h1e h3 h4 h₅
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> omega
    · exact h4 ⟨hx, hs⟩
  · exact h1e ⟨hs, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · clear h1e h3 h4 h₅
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> omega
    · exact h₅ ⟨hUR, hR, hx, by clear h₅ h4 h3 h2 h1e; omega⟩
  · exact h3 hs

-- In `L`, the facts leave no sorted triple outside `ValueFive`: for odd `y`, `y + 2z - 2x` is
-- odd, and each parity pattern with `y` even is excluded by one fact.
private theorem false_of_mem_L {x y z : ℕ} (hLD : x + y ≤ z) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1 : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1))
    (h2 : ¬ ((y + 2 * z - 2 * x) % 4 = 3)) (h3 : ¬ ((y + 2 * z - 2 * x) % 4 = 1))
    (h4 : ¬ (x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 1)) (h5 : ¬ ValueFive x y z) : False := by
  have h₅ := mt valueFive_LD h5
  clear h5
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · clear h2 h3
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · omega
    · exact h1 ⟨hx, hy, hz⟩
    · exact h₅ ⟨hLD, hx, hy, hz⟩
    · exact h4 ⟨hx, hy, hz⟩
  · clear hA h1 h4 h₅
    omega

-- In `D`, a sorted triple of none of the values zero to four that is not in `ValueFive` has
-- parity `[O, O, E]` or `[O, O, O]`; the move to `[x, y - 1, z]`, respectively
-- `[x, y - 1, z - 1]`, reaches parity `[O, E, E]` in `L ∪ D`.
private theorem exists_valueFive_of_mem_D {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hLD : x + y ≤ z) (hD : 2 * x < y) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1 : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1)) (h2 : ¬ (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1))
    (h3 : ¬ (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 0)) (h4 : ¬ (x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 1))
    (h5 : ¬ ValueFive x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueFive x' y' z' := by
  have h₅ := mt valueFive_LD h5
  clear h5
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · exfalso
    clear h4 h₅
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · omega
    · exact h1 ⟨hx, hy, hz⟩
    · exact h3 ⟨hx, hy, hz⟩
    · exact h2 ⟨hx, hy, hz⟩
  clear hA h1 h2 h3
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · exact (h₅ ⟨hLD, hx, hy, hz⟩).elim
  · exact (h4 ⟨hx, hy, hz⟩).elim
  · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFive_LD ⟨by omega, hx, by omega, hz⟩⟩
  · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFive_LD ⟨by omega, hx, by omega, by omega⟩⟩

-- From a sorted triple of none of the values zero to four that is not in `ValueFive`, a legal
-- move reaches `ValueFive`.
private theorem exists_valueFive_mem_moves {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ∀ m < 5, ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) (h5 : ¬ ValueFive x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueFive x' y' z' := by
  have h0 := h 0 (by decide)
  rw [princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz, Nat.even_iff, Nat.even_iff,
    Nat.even_iff] at h0
  have hA : 0 < x % 2 + y % 2 + z % 2 := by omega
  clear h0
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · exact exists_valueFive_of_mem_U hxy hyz hUR hU h h5
    · exfalso
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      have h3 := h 3 (by decide)
      have h4 := h 4 (by decide)
      clear h
      rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add x y z hxy hyz hUR, Prod.mk.injEq,
        Prod.mk.injEq] at h1
      simp only [not_or] at h1
      rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩] at h3
      rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩,
        Nat.odd_iff] at h4
      exact false_of_mem_R hxy hyz hUR hR hA h1.2.2.2.2 h2 h3 h4 h5
  · have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    clear h
    rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hLD, Nat.even_iff,
      Nat.even_iff, Nat.odd_iff] at h1
    rcases le_or_gt y (2 * x) with hL | hD
    · exfalso
      rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩] at h2
      rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩] at h3
      rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩,
        Nat.odd_iff, Nat.even_iff, Nat.odd_iff] at h4
      exact false_of_mem_L hLD hA h1 h2 h3 h4 h5
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.even_iff, Nat.odd_iff, Nat.even_iff] at h3
      rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.odd_iff, Nat.even_iff, Nat.odd_iff] at h4
      exact exists_valueFive_of_mem_D hxy hyz hLD hD hA h1 h2 h3 h4 h5

/-! ### The sorted triples of value five -/

-- No triple of value five is all even.
private theorem not_allEven_of_valueFive {x y z : ℕ} (h : ValueFive x y z) :
    ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) := by
  unfold ValueFive ValueFiveU at h
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h⟩ | h | h <;> omega

-- No triple of value five has value one.
private theorem not_valueOne_of_valueFive {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ValueFive x y z) : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1) := by
  intro h1
  -- With `x ≤ y + z`, `omega` need not split on the truncated subtraction.
  have hsub : x ≤ y + z := Nat.le_add_right_of_le hxy
  unfold ValueFive ValueFiveU at h
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add x y z hxy hyz hUR, Prod.mk.injEq,
      Prod.mk.injEq] at h1
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
      rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h⟩ | h | ⟨h, -⟩ <;>
      omega
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hLD, Nat.even_iff,
      Nat.even_iff, Nat.odd_iff] at h1
    rcases h with ⟨h₁, -⟩ | ⟨h₁, -⟩ | h <;> omega

-- No triple of value five has value two.
private theorem not_valueTwo_of_valueFive {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ValueFive x y z) : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 2) := by
  intro h2
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U x y z hxy hyz ⟨hUR, hU⟩] at h2
      simp only [Nat.odd_iff, Nat.even_iff] at h2
      -- Name the truncated differences, which `omega` would otherwise split on.
      generalize hs₀ : y + z - x = s at h2
      generalize hw₁ : x + y - 1 = w₁ at h2
      generalize hw₂ : x + y - 2 = w₂ at h2
      have : x + s = y + z := by omega
      have : w₁ + 1 = x + y := by omega
      unfold ValueFive ValueFiveU at h
      rcases h with ⟨-, -, h | h | h | h | h | h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
      all_goals omega
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      unfold ValueFive at h
      rcases h with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -⟩ <;> omega
  · rcases le_or_gt y (2 * x) with hL | hD
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩] at h2
      unfold ValueFive at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩ <;> omega
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      unfold ValueFive at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega

-- No triple of value five has value three. In `U`, the cases `f` and `g` of `ValueFive` have
-- `y + z - x ≡ 7 (mod 8)` and meet the first, respectively the second, exception of case (g) of
-- the value three.
private theorem not_valueThree_of_valueFive {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ValueFive x y z) : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 3) := by
  intro h3
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_U x y z hxy hyz ⟨hUR, hU⟩] at h3
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Nat.odd_iff,
        Nat.even_iff] at h3
      generalize hs₀ : y + z - x = s at h3
      generalize hw₂ : x + y - 2 = w₂ at h3
      generalize hv : x + y - z = v at h3
      have : x + s = y + z := by omega
      have : v + z = x + y := by omega
      unfold ValueFive ValueFiveU at h
      rcases h with ⟨-, -, h | h | h | h | h | h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
      all_goals omega
    · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩] at h3
      unfold ValueFive at h
      rcases h with ⟨-, h, -⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩ <;> omega
  · rcases le_or_gt y (2 * x) with hL | hD
    · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩] at h3
      unfold ValueFive at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩ <;> omega
    · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.even_iff, Nat.odd_iff, Nat.even_iff] at h3
      unfold ValueFive at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega

-- No triple of value five in `U` has value four there. The two lemmas below treat the cases
-- (a)–(e) and (f) of `princessRosesHelper_equiv_nimHeap_four_iff_of_mem_U`.
private theorem not_valueFour_ae_of_valueFive {x y z : ℕ} (hUR : z < x + y) (h : ValueFive x y z)
    (h4 : ((x = 2 ∧ y = 3 ∧ z = 3) ∨ (x = 5 ∧ y = 6 ∧ z = 7) ∨ (x = 4 ∧ y = 4 ∧ z = 5) ∨
        (x = 7 ∧ y = 8 ∧ z = 8)) ∨
      (y = x ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2 ∧ x ≠ 6) ∨
      (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1 ∧ x ≠ 5) ∨
      (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
      (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 1)) : False := by
  unfold ValueFive ValueFiveU at h
  rcases h4 with (h4 | h4 | h4 | h4) | h4 | h4 | h4 | h4 <;>
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;>
    omega

-- The cases `b`–`e` of `ValueFive` are four of the exceptions of case (f) of the value four, and
-- the other cases have `y + z - x ≢ 0 (mod 4)`.
private theorem not_valueFour_f_of_valueFive {x y z : ℕ} (hxy : x ≤ y) (hUR : z < x + y)
    (hU : y ≤ 2 * x + 1) (h : ValueFive x y z)
    (h4 : (y + z - x) % 4 = 0 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ x + 2 < z ∧
      ¬ ((x = 5 ∧ y = 5 ∧ z = 8) ∨
        (x + 4 < z ∧ (y + z - x) % 8 = 4 ∧ x = y) ∨
        (x + 5 < z ∧ (y + z - x) % 8 = 0 ∧ x = y) ∨
        (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8) ∨
        (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
        (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) ∨
        (y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1) ∨
        (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1))) : False := by
  obtain ⟨hs, -, -, he⟩ := h4
  simp only [not_or] at he
  obtain ⟨-, -, -, e₄, e₅, e₆, -, e₈⟩ := he
  generalize hs₀ : y + z - x = s at hs
  have : x + s = y + z := by omega
  clear hs₀
  unfold ValueFive ValueFiveU at h
  rcases h with ⟨-, -, h | h | h | h | h | h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · clear e₄ e₅ e₆ e₈
    omega
  · clear e₄ e₅ e₆ e₈
    omega
  · exact e₄ h
  · exact e₅ h
  · exact e₆ h
  · exact e₈ h
  all_goals
    clear e₄ e₅ e₆ e₈
    omega

-- No triple of value five has value four.
private theorem not_valueFour_of_valueFive {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ValueFive x y z) : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 4) := by
  intro h4
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_U x y z hxy hyz ⟨hUR, hU⟩] at h4
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Nat.even_iff] at h4
      rcases h4 with h4 | h4 | h4 | h4 | h4 | h4
      · exact not_valueFour_ae_of_valueFive hUR h (.inl h4)
      · exact not_valueFour_ae_of_valueFive hUR h (.inr (.inl h4))
      · exact not_valueFour_ae_of_valueFive hUR h (.inr (.inr (.inl h4)))
      · exact not_valueFour_ae_of_valueFive hUR h (.inr (.inr (.inr (.inl h4))))
      · exact not_valueFour_ae_of_valueFive hUR h (.inr (.inr (.inr (.inr h4))))
      · exact not_valueFour_f_of_valueFive hxy hUR hU h h4
    · rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩,
        Nat.odd_iff] at h4
      unfold ValueFive at h
      rcases h with ⟨-, h, -⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩ <;> omega
  · rcases le_or_gt y (2 * x) with hL | hD
    · rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩,
        Nat.odd_iff, Nat.even_iff, Nat.odd_iff] at h4
      unfold ValueFive at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h⟩ <;> omega
    · rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.odd_iff, Nat.even_iff, Nat.odd_iff] at h4
      unfold ValueFive at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h⟩ <;> omega

-- The sorted triples of value five are those of `ValueFive`.
private theorem princessRosesHelper_equiv_nimHeap_five_iff_valueFive {x y z : ℕ} (hxy : x ≤ y)
    (hyz : y ≤ z) : Equiv (princessRosesHelper (x, y, z)) (nimHeap 5) ↔ ValueFive x y z := by
  refine equiv_nimHeap_iff_mem_of_forall_mem_iff (princessRosesHelper (x, y, z)) 5
    {p | p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2} {p | ValueFive p.1 p.2.1 p.2.2} ?_ ?_
    (p := (x, y, z)) ⟨hxy, hyz⟩
  · rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ hq
    obtain ⟨-, -, -, hab, hbc, -⟩ := mem_princessRosesHelperMoves.mp hq
    exact ⟨hab, hbc⟩
  · rintro ⟨a, b, c⟩ ⟨hab, hbc⟩
    dsimp only at hab hbc
    -- Changing the start of the helper game gives the helper game started there.
    change ValueFive a b c ↔ (∀ m < 5, ¬ Equiv (princessRosesHelper (a, b, c)) (nimHeap m)) ∧
      ∀ q ∈ princessRosesHelperMoves (a, b, c), ¬ ValueFive q.1 q.2.1 q.2.2
    constructor
    · intro hV
      refine ⟨fun m hm hm' => ?_,
        fun ⟨a', b', c'⟩ hq => not_valueFive_of_mem_moves hab hbc hq hV⟩
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl
      · rw [princessRosesHelper_equiv_nimHeap_zero_iff a b c hab hbc, Nat.even_iff, Nat.even_iff,
          Nat.even_iff] at hm'
        exact not_allEven_of_valueFive hV hm'
      · exact not_valueOne_of_valueFive hab hbc hV hm'
      · exact not_valueTwo_of_valueFive hab hbc hV hm'
      · exact not_valueThree_of_valueFive hab hbc hV hm'
      · exact not_valueFour_of_valueFive hab hbc hV hm'
    · rintro ⟨h01234, hnone⟩
      by_contra hV
      obtain ⟨a', b', c', hq, hV'⟩ := exists_valueFive_mem_moves hab hbc h01234 hV
      exact hnone (a', b', c') hq hV'

/-- **Sprague–Grundy value $5$ of P&R Helper on region $U$.** Let $x \le y \le z$ be natural
numbers with $z < x + y$ and $y \le 2x + 1$ (the region $U$). The P&R Helper position $[x, y, z]$
is equivalent to the Nim heap $*5$, that is, has Sprague–Grundy value $5$, if and only if one of
the following holds:
- $[x, y, z]$ is $[3, 4, 4]$ or $[7, 8, 9]$;
- $y = x + 1$, $z = x + 3$, $x \equiv 0 \pmod 4$ and $x \notin \{0, 4, 8\}$;
- $y = x + 2$, $z = x + 3$, $x \equiv 3 \pmod 4$ and $x \notin \{3, 7\}$;
- $y = x + 1$, $z = x + 5$ and $x \equiv 2 \pmod 8$;
- $y = x + 1$, $z = x + 6$ and $x \equiv 1 \pmod 8$;
- $y + z - x \equiv 7 \pmod 8$, $y = x + 2$, $z > x + 4$ and $x + y - z > 2$;
- $y + z - x \equiv 7 \pmod 8$, $z = x + y - 3$ and $x + 2 < y \le 2x$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 13 (`integers-2026-G4-thm-13`), value `5` on `U`. -/
public theorem princessRosesHelper_equiv_nimHeap_five_iff_of_mem_U (x y z : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hU : z < x + y ∧ y ≤ 2 * x + 1) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 5) ↔
      (x, y, z) ∈ [(3, 4, 4), (7, 8, 9)] ∨
        (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8) ∨
        (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
        (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) ∨
        (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1) ∨
        ((y + z - x) % 8 = 7 ∧ x + 4 < z ∧ y = x + 2 ∧ 2 < x + y - z) ∨
        ((y + z - x) % 8 = 7 ∧ z = x + y - 3 ∧ x + 2 < y ∧ y ≤ 2 * x) := by
  rw [princessRosesHelper_equiv_nimHeap_five_iff_valueFive hxy hyz,
    valueFive_iff_rhs_of_mem_U hxy hU]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

-- For `x ≤ y ≤ z` with `z < x + y` and `y > 2x + 1` (the region `R`), `[x, y, z]` has value five
-- exactly when `x` is odd and `y + z - x ≡ 2 (mod 4)` (Theorem 13, sixth bullet). It is public for
-- the statements of Theorem 13 about the other values and about the region `R`.
public theorem princessRosesHelper_equiv_nimHeap_five_iff_of_mem_R (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hR : z < x + y ∧ 2 * x + 1 < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 5) ↔ Odd x ∧ (y + z - x) % 4 = 2 := by
  rw [princessRosesHelper_equiv_nimHeap_five_iff_valueFive hxy hyz, Nat.odd_iff]
  constructor
  · rintro (⟨-, h, -⟩ | ⟨-, -, h, h'⟩ | ⟨h, -⟩) <;> omega
  · exact fun h => valueFive_R ⟨hR.1, hR.2, h.1, by omega⟩

-- For `x ≤ y ≤ z` with `z ≥ x + y` and `y ≤ 2x` (the region `L`), `[x, y, z]` has value five
-- exactly when it has parity `[O, E, E]` (Theorem 13, sixth bullet). It is public for the
-- statements of Theorem 13 about the other values and about the region `L`.
public theorem princessRosesHelper_equiv_nimHeap_five_iff_of_mem_L (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hL : x + y ≤ z ∧ y ≤ 2 * x) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 5) ↔ Odd x ∧ Even y ∧ Even z := by
  rw [princessRosesHelper_equiv_nimHeap_five_iff_valueFive hxy hyz, Nat.odd_iff, Nat.even_iff,
    Nat.even_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    all_goals first | exact h | omega
  · exact fun h => valueFive_LD ⟨hL.1, h⟩

-- For `x ≤ y ≤ z` with `z ≥ x + y` and `y > 2x` (the region `D`), `[x, y, z]` has value five
-- exactly when it has parity `[O, E, E]` (Theorem 13, sixth bullet). It is public for the
-- statements of Theorem 13 about the other values and about the region `D`.
public theorem princessRosesHelper_equiv_nimHeap_five_iff_of_mem_D (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hD : x + y ≤ z ∧ 2 * x < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 5) ↔ Odd x ∧ Even y ∧ Even z := by
  rw [princessRosesHelper_equiv_nimHeap_five_iff_valueFive hxy hyz, Nat.odd_iff, Nat.even_iff,
    Nat.even_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    all_goals first | exact h | omega
  · exact fun h => valueFive_LD ⟨hD.1, h⟩

end MetaMathlibExt
