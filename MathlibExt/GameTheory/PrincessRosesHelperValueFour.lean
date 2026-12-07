/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessRosesHelperValueThree
import MathlibExt.GameTheory.SpragueGrundyValues

/-!
# P&R Helper positions of Sprague–Grundy value four

Let `x ≤ y ≤ z` be natural numbers. Theorem 13 of Friedman's paper lists the positions `[x, y, z]`
of P&R Helper that have Sprague–Grundy value four, that is, are equivalent to the Nim heap `*4`,
region by region: six cases on `U` (`z < x + y`, `y ≤ 2x + 1`), the conditions that `x` is odd and
`y + z - x ≡ 0 (mod 4)` on `R` (`z < x + y`, `y > 2x + 1`), and the parity pattern `[O, E, O]` on
`L ∪ D` (`z ≥ x + y`).

A position has value four exactly when it has none of the values zero to three and none of its
options has value four (`equiv_nimHeap_iff_mem_of_forall_mem_iff`). The sorted triples of the
values zero to three are known from `PrincessRosesHelper` and `PrincessRosesHelperValueOne` to
`PrincessRosesHelperValueThree`. The proof checks three facts about the set `V` of sorted triples
that Theorem 13 lists for the value four: no triple of `V` has any of the values zero to three, no
legal move joins two triples of `V`, and from every other sorted triple of none of those values
some legal move leads into `V`. On `U`, such a triple is `[3, 4, 4]` or `[7, 8, 9]`, lies in one of
five families with `y ≤ x + 2` and `z ≤ x + 6`, or has `y + z - x ≡ 7 (mod 8)`; the move is chosen
by the triple or the family, and in the last case it leads to `[x - 1, y, z]`. On `R` the move
leads to `[x, y - 1, z - 1]`, on `L` to `[x, y, z - 1]`, and on `D` it is chosen by the
parities.

## Main results

* `MetaMathlibExt.princessRosesHelper_equiv_nimHeap_four_iff_of_mem_U`: for `x ≤ y ≤ z` in `U`,
  the positions of P&R Helper equivalent to `*4`.

## Implementation notes

The value-four criteria on `R`, `L` and `D`,
`MetaMathlibExt.princessRosesHelper_equiv_nimHeap_four_iff_of_mem_R`, `…_of_mem_L` and
`…_of_mem_D`, are public for the parts of Theorem 13 about the other values, since a position in
one region can have options in another. So is
`MetaMathlibExt.princessRosesHelper_five_or_six_of_mem_U`, by which a position of `U` of none of
the values zero to four is one that Theorem 13 lists for the value five or six.

The private predicate `ValueFourU` splits case (f) on `U`, with its eight exceptions, by `y - x` and
`z - x` into thirteen cases that negate no conjunction.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 3.2, Theorem 13 (fifth bullet, pp. 12–13).
  <https://math.colgate.edu/~integers/aag4/aag4.pdf>
-/

namespace MetaMathlibExt

open SpragueGrundy

-- The sorted triples of value four in the region `U` (`z < x + y`, `y ≤ 2x + 1`): the cases
-- (a)–(f) of Theorem 13, in order, with (a) split into its four triples and (f) split by `y - x`
-- and `z - x` into thirteen cases, so that no case negates a conjunction. For `x ≤ y`,
-- `(y + z) % 4 = x % 4` says `y + z - x ≡ 0 (mod 4)`, and `0 < x % 2 + y % 2 + z % 2` says that
-- `x`, `y`, `z` are not all even; `valueFourU_of_f` and `valueFour_iff_rhs_of_mem_U` show that
-- the thirteen cases make up case (f).
private def ValueFourU (x y z : ℕ) : Prop :=
  (x = 2 ∧ y = 3 ∧ z = 3) ∨
    (x = 5 ∧ y = 6 ∧ z = 7) ∨
    (x = 4 ∧ y = 4 ∧ z = 5) ∨
    (x = 7 ∧ y = 8 ∧ z = 8) ∨
    (y = x ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2 ∧ x ≠ 6) ∨
    (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1 ∧ x ≠ 5) ∨
    (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
    (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 1) ∨
    (y = x ∧ z = x + 3 ∧ x % 4 = 1 ∧ x ≠ 5) ∨
    (y = x ∧ z = x + 5 ∧ x % 8 = 3) ∨
    (x = 4 ∧ y = 5 ∧ z = 7) ∨
    (x = 8 ∧ y = 9 ∧ z = 11) ∨
    (y = x + 1 ∧ z = x + 4 ∧ x % 4 = 3) ∨
    (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 6) ∨
    (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 5) ∨
    (y = x + 1 ∧ x + 7 ≤ z ∧ z % 4 = 3) ∨
    (x = 3 ∧ y = 5 ∧ z = 6) ∨
    (x = 7 ∧ y = 9 ∧ z = 10) ∨
    (y = x + 2 ∧ z = x + 5 ∧ x % 8 = 5) ∨
    (y = x + 2 ∧ x + 7 ≤ z ∧ z % 4 = 2 ∧ x % 2 = 1) ∨
    (x + 3 ≤ y ∧ (y + z) % 4 = x % 4 ∧ 0 < x % 2 + y % 2 + z % 2)

-- The sorted triples of value four in Theorem 13: those of `U`, those of `R` (`z < x + y`,
-- `y > 2x + 1`) with `x` odd and `y + z - x ≡ 0 (mod 4)`, and those of `L ∪ D` (`z ≥ x + y`) of
-- parity `[O, E, O]`.
private def ValueFour (x y z : ℕ) : Prop :=
  (z < x + y ∧ y ≤ 2 * x + 1 ∧ ValueFourU x y z) ∨
    (z < x + y ∧ 2 * x + 1 < y ∧ x % 2 = 1 ∧ (y + z) % 4 = x % 4) ∨
    (x + y ≤ z ∧ x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 1)

section constructors

variable {x y z : ℕ}

private theorem valueFour_a₁ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 2 ∧ y = 3 ∧ z = 3) :
    ValueFour x y z :=
  .inl ⟨h.1, h.2.1, .inl h.2.2⟩

private theorem valueFour_a₂ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 5 ∧ y = 6 ∧ z = 7) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  right
  exact .inl h.2.2

private theorem valueFour_a₃ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 4 ∧ y = 4 ∧ z = 5) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 2 right
  exact .inl h.2.2

private theorem valueFour_a₄ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 7 ∧ y = 8 ∧ z = 8) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 3 right
  exact .inl h.2.2

private theorem valueFour_b
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2 ∧ x ≠ 6) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 4 right
  exact .inl h.2.2

private theorem valueFour_c
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1 ∧ x ≠ 5) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 5 right
  exact .inl h.2.2

private theorem valueFour_d
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 2 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 6 right
  exact .inl h.2.2

private theorem valueFour_e (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 5 ∧ x % 8 = 1) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 7 right
  exact .inl h.2.2

private theorem valueFour_f₁
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x ∧ z = x + 3 ∧ x % 4 = 1 ∧ x ≠ 5) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 8 right
  exact .inl h.2.2

private theorem valueFour_f₂ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x ∧ z = x + 5 ∧ x % 8 = 3) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 9 right
  exact .inl h.2.2

private theorem valueFour_f₃ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 4 ∧ y = 5 ∧ z = 7) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 10 right
  exact .inl h.2.2

private theorem valueFour_f₄ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 8 ∧ y = 9 ∧ z = 11) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 11 right
  exact .inl h.2.2

private theorem valueFour_f₅ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 4 ∧ x % 4 = 3) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 12 right
  exact .inl h.2.2

private theorem valueFour_f₆ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 5 ∧ x % 8 = 6) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 13 right
  exact .inl h.2.2

private theorem valueFour_f₇ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 6 ∧ x % 8 = 5) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 14 right
  exact .inl h.2.2

private theorem valueFour_f₈ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ x + 7 ≤ z ∧ z % 4 = 3) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 15 right
  exact .inl h.2.2

private theorem valueFour_f₉ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 3 ∧ y = 5 ∧ z = 6) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 16 right
  exact .inl h.2.2

private theorem valueFour_f₁₀ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 7 ∧ y = 9 ∧ z = 10) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 17 right
  exact .inl h.2.2

private theorem valueFour_f₁₁ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 2 ∧ z = x + 5 ∧ x % 8 = 5) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 18 right
  exact .inl h.2.2

private theorem valueFour_f₁₂
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 2 ∧ x + 7 ≤ z ∧ z % 4 = 2 ∧ x % 2 = 1) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 19 right
  exact .inl h.2.2

private theorem valueFour_f₁₃
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x + 3 ≤ y ∧ (y + z) % 4 = x % 4 ∧ 0 < x % 2 + y % 2 + z % 2) :
    ValueFour x y z := by
  refine .inl ⟨h.1, h.2.1, ?_⟩
  unfold ValueFourU
  iterate 20 right
  exact h.2.2

private theorem valueFour_R (h : z < x + y ∧ 2 * x + 1 < y ∧ x % 2 = 1 ∧ (y + z) % 4 = x % 4) :
    ValueFour x y z :=
  .inr (.inl h)

private theorem valueFour_LD (h : x + y ≤ z ∧ x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 1) :
    ValueFour x y z :=
  .inr (.inr h)

end constructors

/-! ### No move joins two triples of value four -/

-- Each lemma below fixes one move, from `p` to `q = (a, b, c)`, and compares every case of
-- `ValueFour` at `p` with every case at `q`; writing `p` as `q` plus the move avoids truncated
-- subtraction.

private theorem not_valueFour_of_add_one_add_one_add_one {a b c : ℕ} (hbc : b ≤ c)
    (h : ValueFour (a + 1) (b + 1) (c + 1)) : ¬ ValueFour a b c := by
  intro h'
  unfold ValueFour ValueFourU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFour_of_add_one {a b c : ℕ} (h : ValueFour (a + 1) b c) :
    ¬ ValueFour a b c := by
  intro h'
  unfold ValueFour ValueFourU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFour_of_add_one_add_two_add_one {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ValueFour (a + 1) (b + 2) (c + 1)) : ¬ ValueFour a b c := by
  intro h'
  unfold ValueFour ValueFourU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFour_of_add_one_add_one_add_two {a b c : ℕ} (hbc : b ≤ c)
    (h : ValueFour (a + 1) (b + 1) (c + 2)) : ¬ ValueFour a b c := by
  intro h'
  unfold ValueFour ValueFourU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFour_of_add_zero_add_one_add_zero {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ValueFour a (b + 1) c) : ¬ ValueFour a b c := by
  intro h'
  unfold ValueFour ValueFourU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFour_of_add_zero_add_one_add_one {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ValueFour a (b + 1) (c + 1)) : ¬ ValueFour a b c := by
  intro h'
  unfold ValueFour ValueFourU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

private theorem not_valueFour_of_add_zero_add_zero_add_one {a b c : ℕ} (hbc : b ≤ c)
    (h : ValueFour a b (c + 1)) : ¬ ValueFour a b c := by
  intro h'
  unfold ValueFour ValueFourU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      h' | h' | h' | h' | h' | h' | h'⟩ | h' | h' <;>
    omega

-- No legal move leads from a triple of value four to another one.
private theorem not_valueFour_of_mem_moves {x y z x' y' z' : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hm : (x', y', z') ∈ princessRosesHelperMoves (x, y, z)) (h : ValueFour x y z) :
    ¬ ValueFour x' y' z' := by
  have hm' := (mem_princessRosesHelperMoves_of_le hxy hyz).mp hm
  simp only [Prod.mk.injEq] at hm'
  rcases hm' with ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, hlt, rfl, rfl, rfl⟩ |
      ⟨hx, hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFour_of_add_one_add_one_add_one (by omega) h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using not_valueFour_of_add_one h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 2 := ⟨y - 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFour_of_add_one_add_two_add_one (by omega) (by omega) h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 2 := ⟨z - 2, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFour_of_add_one_add_one_add_two (by omega) h
  · obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFour_of_add_zero_add_one_add_zero (by omega) (by omega) h
  · obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFour_of_add_zero_add_one_add_one (by omega) (by omega) h
  · obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueFour_of_add_zero_add_zero_add_one (by omega) h


/-! ### Reaching value four

From a sorted triple outside `ValueFour` of none of the values zero to three, a move reaches
`ValueFour`. -/

-- The residues used to choose a move, proved apart from the facts of each branch.
private theorem mod_four_cases (s : ℕ) : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by
  omega

-- A triple of case (f) of Theorem 13 on `U` lies in one of the cases `f₁`–`f₁₃` of `ValueFourU`:
-- split by `y - x` and then by `z - x`, the exceptions of case (f) leave only those cases. Each
-- branch keeps only the exceptions it uses, as `omega` splits on every disjunction it sees.
private theorem valueFourU_of_f {x y z : ℕ} (hxy : x ≤ y) (hUR : z < x + y)
    (hs : (y + z - x) % 4 = 0) (hA : 0 < x % 2 + y % 2 + z % 2) (hz : x + 2 < z)
    (he₁ : ¬ (x = 5 ∧ y = 5 ∧ z = 8)) (he₂ : ¬ (x + 4 < z ∧ (y + z - x) % 8 = 4 ∧ x = y))
    (he₃ : ¬ (x + 5 < z ∧ (y + z - x) % 8 = 0 ∧ x = y))
    (he₄ : ¬ (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8))
    (he₅ : ¬ (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7))
    (he₆ : ¬ (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2)) (he₇ : ¬ (y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1))
    (he₈ : ¬ (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1)) : ValueFourU x y z := by
  generalize hs₀ : y + z - x = s at hs he₂ he₃
  have hsum : x + s = y + z := by omega
  clear hs₀
  unfold ValueFourU
  rcases (by omega : y = x ∨ y = x + 1 ∨ y = x + 2 ∨ x + 3 ≤ y) with hy | hy | hy | hy
  · -- `y = x`: `s = z` is a multiple of 4, so `x` is odd and `z - x` is odd.
    clear he₄ he₅ he₆ he₇ he₈
    rcases (by clear he₁ he₂ he₃; omega : z = x + 3 ∨ z = x + 5 ∨ x + 7 ≤ z) with hz' | hz' | hz'
    · iterate 8 right
      exact .inl ⟨hy, hz', by clear he₁ he₂ he₃; omega, by clear he₂ he₃; omega⟩
    · iterate 9 right
      exact .inl ⟨hy, hz', by clear he₁ he₃; omega⟩
    · clear he₁
      exfalso
      omega
  · -- `y = x + 1`: `z ≡ 3 (mod 4)`.
    clear he₁ he₂ he₃ he₅ he₇
    rcases (by clear he₄ he₆ he₈; omega : z = x + 3 ∨ z = x + 4 ∨ z = x + 5 ∨ z = x + 6 ∨
      x + 7 ≤ z) with hz' | hz' | hz' | hz' | hz'
    · clear he₆ he₈
      rcases (by omega : x = 4 ∨ x = 8) with hx | hx
      · iterate 10 right
        exact .inl ⟨hx, by omega, by omega⟩
      · iterate 11 right
        exact .inl ⟨hx, by omega, by omega⟩
    · iterate 12 right
      exact .inl ⟨hy, hz', by clear he₄ he₆ he₈; omega⟩
    · iterate 13 right
      exact .inl ⟨hy, hz', by clear he₄ he₈; omega⟩
    · iterate 14 right
      exact .inl ⟨hy, hz', by clear he₄ he₆; omega⟩
    · iterate 15 right
      exact .inl ⟨hy, hz', by clear he₄ he₆ he₈; omega⟩
  · -- `y = x + 2`: `z ≡ 2 (mod 4)`, so `x` is odd and `z - x` is odd.
    clear he₁ he₂ he₃ he₄ he₆ he₈
    rcases (by clear he₅ he₇; omega : z = x + 3 ∨ z = x + 5 ∨ x + 7 ≤ z) with hz' | hz' | hz'
    · clear he₇
      rcases (by omega : x = 3 ∨ x = 7) with hx | hx
      · iterate 16 right
        exact .inl ⟨hx, by omega, by omega⟩
      · iterate 17 right
        exact .inl ⟨hx, by omega, by omega⟩
    · iterate 18 right
      exact .inl ⟨hy, hz', by clear he₅; omega⟩
    · iterate 19 right
      exact .inl ⟨hy, hz', by clear he₅ he₇; omega, by clear he₅ he₇; omega⟩
  · clear he₁ he₂ he₃ he₄ he₅ he₆ he₇ he₈
    iterate 20 right
    exact ⟨hy, by omega, hA⟩

-- The triples `[3, 4, 4]` and `[7, 8, 9]` and five families of `U` with `y ≤ x + 2`, each with
-- its move into `ValueFour`. Theorem 13 gives all of them the value five, except the family
-- `[x, x + 2, x + 5]` with `x ≡ 1 (mod 8)`, of value six.
private theorem exists_valueFour_of_special {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y)
    (h : (x = 3 ∧ y = 4 ∧ z = 4) ∨ (x = 7 ∧ y = 8 ∧ z = 9) ∨
      (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 4 ∧ x ≠ 8) ∨
      (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨ (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) ∨
      (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1) ∨ (y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1)) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueFour x' y' z' := by
  rcases h with h | h | h | h | h | h | h
  · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_a₁ (by omega)⟩
  · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_a₄ (by omega)⟩
  · exact ⟨_, _, _,
      sub_one_sub_one_sub_two_mem_princessRosesHelperMoves hxy hyz (by omega) (by omega),
      valueFour_d (by omega)⟩
  · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_d (by omega)⟩
  · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_e (by omega)⟩
  · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_e (by omega)⟩
  · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_e (by omega)⟩

-- The lemmas below treat the triples of `U` outside those special cases by `y + z - x` modulo 4.
-- Those with `y + z - x ≡ 0 (mod 4)` have value zero, two or three or lie in `ValueFour`.
private theorem false_of_mem_U_of_mod_four_eq_zero {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hs : (y + z - x) % 4 = 0)
    (hA : 0 < x % 2 + y % 2 + z % 2)
    (h2b : ¬ (y = x ∧ z = x + 1 ∧ x % 4 = 3)) (h2c : ¬ (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2))
    (h2h : ¬ ((y + z - x) % 8 = 4 ∧ x = y ∧ x % 2 = 1 ∧ x + 4 < z))
    (h3a₆ : ¬ (x = 5 ∧ y = 5 ∧ z = 8))
    (h3d : ¬ (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1 ∧ x ≠ 5))
    (h3e : ¬ ((y + z - x) % 8 = 0 ∧ x = y ∧ x % 2 = 1 ∧ x + 5 < z))
    (hb5 : ¬ (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 4 ∧ x ≠ 8))
    (hc5 : ¬ (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7))
    (hd5 : ¬ (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2)) (he5 : ¬ (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1))
    (hsix : ¬ (y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1)) (h4 : ¬ ValueFour x y z) : False := by
  by_cases hz : x + 2 < z
  · clear h2b h2c h3d
    -- With `x = y` and `y + z - x ≡ 4` or `≡ 0 (mod 8)`, `z` is even, so `x` is odd.
    have e₂ : ¬ (x + 4 < z ∧ (y + z - x) % 8 = 4 ∧ x = y) := by
      rintro ⟨h₁, h₂, h₃⟩
      clear h3a₆ h3e hb5 hc5 hd5 he5 hsix h4
      exact h2h ⟨h₂, h₃, by clear h2h; omega, h₁⟩
    have e₃ : ¬ (x + 5 < z ∧ (y + z - x) % 8 = 0 ∧ x = y) := by
      rintro ⟨h₁, h₂, h₃⟩
      clear h3a₆ h2h e₂ hb5 hc5 hd5 he5 hsix h4
      exact h3e ⟨h₂, h₃, by clear h3e; omega, h₁⟩
    have e₄ : ¬ (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8) :=
      fun ⟨h₁, h₂, h₃, _, h₅, h₆⟩ => hb5 ⟨h₁, h₂, h₃, h₅, h₆⟩
    exact h4 (.inl ⟨hUR, hU, valueFourU_of_f hxy hUR hs hA hz h3a₆ e₂ e₃ e₄ hc5 hd5 hsix he5⟩)
  · clear h2h h3a₆ h3e hb5 hc5 hd5 he5 hsix
    have h₁ := mt valueFour_a₁ h4
    have h₂ := mt valueFour_a₂ h4
    clear h4
    -- `z ≤ x + 2` leaves six shapes of `[x, y, z]`.
    rcases (by omega : (y = x ∧ z = x) ∨ (y = x ∧ z = x + 1) ∨ (y = x + 1 ∧ z = x + 1) ∨
      (y = x ∧ z = x + 2) ∨ (y = x + 1 ∧ z = x + 2) ∨ (y = x + 2 ∧ z = x + 2)) with
      h | h | h | h | h | h
    · clear h2b h2c h3d h₁ h₂
      omega
    · clear h2c h3d h₁ h₂
      omega
    · clear h2b h3d h₂
      omega
    · clear h2b h2c h3d h₁ h₂
      omega
    · clear h2b h2c h₁
      omega
    · clear h2b h2c h3d h₁ h₂
      omega

-- Those with `y + z - x ≡ 1 (mod 4)` have value one, two or three or lie in `ValueFour`.
private theorem false_of_mem_U_of_mod_four_eq_one {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hs : (y + z - x) % 4 = 1) (h1a : ¬ (x = 1 ∧ y = 1 ∧ z = 1))
    (h1e : ¬ ((y + z - x) % 4 = 1 ∧ x + 1 < z)) (h2a : ¬ (y = x ∧ z = x ∧ x % 4 = 1 ∧ x ≠ 1))
    (h3b : ¬ (y = x ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4))
    (h3c : ¬ (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7))
    (hs₁ : ¬ (x = 3 ∧ y = 4 ∧ z = 4)) (h4 : ¬ ValueFour x y z) : False := by
  by_cases hz : x + 1 < z
  · exact h1e ⟨hs, hz⟩
  have h₃ := mt valueFour_a₃ h4
  have h₄ := mt valueFour_a₄ h4
  clear h4 h1e
  rcases (by omega : (y = x ∧ z = x) ∨ (y = x ∧ z = x + 1) ∨ (y = x + 1 ∧ z = x + 1)) with
    h | h | h
  · clear h3b h3c hs₁ h₃ h₄
    omega
  · clear h1a h2a h3c hs₁ h₄
    omega
  · clear h1a h2a h3b h₃
    omega

-- Those with `y + z - x ≡ 2 (mod 4)` have value zero, one, two or three or lie in `ValueFour`.
private theorem false_of_mem_U_of_mod_four_eq_two {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hs : (y + z - x) % 4 = 2) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1c : ¬ (y = x ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1))
    (h1d : ¬ (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0))
    (h2i : ¬ ((y + z - x) % 4 = 2 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ x + 2 < z ∧
      ¬ ((y + z - x) % 8 = 6 ∧ x + 4 < z ∧ y ≤ x + 1) ∧ ¬ ((y + z - x) % 8 = 6 ∧ z = x + y - 2)))
    (h3a₅ : ¬ (x = 3 ∧ y = 4 ∧ z = 5))
    (h3f : ¬ ((y + z - x) % 8 = 6 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧
      ((x + 4 < z ∧ y ≤ x + 1) ∨ (x + 2 < z ∧ z = x + y - 2))))
    (hs₂ : ¬ (x = 7 ∧ y = 8 ∧ z = 9)) (h4 : ¬ ValueFour x y z) : False := by
  by_cases hz : x + 2 < z
  · clear h1c h1d h3a₅ hs₂ h4
    omega
  have h₄ := mt valueFour_d h4
  clear h4 h2i h3f
  rcases (by omega : (y = x ∧ z = x) ∨ (y = x ∧ z = x + 1) ∨ (y = x + 1 ∧ z = x + 1) ∨
    (y = x ∧ z = x + 2) ∨ (y = x + 1 ∧ z = x + 2) ∨ (y = x + 2 ∧ z = x + 2)) with
    h | h | h | h | h | h
  · clear h1c h1d h3a₅ hs₂ h₄
    omega
  · clear h1d h3a₅ hs₂ h₄
    omega
  · clear h1c h3a₅ hs₂ h₄
    omega
  · clear h1c h1d h3a₅ hs₂ h₄
    omega
  · clear h1c h1d
    omega
  · clear h1c h1d h3a₅ hs₂ h₄
    omega

-- In `U` with `y + z - x ≡ 3 (mod 4)` and `z > x + 2`, a triple outside case (g) of the value
-- three has `y + z - x ≡ 7 (mod 8)`, and either `z > x + 4` and `y ≤ x + 2`, or `y ≤ 2x` and
-- `x + y - z ≤ 3`.
private theorem g_cases_of_not_valueThree {x y z : ℕ} (hs : (y + z - x) % 4 = 3)
    (hz : x + 2 < z)
    (h3g : ¬ ((y + z - x) % 4 = 3 ∧ x + 2 < z ∧ ¬ ((y + z - x) % 8 = 7 ∧ x + 4 < z ∧ y ≤ x + 2) ∧
      ¬ ((y + z - x) % 8 = 7 ∧ y ≤ 2 * x ∧ x + y - z ≤ 3))) :
    (y + z - x) % 8 = 7 ∧ ((x + 4 < z ∧ y ≤ x + 2) ∨ (y ≤ 2 * x ∧ x + y ≤ z + 3)) := by
  by_contra hc
  exact h3g ⟨hs, hz, fun h => hc ⟨h.1, .inl h.2⟩,
    fun h => hc ⟨h.1, .inr ⟨h.2.1, by clear hc h3g; omega⟩⟩⟩

-- Those with `y + z - x ≡ 3 (mod 4)` have value one, two or three or lie in `ValueFour`, or have
-- `y + z - x ≡ 7 (mod 8)` and either `y = x + 2`, `z > x + 4` and `z < 2x`, or `y > x + 2`,
-- `z = x + y - 3` and `y ≤ 2x`.
private theorem five_of_mem_U_of_mod_four_eq_three {x y z : ℕ} (hxy : x ≤ y)
    (hyz : y ≤ z) (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hs : (y + z - x) % 4 = 3)
    (h1b : ¬ (y = x ∧ z = x ∧ x % 4 = 3)) (h2d : ¬ (y = x ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1))
    (h2e : ¬ (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 0 ∧ x ≠ 0))
    (h2f : ¬ (y = x + 2 ∧ z = x + 2 ∧ x % 4 = 3))
    (h2g : ¬ ((y + z - x) % 8 = 7 ∧
      ((x + 4 < z ∧ y = x) ∨ (x + 5 < z ∧ y = x + 1) ∨ (x + 2 < z ∧ z = x + y - 1))))
    (h3a₁ : ¬ (x = 1 ∧ y = 2 ∧ z = 2)) (h3a₂ : ¬ (x = 2 ∧ y = 2 ∧ z = 3))
    (h3a₃ : ¬ (x = 5 ∧ y = 6 ∧ z = 6)) (h3a₄ : ¬ (x = 6 ∧ y = 6 ∧ z = 7))
    (h3g : ¬ ((y + z - x) % 4 = 3 ∧ x + 2 < z ∧ ¬ ((y + z - x) % 8 = 7 ∧ x + 4 < z ∧ y ≤ x + 2) ∧
      ¬ ((y + z - x) % 8 = 7 ∧ y ≤ 2 * x ∧ x + y - z ≤ 3)))
    (h4 : ¬ ValueFour x y z) :
    ((y + z) % 8 = (x + 7) % 8 ∧ x + 4 < z ∧ y = x + 2 ∧ z + 2 < x + y) ∨
      ((y + z) % 8 = (x + 7) % 8 ∧ z + 3 = x + y ∧ x + 2 < y ∧ y ≤ 2 * x) := by
  by_cases hz : x + 2 < z
  · obtain ⟨hs₇, hg⟩ := g_cases_of_not_valueThree hs hz h3g
    have he := mt valueFour_e h4
    clear h3g h4 h1b h2d h2e h2f h3a₁ h3a₂ h3a₃ h3a₄
    by_cases hy : x + 2 < y
    · -- Here `y ≤ 2x` and `x + y ≤ z + 3`, and `z = x + y - 2` would make `y + z - x` even.
      clear he
      by_cases hz' : z + 1 = x + y
      · exact (h2g ⟨hs₇, .inr (.inr ⟨hz, by omega⟩)⟩).elim
      · clear h2g
        exact .inr ⟨by omega, by omega, hy, by omega⟩
    · rcases (by omega : y = x ∨ y = x + 1 ∨ y = x + 2) with hy' | hy' | hy'
      · clear he
        exfalso
        omega
      · exfalso
        omega
      · clear he
        by_cases hz₂ : z < 2 * x
        · clear h2g
          exact .inl ⟨by omega, by omega, hy', by omega⟩
        · exfalso
          omega
  · exfalso
    have hb := mt valueFour_b h4
    have hc := mt valueFour_c h4
    clear h4 h2g h3g
    rcases (by omega : (y = x ∧ z = x) ∨ (y = x ∧ z = x + 1) ∨ (y = x + 1 ∧ z = x + 1) ∨
      (y = x ∧ z = x + 2) ∨ (y = x + 1 ∧ z = x + 2) ∨ (y = x + 2 ∧ z = x + 2)) with
      h | h | h | h | h | h
    · clear h2d h2e h2f h3a₁ h3a₂ h3a₃ h3a₄ hb hc
      omega
    · clear h1b h2d h2e h2f h3a₁ h3a₃ hc
      omega
    · clear h1b h2d h2e h2f h3a₂ h3a₄ hb
      omega
    · clear h1b h2e h2f h3a₁ h3a₂ h3a₃ h3a₄ hb hc
      omega
    · clear h1b h2d h2f h3a₁ h3a₂ h3a₃ h3a₄ hb hc
      omega
    · clear h1b h2d h2e h3a₁ h3a₂ h3a₃ h3a₄ hb hc
      omega

-- In `R`, a triple outside `ValueFour` of none of the values zero to three has `x` odd and
-- `y + z - x ≡ 2 (mod 4)`; the move to `[x, y - 1, z - 1]` reaches `ValueFour`, in `U` when
-- `y = 2x + 2` and in `R` otherwise.
private theorem exists_valueFour_of_mem_R {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hR : 2 * x + 1 < y) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1e : ¬ ((y + z - x) % 4 = 1 ∧ x + 1 < z)) (h2 : ¬ (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1))
    (h3 : ¬ ((y + z - x) % 4 = 3)) (h4 : ¬ ValueFour x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueFour x' y' z' := by
  have h₄ := mt valueFour_R h4
  clear h4
  -- With `x ≤ y`, `y + z = x + (y + z - x)`; for even `x` and `y + z - x` the triple is
  -- `[E, O, O]` or all even.
  rcases mod_four_cases (y + z - x) with hs | hs | hs | hs
  · exfalso
    clear h1e h3
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · clear h₄
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> omega
    · exact h₄ ⟨hUR, hR, hx, by clear h₄ hA h2; omega⟩
  · exact (h1e ⟨hs, by omega⟩).elim
  swap
  · exact (h3 hs).elim
  have hx : x % 2 = 1 := by
    clear h1e h3 h₄
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> omega
    · exact hx
  clear hA h1e h2 h3 h₄
  by_cases hy : y = 2 * x + 2
  · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_f₁₃ ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
  · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_R ⟨by omega, by omega, by omega, by omega⟩⟩

-- In `L`, a triple outside `ValueFour` of none of the values zero to three has parity
-- `[O, E, E]`; the move to `[x, y, z - 1]` reaches `ValueFour` in `L`.
private theorem exists_valueFour_of_mem_L {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hLD : x + y ≤ z) (hL : y ≤ 2 * x) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1 : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1)) (h2 : ¬ ((y + 2 * z - 2 * x) % 4 = 3))
    (h3 : ¬ ((y + 2 * z - 2 * x) % 4 = 1)) (h4 : ¬ ValueFour x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueFour x' y' z' := by
  have h₄ := mt valueFour_LD h4
  clear h4
  have hp : x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 0 := by omega
  clear hA h1 h2 h3 h₄
  exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
    valueFour_LD ⟨by omega, by omega, by omega, by omega⟩⟩

-- In `D`, a triple outside `ValueFour` of none of the values zero to three has `x` odd and a
-- parity other than `[O, E, O]`; the move depends only on the parities, and its result lies in
-- `L ∪ D`.
private theorem exists_valueFour_of_mem_D {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hLD : x + y ≤ z) (hD : 2 * x < y) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1 : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1)) (h2 : ¬ (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1))
    (h3 : ¬ (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 0)) (h4 : ¬ ValueFour x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueFour x' y' z' := by
  have h₄ := mt valueFour_LD h4
  clear h4
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · omega
  clear hA h1 h2 h3
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_LD ⟨by omega, by omega, by omega, by omega⟩⟩
  · exact (h₄ ⟨hLD, hx, hy, hz⟩).elim
  · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_LD ⟨by omega, by omega, by omega, by omega⟩⟩
  · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_LD ⟨by omega, by omega, by omega, by omega⟩⟩

-- In `U`, a sorted triple of none of the values zero to three that is not in `ValueFour` is
-- `[3, 4, 4]` or `[7, 8, 9]`, lies in one of the five families of `exists_valueFour_of_special`,
-- or has `y + z - x ≡ 7 (mod 8)` and the shape of `five_of_mem_U_of_mod_four_eq_three`.
private theorem special_or_five_of_mem_U {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1))
    (h2 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 2))
    (h3 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 3)) (h4 : ¬ ValueFour x y z) :
    ((x = 3 ∧ y = 4 ∧ z = 4) ∨ (x = 7 ∧ y = 8 ∧ z = 9) ∨
        (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 4 ∧ x ≠ 8) ∨
        (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
        (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) ∨ (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1) ∨
        (y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1)) ∨
      ((y + z) % 8 = (x + 7) % 8 ∧ x + 4 < z ∧ y = x + 2 ∧ z + 2 < x + y) ∨
      ((y + z) % 8 = (x + 7) % 8 ∧ z + 3 = x + y ∧ x + 2 < y ∧ y ≤ 2 * x) := by
  rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add x y z hxy hyz hUR, Prod.mk.injEq,
    Prod.mk.injEq] at h1
  simp only [not_or] at h1
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := h1
  rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U x y z hxy hyz ⟨hUR, hU⟩] at h2
  simp only [not_or, Nat.odd_iff, Nat.even_iff] at h2
  obtain ⟨h2a, h2b, h2c, h2d, h2e, h2f, h2g, h2h, h2i⟩ := h2
  rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_U x y z hxy hyz ⟨hUR, hU⟩] at h3
  simp only [not_or, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Nat.odd_iff,
    Nat.even_iff] at h3
  obtain ⟨⟨h3a₁, h3a₂, h3a₃, h3a₄, h3a₅, h3a₆⟩, h3b, h3c, h3d, h3e, h3f, h3g⟩ := h3
  by_cases hsp : (x = 3 ∧ y = 4 ∧ z = 4) ∨ (x = 7 ∧ y = 8 ∧ z = 9) ∨
      (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 4 ∧ x ≠ 8) ∨
      (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
      (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) ∨ (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1) ∨
      (y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1)
  · exact .inl hsp
  right
  simp only [not_or] at hsp
  obtain ⟨hs₁, hs₂, hb5, hc5, hd5, he5, hsix⟩ := hsp
  rcases mod_four_cases (y + z - x) with hs | hs | hs | hs
  · exact (false_of_mem_U_of_mod_four_eq_zero hxy hyz hUR hU hs hA h2b h2c h2h h3a₆ h3d h3e hb5
      hc5 hd5 he5 hsix h4).elim
  · exact (false_of_mem_U_of_mod_four_eq_one hxy hyz hUR hs h1a h1e h2a h3b h3c hs₁ h4).elim
  · exact (false_of_mem_U_of_mod_four_eq_two hxy hyz hUR hs hA h1c h1d h2i h3a₅ h3f hs₂
      h4).elim
  · exact five_of_mem_U_of_mod_four_eq_three hxy hyz hUR hU hs h1b h2d h2e h2f h2g h3a₁ h3a₂
      h3a₃ h3a₄ h3g h4

-- From the last two shapes, the move to `[x - 1, y, z]` reaches the case `f₁₃` of `ValueFour`.
private theorem exists_valueFour_of_five {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ((y + z) % 8 = (x + 7) % 8 ∧ x + 4 < z ∧ y = x + 2 ∧ z + 2 < x + y) ∨
      ((y + z) % 8 = (x + 7) % 8 ∧ z + 3 = x + y ∧ x + 2 < y ∧ y ≤ 2 * x)) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueFour x' y' z' := by
  rcases h with h | h
  · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_f₁₃ ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
  · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueFour_f₁₃ ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

-- From a sorted triple of none of the values zero to three that is not in `ValueFour`, a legal
-- move reaches `ValueFour`.
private theorem exists_valueFour_mem_moves {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h0 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 0))
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1))
    (h2 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 2))
    (h3 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 3)) (h4 : ¬ ValueFour x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueFour x' y' z' := by
  rw [princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz, Nat.even_iff, Nat.even_iff,
    Nat.even_iff] at h0
  have hA : 0 < x % 2 + y % 2 + z % 2 := by omega
  clear h0
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · rcases special_or_five_of_mem_U hxy hyz hUR hU hA h1 h2 h3 h4 with h | h
      · exact exists_valueFour_of_special hxy hyz hUR h
      · exact exists_valueFour_of_five hxy hyz h
    · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add x y z hxy hyz hUR, Prod.mk.injEq,
        Prod.mk.injEq] at h1
      simp only [not_or] at h1
      rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩] at h3
      exact exists_valueFour_of_mem_R hxy hyz hUR hR hA h1.2.2.2.2 h2 h3 h4
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hLD, Nat.even_iff,
      Nat.even_iff, Nat.odd_iff] at h1
    rcases le_or_gt y (2 * x) with hL | hD
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩] at h2
      rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩] at h3
      exact exists_valueFour_of_mem_L hxy hyz hLD hL hA h1 h2 h3 h4
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.even_iff, Nat.odd_iff, Nat.even_iff] at h3
      exact exists_valueFour_of_mem_D hxy hyz hLD hD hA h1 h2 h3 h4

/-! ### The sorted triples of value four -/

-- No triple of value four is all even.
private theorem not_allEven_of_valueFour {x y z : ℕ} (h : ValueFour x y z) :
    ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) := by
  unfold ValueFour ValueFourU at h
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | h | h <;> omega

-- No triple of value four has value one.
private theorem not_valueOne_of_valueFour {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ValueFour x y z) : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1) := by
  intro h1
  -- With `x ≤ y + z`, `omega` need not split on the truncated subtraction.
  have hsub : x ≤ y + z := Nat.le_add_right_of_le hxy
  unfold ValueFour ValueFourU at h
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add x y z hxy hyz hUR, Prod.mk.injEq,
      Prod.mk.injEq] at h1
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
      rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h⟩ | h | ⟨h, -⟩ <;>
      omega
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hLD, Nat.even_iff,
      Nat.even_iff, Nat.odd_iff] at h1
    rcases h with ⟨h₁, -⟩ | ⟨h₁, -⟩ | h <;> omega

-- No triple of value four in `U` has value two there. The three lemmas below treat the cases
-- (a)–(f), (g) and (h)–(i) of `princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U`.
private theorem not_valueTwo_af_of_valueFour {x y z : ℕ} (hUR : z < x + y) (h : ValueFour x y z)
    (h2 : (y = x ∧ z = x ∧ x % 4 = 1 ∧ x ≠ 1) ∨ (y = x ∧ z = x + 1 ∧ x % 4 = 3) ∨
      (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2) ∨ (y = x ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1) ∨
      (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 0 ∧ x ≠ 0) ∨ (y = x + 2 ∧ z = x + 2 ∧ x % 4 = 3)) :
    False := by
  unfold ValueFour ValueFourU at h
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;>
    omega

private theorem not_valueTwo_g_of_valueFour {x y z : ℕ} (hxy : x ≤ y) (hUR : z < x + y)
    (hU : y ≤ 2 * x + 1) (h : ValueFour x y z)
    (h2 : (y + z - x) % 8 = 7 ∧
      ((x + 4 < z ∧ y = x) ∨ (x + 5 < z ∧ y = x + 1) ∨ (x + 2 < z ∧ z = x + y - 1))) : False := by
  -- Name the truncated differences, which `omega` would otherwise split on.
  obtain ⟨hs₂, h2⟩ := h2
  generalize hs₀ : y + z - x = s at hs₂
  generalize hw₁ : x + y - 1 = w₁ at h2
  have : x + s = y + z := by omega
  have : w₁ + 1 = x + y := by omega
  clear hs₀ hw₁
  unfold ValueFour ValueFourU at h
  rcases h2 with h2 | h2 | h2 <;>
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;>
    omega

private theorem not_valueTwo_hi_of_valueFour {x y z : ℕ} (hUR : z < x + y)
    (hU : y ≤ 2 * x + 1) (h : ValueFour x y z)
    (h2 : ((y + z - x) % 8 = 4 ∧ x = y ∧ x % 2 = 1 ∧ x + 4 < z) ∨
      ((y + z - x) % 4 = 2 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ x + 2 < z ∧
        ¬ ((y + z - x) % 8 = 6 ∧ x + 4 < z ∧ y ≤ x + 1) ∧
        ¬ ((y + z - x) % 8 = 6 ∧ z = x + y - 2))) : False := by
  generalize hs₀ : y + z - x = s at h2
  have : x + s = y + z := by omega
  clear hs₀
  unfold ValueFour ValueFourU at h
  -- In `U`, the only case of `ValueFour` with `y + z - x ≡ 2 (mod 4)` is (d), where `z = x + 2`.
  rcases h2 with h2 | ⟨hs₂, -, hz₂, -, -⟩ <;>
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;>
    omega

-- No triple of value four has value two.
private theorem not_valueTwo_of_valueFour {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ValueFour x y z) : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 2) := by
  intro h2
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U x y z hxy hyz ⟨hUR, hU⟩] at h2
      simp only [Nat.odd_iff, Nat.even_iff] at h2
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
      · exact not_valueTwo_af_of_valueFour hUR h (.inl h2)
      · exact not_valueTwo_af_of_valueFour hUR h (.inr (.inl h2))
      · exact not_valueTwo_af_of_valueFour hUR h (.inr (.inr (.inl h2)))
      · exact not_valueTwo_af_of_valueFour hUR h (.inr (.inr (.inr (.inl h2))))
      · exact not_valueTwo_af_of_valueFour hUR h (.inr (.inr (.inr (.inr (.inl h2)))))
      · exact not_valueTwo_af_of_valueFour hUR h (.inr (.inr (.inr (.inr (.inr h2)))))
      · exact not_valueTwo_g_of_valueFour hxy hUR hU h h2
      · exact not_valueTwo_hi_of_valueFour hUR hU h (.inl h2)
      · exact not_valueTwo_hi_of_valueFour hUR hU h (.inr h2)
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      unfold ValueFour at h
      rcases h with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -⟩ <;> omega
  · rcases le_or_gt y (2 * x) with hL | hD
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩] at h2
      unfold ValueFour at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩ <;> omega
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      unfold ValueFour at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega

-- No triple of value four in `U` has value three there. The three lemmas below treat the cases
-- (a)–(d), (e)–(f) and (g) of `princessRosesHelper_equiv_nimHeap_three_iff_of_mem_U`.
private theorem not_valueThree_ad_of_valueFour {x y z : ℕ} (hUR : z < x + y)
    (h : ValueFour x y z)
    (h3 : ((x = 1 ∧ y = 2 ∧ z = 2) ∨ (x = 2 ∧ y = 2 ∧ z = 3) ∨ (x = 5 ∧ y = 6 ∧ z = 6) ∨
          (x = 6 ∧ y = 6 ∧ z = 7) ∨ (x = 3 ∧ y = 4 ∧ z = 5) ∨ (x = 5 ∧ y = 5 ∧ z = 8)) ∨
        (y = x ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4) ∨
        (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
        (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1 ∧ x ≠ 5)) : False := by
  unfold ValueFour ValueFourU at h
  rcases h3 with (h3 | h3 | h3 | h3 | h3 | h3) | h3 | h3 | h3 <;>
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;>
    omega

private theorem not_valueThree_ef_of_valueFour {x y z : ℕ} (hxy : x ≤ y) (hUR : z < x + y)
    (hU : y ≤ 2 * x + 1) (h : ValueFour x y z)
    (h3 : ((y + z - x) % 8 = 0 ∧ x = y ∧ x % 2 = 1 ∧ x + 5 < z) ∨
      ((y + z - x) % 8 = 6 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧
        ((x + 4 < z ∧ y ≤ x + 1) ∨ (x + 2 < z ∧ z = x + y - 2)))) : False := by
  generalize hs₀ : y + z - x = s at h3
  generalize hw₂ : x + y - 2 = w₂ at h3
  have : x + s = y + z := by omega
  have : w₂ + 2 = x + y := by omega
  clear hs₀ hw₂
  unfold ValueFour ValueFourU at h
  rcases h3 with h3 | ⟨hs₆, -, h3 | h3⟩ <;>
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;>
    omega

private theorem not_valueThree_g_of_valueFour {x y z : ℕ} (hUR : z < x + y)
    (hU : y ≤ 2 * x + 1) (h : ValueFour x y z)
    (h3 : (y + z - x) % 4 = 3 ∧ x + 2 < z ∧
      ¬ ((y + z - x) % 8 = 7 ∧ x + 4 < z ∧ y ≤ x + 2) ∧
      ¬ ((y + z - x) % 8 = 7 ∧ y ≤ 2 * x ∧ x + y - z ≤ 3)) : False := by
  obtain ⟨hs₃, hz, h₅, -⟩ := h3
  generalize hs₀ : y + z - x = s at hs₃ h₅
  have : x + s = y + z := by omega
  clear hs₀
  unfold ValueFour ValueFourU at h
  -- In `U`, the only case of `ValueFour` with `y + z - x ≡ 3 (mod 4)` and `z > x + 2` is (e),
  -- where the first exception of case (g) holds.
  rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;>
    first
    | (clear h₅; omega)
    | exact h₅ ⟨by clear h₅; omega, by clear h₅; omega, by clear h₅; omega⟩

-- No triple of value four has value three.
private theorem not_valueThree_of_valueFour {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ValueFour x y z) : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 3) := by
  intro h3
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_U x y z hxy hyz ⟨hUR, hU⟩] at h3
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Nat.odd_iff,
        Nat.even_iff] at h3
      rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact not_valueThree_ad_of_valueFour hUR h (.inl h3)
      · exact not_valueThree_ad_of_valueFour hUR h (.inr (.inl h3))
      · exact not_valueThree_ad_of_valueFour hUR h (.inr (.inr (.inl h3)))
      · exact not_valueThree_ad_of_valueFour hUR h (.inr (.inr (.inr h3)))
      · exact not_valueThree_ef_of_valueFour hxy hUR hU h (.inl h3)
      · exact not_valueThree_ef_of_valueFour hxy hUR hU h (.inr h3)
      · exact not_valueThree_g_of_valueFour hUR hU h h3
    · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩] at h3
      unfold ValueFour at h
      rcases h with ⟨-, h, -⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩ <;> omega
  · rcases le_or_gt y (2 * x) with hL | hD
    · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩] at h3
      unfold ValueFour at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩ <;> omega
    · rw [princessRosesHelper_equiv_nimHeap_three_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.even_iff, Nat.odd_iff, Nat.even_iff] at h3
      unfold ValueFour at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega

-- The sorted triples of value four are those of `ValueFour`.
private theorem princessRosesHelper_equiv_nimHeap_four_iff_valueFour {x y z : ℕ} (hxy : x ≤ y)
    (hyz : y ≤ z) : Equiv (princessRosesHelper (x, y, z)) (nimHeap 4) ↔ ValueFour x y z := by
  refine equiv_nimHeap_iff_mem_of_forall_mem_iff (princessRosesHelper (x, y, z)) 4
    {p | p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2} {p | ValueFour p.1 p.2.1 p.2.2} ?_ ?_
    (p := (x, y, z)) ⟨hxy, hyz⟩
  · rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ hq
    obtain ⟨-, -, -, hab, hbc, -⟩ := mem_princessRosesHelperMoves.mp hq
    exact ⟨hab, hbc⟩
  · rintro ⟨a, b, c⟩ ⟨hab, hbc⟩
    dsimp only at hab hbc
    -- Changing the start of the helper game gives the helper game started there.
    change ValueFour a b c ↔ (∀ m < 4, ¬ Equiv (princessRosesHelper (a, b, c)) (nimHeap m)) ∧
      ∀ q ∈ princessRosesHelperMoves (a, b, c), ¬ ValueFour q.1 q.2.1 q.2.2
    constructor
    · intro hV
      refine ⟨fun m hm hm' => ?_,
        fun ⟨a', b', c'⟩ hq => not_valueFour_of_mem_moves hab hbc hq hV⟩
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
      · rw [princessRosesHelper_equiv_nimHeap_zero_iff a b c hab hbc, Nat.even_iff, Nat.even_iff,
          Nat.even_iff] at hm'
        exact not_allEven_of_valueFour hV hm'
      · exact not_valueOne_of_valueFour hab hbc hV hm'
      · exact not_valueTwo_of_valueFour hab hbc hV hm'
      · exact not_valueThree_of_valueFour hab hbc hV hm'
    · rintro ⟨h0123, hnone⟩
      by_contra hV
      obtain ⟨a', b', c', hq, hV'⟩ := exists_valueFour_mem_moves hab hbc (h0123 0 (by decide))
        (h0123 1 (by decide)) (h0123 2 (by decide)) (h0123 3 (by decide)) hV
      exact hnone (a', b', c') hq hV'

-- On `U`, `ValueFour` says what Theorem 13 lists for the value four, with `Even` written as a
-- residue modulo 2 and the four triples of case (a) and the triple `(5, 5, 8)` written out.
private theorem valueFour_iff_rhs_of_mem_U {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hU : z < x + y ∧ y ≤ 2 * x + 1) :
    ValueFour x y z ↔
      ((x = 2 ∧ y = 3 ∧ z = 3) ∨ (x = 5 ∧ y = 6 ∧ z = 7) ∨ (x = 4 ∧ y = 4 ∧ z = 5) ∨
          (x = 7 ∧ y = 8 ∧ z = 8)) ∨
        (y = x ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2 ∧ x ≠ 6) ∨
        (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1 ∧ x ≠ 5) ∨
        (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
        (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 1) ∨
        ((y + z - x) % 4 = 0 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ x + 2 < z ∧
          ¬ ((x = 5 ∧ y = 5 ∧ z = 8) ∨
            (x + 4 < z ∧ (y + z - x) % 8 = 4 ∧ x = y) ∨
            (x + 5 < z ∧ (y + z - x) % 8 = 0 ∧ x = y) ∨
            (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8) ∨
            (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
            (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) ∨
            (y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1) ∨
            (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1))) := by
  have hsub : x ≤ y + z := Nat.le_add_right_of_le hxy
  constructor
  · intro h
    unfold ValueFour ValueFourU at h
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    -- The thirteen cases of (f), and the regions `R` and `L ∪ D`, which `hU` excludes.
    all_goals first
      | (exfalso; omega)
      | exact .inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, by omega, by
          rintro (h' | h' | h' | h' | h' | h' | h' | h') <;> omega⟩))))
  · rintro ((h | h | h | h) | h | h | h | h | ⟨hs, hA, hz, he⟩)
    · exact valueFour_a₁ ⟨hU.1, hU.2, h⟩
    · exact valueFour_a₂ ⟨hU.1, hU.2, h⟩
    · exact valueFour_a₃ ⟨hU.1, hU.2, h⟩
    · exact valueFour_a₄ ⟨hU.1, hU.2, h⟩
    · exact valueFour_b ⟨hU.1, hU.2, h⟩
    · exact valueFour_c ⟨hU.1, hU.2, h⟩
    · exact valueFour_d ⟨hU.1, hU.2, h⟩
    · exact valueFour_e ⟨hU.1, hU.2, h⟩
    · have hA' : 0 < x % 2 + y % 2 + z % 2 := by clear he; omega
      simp only [not_or] at he
      obtain ⟨he₁, he₂, he₃, he₄, he₅, he₆, he₇, he₈⟩ := he
      exact .inl ⟨hU.1, hU.2,
        valueFourU_of_f hxy hU.1 hs hA' hz he₁ he₂ he₃ he₄ he₅ he₆ he₇ he₈⟩

/-- **P&R Helper positions of Sprague–Grundy value 4 on region U.** For natural numbers
$x \le y \le z$ with $z < x + y$ and $y \le 2x + 1$ (the region $U$), write $s = y + z - x$. The
P&R Helper game started at $[x, y, z]$ is equivalent to the Nim heap of size $4$ (that is, has
Sprague–Grundy value $4$) if and only if one of the following holds:
(a) $(x, y, z)$ is one of $(2, 3, 3)$, $(5, 6, 7)$, $(4, 4, 5)$, $(7, 8, 8)$;
(b) $y = x$, $z = x + 1$, $x \equiv 2 \pmod 4$ and $x \notin \{2, 6\}$;
(c) $y = x + 1$, $z = x + 1$, $x \equiv 1 \pmod 4$ and $x \notin \{1, 5\}$;
(d) $y = x + 1$, $z = x + 2$, $x \equiv 3 \pmod 4$ and $x \notin \{3, 7\}$;
(e) $y = x + 1$, $z = x + 5$ and $x \equiv 1 \pmod 8$;
(f) $s \equiv 0 \pmod 4$, $x$, $y$, $z$ are not all even, $z > x + 2$, and none of the
following holds: $(x, y, z) = (5, 5, 8)$; $z > x + 4$, $s \equiv 4 \pmod 8$ and $y = x$;
$z > x + 5$, $s \equiv 0 \pmod 8$ and $y = x$; $y = x + 1$, $z = x + 3$, $x \equiv 0 \pmod 4$
and $x \notin \{0, 4, 8\}$; $y = x + 2$, $z = x + 3$, $x \equiv 3 \pmod 4$ and
$x \notin \{3, 7\}$; $y = x + 1$, $z = x + 5$ and $x \equiv 2 \pmod 8$; $y = x + 2$,
$z = x + 5$ and $x \equiv 1 \pmod 8$; $y = x + 1$, $z = x + 6$ and $x \equiv 1 \pmod 8$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 13 (`integers-2026-G4-thm-13`), value `4` on `U`. -/
public theorem princessRosesHelper_equiv_nimHeap_four_iff_of_mem_U (x y z : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hU : z < x + y ∧ y ≤ 2 * x + 1) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 4) ↔
      (x, y, z) ∈ [(2, 3, 3), (5, 6, 7), (4, 4, 5), (7, 8, 8)] ∨
        (y = x ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2 ∧ x ≠ 6) ∨
        (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1 ∧ x ≠ 5) ∨
        (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
        (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 1) ∨
        ((y + z - x) % 4 = 0 ∧ ¬ (Even x ∧ Even y ∧ Even z) ∧ x + 2 < z ∧
          ¬ ((x, y, z) = (5, 5, 8) ∨
            (x + 4 < z ∧ (y + z - x) % 8 = 4 ∧ x = y) ∨
            (x + 5 < z ∧ (y + z - x) % 8 = 0 ∧ x = y) ∨
            (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8) ∨
            (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
            (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) ∨
            (y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1) ∨
            (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1))) := by
  rw [princessRosesHelper_equiv_nimHeap_four_iff_valueFour hxy hyz,
    valueFour_iff_rhs_of_mem_U hxy hyz hU]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Nat.even_iff]

-- For `x ≤ y ≤ z` in `U`, a position of none of the values zero to four is one that Theorem 13
-- lists for the value five or is `[x, x + 2, x + 5]` with `x ≡ 1 (mod 8)`, to which it gives the
-- value six. It is public for the statements of Theorem 13 about those two values on `U`.
public theorem princessRosesHelper_five_or_six_of_mem_U (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hU : z < x + y ∧ y ≤ 2 * x + 1)
    (h : ∀ m < 5, ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) :
    ((x, y, z) ∈ [(3, 4, 4), (7, 8, 9)] ∨
        (y = x + 1 ∧ z = x + 3 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8) ∨
        (y = x + 2 ∧ z = x + 3 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
        (y = x + 1 ∧ z = x + 5 ∧ x % 8 = 2) ∨
        (y = x + 1 ∧ z = x + 6 ∧ x % 8 = 1) ∨
        ((y + z - x) % 8 = 7 ∧ x + 4 < z ∧ y = x + 2 ∧ 2 < x + y - z) ∨
        ((y + z - x) % 8 = 7 ∧ z = x + y - 3 ∧ x + 2 < y ∧ y ≤ 2 * x)) ∨
      (y = x + 2 ∧ z = x + 5 ∧ x % 8 = 1) := by
  have h0 := h 0 (by decide)
  rw [princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz, Nat.even_iff, Nat.even_iff,
    Nat.even_iff] at h0
  have h4 := mt (princessRosesHelper_equiv_nimHeap_four_iff_valueFour hxy hyz).2 (h 4 (by decide))
  rcases special_or_five_of_mem_U hxy hyz hU.1 hU.2 (by omega) (h 1 (by decide))
      (h 2 (by decide)) (h 3 (by decide)) h4 with
    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | hs | hs | hs | hs | hs) | hs | hs
  · exact .inl (.inl (by decide))
  · exact .inl (.inl (by decide))
  · exact .inl (.inr (.inl ⟨hs.1, hs.2.1, hs.2.2.1, by omega, hs.2.2.2⟩))
  · exact .inl (.inr (.inr (.inl hs)))
  · exact .inl (.inr (.inr (.inr (.inl hs))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl hs)))))
  · exact .inr hs
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hs.2.1, hs.2.2.1, by omega⟩))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, hs.2.2.1,
      hs.2.2.2⟩))))))

-- For `x ≤ y ≤ z` with `z < x + y` and `y > 2x + 1` (the region `R`), `[x, y, z]` has value four
-- exactly when `x` is odd and `y + z - x ≡ 0 (mod 4)` (Theorem 13, fifth bullet). It is public for
-- the statements of Theorem 13 about the other values and about the region `R`.
public theorem princessRosesHelper_equiv_nimHeap_four_iff_of_mem_R (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hR : z < x + y ∧ 2 * x + 1 < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 4) ↔ Odd x ∧ (y + z - x) % 4 = 0 := by
  rw [princessRosesHelper_equiv_nimHeap_four_iff_valueFour hxy hyz, Nat.odd_iff]
  constructor
  · rintro (⟨-, h, -⟩ | ⟨-, -, h, h'⟩ | ⟨h, -⟩) <;> omega
  · exact fun h => valueFour_R ⟨hR.1, hR.2, h.1, by omega⟩

-- For `x ≤ y ≤ z` with `z ≥ x + y` and `y ≤ 2x` (the region `L`), `[x, y, z]` has value four
-- exactly when it has parity `[O, E, O]` (Theorem 13, fifth bullet). It is public for the
-- statements of Theorem 13 about the other values and about the region `L`.
public theorem princessRosesHelper_equiv_nimHeap_four_iff_of_mem_L (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hL : x + y ≤ z ∧ y ≤ 2 * x) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 4) ↔ Odd x ∧ Even y ∧ Odd z := by
  rw [princessRosesHelper_equiv_nimHeap_four_iff_valueFour hxy hyz, Nat.odd_iff, Nat.even_iff,
    Nat.odd_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    all_goals first | exact h | omega
  · exact fun h => valueFour_LD ⟨hL.1, h⟩

-- For `x ≤ y ≤ z` with `z ≥ x + y` and `y > 2x` (the region `D`), `[x, y, z]` has value four
-- exactly when it has parity `[O, E, O]` (Theorem 13, fifth bullet). It is public for the
-- statements of Theorem 13 about the other values and about the region `D`.
public theorem princessRosesHelper_equiv_nimHeap_four_iff_of_mem_D (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hD : x + y ≤ z ∧ 2 * x < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 4) ↔ Odd x ∧ Even y ∧ Odd z := by
  rw [princessRosesHelper_equiv_nimHeap_four_iff_valueFour hxy hyz, Nat.odd_iff, Nat.even_iff,
    Nat.odd_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    all_goals first | exact h | omega
  · exact fun h => valueFour_LD ⟨hD.1, h⟩

end MetaMathlibExt
