/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessRosesHelperValueTwo
import MathlibExt.GameTheory.SpragueGrundyValues

/-!
# P&R Helper positions of Sprague–Grundy value three

Let `x ≤ y ≤ z` be natural numbers. Theorem 13 of Friedman's paper lists the positions `[x, y, z]`
of P&R Helper that have Sprague–Grundy value three, that is, are equivalent to the Nim heap `*3`,
region by region: seven cases on `U` (`z < x + y`, `y ≤ 2x + 1`), the condition
`y + z - x ≡ 3 (mod 4)` on `R` (`z < x + y`, `y > 2x + 1`), the condition `y + 2z - 2x ≡ 1 (mod 4)`
on `L` (`z ≥ x + y`, `y ≤ 2x`) and the parity pattern `[E, O, E]` on `D` (`z ≥ x + y`, `y > 2x`).

A position has value three exactly when it has none of the values zero, one and two and none of
its options has value three (`equiv_nimHeap_iff_mem_of_forall_mem_iff`). The sorted triples of the
values zero, one and two are known from `PrincessRosesHelper`, `PrincessRosesHelperValueOne` and
`PrincessRosesHelperValueTwo`. The proof checks three facts about the set `V` of sorted triples that
Theorem 13 lists for the value three: no triple of `V` has value zero, one or two, no legal move
joins two triples of `V`, and from every other sorted triple of none of those values some legal
move leads into `V`. On `U` that move is chosen by the parities of `x`, `y`, `z` and by `y + z - x`
modulo 8, except for some triples with `y ≤ x + 2` or with `z + 2 = x + y`; on `R` by `y + z - x`
modulo 4; on `L` by `y + 2z - 2x` modulo 4; and on `D` by the parities.

## Main results

* `MetaMathlibExt.princessRosesHelper_equiv_nimHeap_three_iff_of_mem_U`: for `x ≤ y ≤ z` in `U`,
  the positions of P&R Helper equivalent to `*3`.

## Implementation notes

The value-three criteria on `R`, `L` and `D`,
`MetaMathlibExt.princessRosesHelper_equiv_nimHeap_three_iff_of_mem_R`, `…_of_mem_L` and
`…_of_mem_D`, are public for the parts of Theorem 13 about the other values, since a position in
one region can have options in another.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 3.2, Theorem 13 (fourth bullet, p. 12).
  <https://math.colgate.edu/~integers/aag4/aag4.pdf>
-/

namespace MetaMathlibExt

open SpragueGrundy

-- The sorted triples of value three in the region `U` (`z < x + y`, `y ≤ 2x + 1`): the cases
-- (a)–(g) of Theorem 13, in order, with (a) split into its six triples, (f) into its two
-- alternatives and (g) into the residues `y + z - x ≡ 3` and `≡ 7 (mod 8)`. For `x ≤ y`,
-- `(y + z) % 8 = (x + r) % 8` says `y + z - x ≡ r (mod 8)`, and `0 < x % 2 + y % 2 + z % 2` says
-- that `x`, `y`, `z` are not all even. The statement avoids truncated subtraction, which `omega`
-- splits on.
private def ValueThreeU (x y z : ℕ) : Prop :=
  (x = 1 ∧ y = 2 ∧ z = 2) ∨
    (x = 2 ∧ y = 2 ∧ z = 3) ∨
    (x = 5 ∧ y = 6 ∧ z = 6) ∨
    (x = 6 ∧ y = 6 ∧ z = 7) ∨
    (x = 3 ∧ y = 4 ∧ z = 5) ∨
    (x = 5 ∧ y = 5 ∧ z = 8) ∨
    (y = x ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4) ∨
    (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
    (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1 ∧ x ≠ 5) ∨
    ((y + z) % 8 = x % 8 ∧ x = y ∧ x % 2 = 1 ∧ x + 5 < z) ∨
    ((y + z) % 8 = (x + 6) % 8 ∧ 0 < x % 2 + y % 2 + z % 2 ∧ x + 4 < z ∧ y ≤ x + 1) ∨
    ((y + z) % 8 = (x + 6) % 8 ∧ 0 < x % 2 + y % 2 + z % 2 ∧ x + 2 < z ∧ z + 2 = x + y) ∨
    ((y + z) % 8 = (x + 3) % 8 ∧ x + 2 < z) ∨
    ((y + z) % 8 = (x + 7) % 8 ∧ x + 2 < z ∧ (z ≤ x + 4 ∨ x + 2 < y) ∧
      (2 * x < y ∨ z + 3 < x + y))

-- The sorted triples of value three in Theorem 13, region by region: `U`, `R` (`z < x + y`,
-- `y > 2x + 1`; for `x ≤ y`, `(y + z) % 4 = (x + 3) % 4` says `y + z - x ≡ 3 (mod 4)`), `L`
-- (`z ≥ x + y`, `y ≤ 2x`; for `x ≤ z`, `(y + 2z) % 4 = (2x + 1) % 4` says
-- `y + 2z - 2x ≡ 1 (mod 4)`) and `D` (`z ≥ x + y`, `y > 2x`).
private def ValueThree (x y z : ℕ) : Prop :=
  (z < x + y ∧ y ≤ 2 * x + 1 ∧ ValueThreeU x y z) ∨
    (z < x + y ∧ 2 * x + 1 < y ∧ (y + z) % 4 = (x + 3) % 4) ∨
    (x + y ≤ z ∧ y ≤ 2 * x ∧ (y + 2 * z) % 4 = (2 * x + 1) % 4) ∨
    (x + y ≤ z ∧ 2 * x < y ∧ x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 0)

section constructors

variable {x y z : ℕ}

private theorem valueThree_a₁ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 1 ∧ y = 2 ∧ z = 2) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inl h.2.2⟩

private theorem valueThree_a₂ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 2 ∧ y = 2 ∧ z = 3) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inl h.2.2)⟩

private theorem valueThree_a₃ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 5 ∧ y = 6 ∧ z = 6) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inl h.2.2))⟩

private theorem valueThree_a₄ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 6 ∧ y = 6 ∧ z = 7) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inl h.2.2)))⟩

private theorem valueThree_a₅ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 3 ∧ y = 4 ∧ z = 5) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inl h.2.2))))⟩

private theorem valueThree_a₆ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ x = 5 ∧ y = 5 ∧ z = 8) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inl h.2.2)))))⟩

private theorem valueThree_b
    (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inl h.2.2))))))⟩

private theorem valueThree_c (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 1 ∧ x % 4 = 3 ∧ x
    ≠ 3 ∧ x ≠ 7) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h.2.2)))))))⟩

private theorem valueThree_d (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ y = x + 1 ∧ z = x + 2 ∧ x % 4 = 1 ∧ x
    ≠ 1 ∧ x ≠ 5) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h.2.2))))))))⟩

private theorem valueThree_e (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = x % 8 ∧ x = y ∧ x % 2 =
    1 ∧ x + 5 < z) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h.2.2)))))))))⟩

private theorem valueThree_f₁ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 6) % 8 ∧
    0 < x % 2 + y % 2 + z % 2 ∧ x + 4 < z ∧ y ≤ x + 1) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    h.2.2))))))))))⟩

private theorem valueThree_f₂ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 6) % 8 ∧
    0 < x % 2 + y % 2 + z % 2 ∧ x + 2 < z ∧ z + 2 = x + y) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    h.2.2)))))))))))⟩

private theorem valueThree_g₃ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 3) % 8 ∧ x + 2 <
    z) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    h.2.2))))))))))))⟩

private theorem valueThree_g₇ (h : z < x + y ∧ y ≤ 2 * x + 1 ∧ (y + z) % 8 = (x + 7) % 8 ∧
    x + 2 < z ∧ (z ≤ x + 4 ∨ x + 2 < y) ∧ (2 * x < y ∨ z + 3 < x + y)) :
    ValueThree x y z :=
  .inl ⟨h.1, h.2.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    h.2.2))))))))))))⟩

private theorem valueThree_R (h : z < x + y ∧ 2 * x + 1 < y ∧ (y + z) % 4 = (x + 3) % 4) :
    ValueThree x y z :=
  .inr (.inl h)

private theorem valueThree_L (h : x + y ≤ z ∧ y ≤ 2 * x ∧ (y + 2 * z) % 4 = (2 * x + 1) % 4) :
    ValueThree x y z :=
  .inr (.inr (.inl h))

private theorem valueThree_D (h : x + y ≤ z ∧ 2 * x < y ∧ x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 0) :
    ValueThree x y z :=
  .inr (.inr (.inr h))

end constructors

/-! ### No move joins two triples of value three -/

-- Each lemma below fixes one move, from `p` to `q = (a, b, c)`, and compares every case of
-- `ValueThree` at `p` with every case at `q`; writing `p` as `q` plus the move avoids truncated
-- subtraction.

private theorem not_valueThree_of_add_one_add_one_add_one {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ValueThree (a + 1) (b + 1) (c + 1)) : ¬ ValueThree a b c := by
  intro h'
  unfold ValueThree ValueThreeU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      ⟨hs', hz', h₃' | h₃', h₄' | h₄'⟩⟩ | h' | h' | h' <;>
    omega

private theorem not_valueThree_of_add_one {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ValueThree (a + 1) b c) : ¬ ValueThree a b c := by
  intro h'
  unfold ValueThree ValueThreeU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      ⟨hs', hz', h₃' | h₃', h₄' | h₄'⟩⟩ | h' | h' | h' <;>
    omega

private theorem not_valueThree_of_add_one_add_two_add_one {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ValueThree (a + 1) (b + 2) (c + 1)) : ¬ ValueThree a b c := by
  intro h'
  unfold ValueThree ValueThreeU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      ⟨hs', hz', h₃' | h₃', h₄' | h₄'⟩⟩ | h' | h' | h' <;>
    omega

private theorem not_valueThree_of_add_one_add_one_add_two {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ValueThree (a + 1) (b + 1) (c + 2)) : ¬ ValueThree a b c := by
  intro h'
  unfold ValueThree ValueThreeU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      ⟨hs', hz', h₃' | h₃', h₄' | h₄'⟩⟩ | h' | h' | h' <;>
    omega

private theorem not_valueThree_of_add_zero_add_one_add_zero {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ValueThree a (b + 1) c) : ¬ ValueThree a b c := by
  intro h'
  unfold ValueThree ValueThreeU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      ⟨hs', hz', h₃' | h₃', h₄' | h₄'⟩⟩ | h' | h' | h' <;>
    omega

private theorem not_valueThree_of_add_zero_add_one_add_one {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ValueThree a (b + 1) (c + 1)) : ¬ ValueThree a b c := by
  intro h'
  unfold ValueThree ValueThreeU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      ⟨hs', hz', h₃' | h₃', h₄' | h₄'⟩⟩ | h' | h' | h' <;>
    omega

private theorem not_valueThree_of_add_zero_add_zero_add_one {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ValueThree a b (c + 1)) : ¬ ValueThree a b c := by
  intro h'
  unfold ValueThree ValueThreeU at h h'
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | h | h | h <;>
    rcases h' with ⟨h₁', h₂', h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
      ⟨hs', hz', h₃' | h₃', h₄' | h₄'⟩⟩ | h' | h' | h' <;>
    omega

-- No legal move leads from a triple of value three to another one.
private theorem not_valueThree_of_mem_moves {x y z x' y' z' : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hm : (x', y', z') ∈ princessRosesHelperMoves (x, y, z)) (h : ValueThree x y z) :
    ¬ ValueThree x' y' z' := by
  have hm' := (mem_princessRosesHelperMoves_of_le hxy hyz).mp hm
  simp only [Prod.mk.injEq] at hm'
  rcases hm' with ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, hlt, rfl, rfl, rfl⟩ |
      ⟨hx, hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueThree_of_add_one_add_one_add_one (by omega) (by omega) h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using not_valueThree_of_add_one (by omega) (by omega) h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 2 := ⟨y - 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueThree_of_add_one_add_two_add_one (by omega) (by omega) h
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 2 := ⟨z - 2, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueThree_of_add_one_add_one_add_two (by omega) (by omega) h
  · obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueThree_of_add_zero_add_one_add_zero (by omega) (by omega) h
  · obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueThree_of_add_zero_add_one_add_one (by omega) (by omega) h
  · obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      not_valueThree_of_add_zero_add_zero_add_one (by omega) (by omega) h

/-! ### Reaching value three

From a sorted triple outside `ValueThree` of value neither zero, one nor two, a move reaches
`ValueThree`. -/

-- The residues used to choose a move, proved apart from the facts of each branch.
private theorem mod_eight_cases_of_odd {s : ℕ} (h : s % 2 = 1) :
    s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by
  omega

private theorem mod_eight_cases_of_even {s : ℕ} (h : s % 2 = 0) :
    s % 8 = 0 ∨ s % 8 = 2 ∨ s % 8 = 4 ∨ s % 8 = 6 := by
  omega

private theorem mod_four_cases (s : ℕ) : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by
  omega

-- In `U` with `y + z - x ≡ 7 (mod 8)`, a triple outside `ValueThree` fails case (g): `z ≤ x + 2`,
-- or `z > x + 4` and `y ≤ x + 2`, or `y ≤ 2x` and `x + y - z ≤ 3`.
private theorem g₇_cases_of_not_valueThree {x y z : ℕ} (hUR : z < x + y) (hU : y ≤ 2 * x + 1)
    (hs : (y + z) % 8 = (x + 7) % 8) (h3 : ¬ ValueThree x y z) :
    z ≤ x + 2 ∨ (x + 4 < z ∧ y ≤ x + 2) ∨ (y ≤ 2 * x ∧ x + y ≤ z + 3) := by
  by_contra h
  exact h3 (valueThree_g₇ ⟨hUR, hU, hs, by omega, by omega, by omega⟩)

-- In `U`, the move depends on the parities of `x`, `y`, `z` and on `y + z - x` modulo 8, except for
-- some triples with `y ≤ x + 2` or with `z + 2 = x + y`; each lemma below treats one parity
-- pattern. The negated cases of the value-one and value-two criteria, and those taken from `h3`,
-- exclude the triples that the conditions of a branch would otherwise allow; each branch keeps only
-- the facts it uses, as `omega` splits on every disjunction it sees.

private theorem exists_valueThree_of_mem_U_EEO {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 0) (hy : y % 2 = 0) (hz : z % 2 = 1)
    (h1e : ¬ ((y + z - x) % 4 = 1 ∧ x + 1 < z))
    (h2g : ¬ ((y + z - x) % 8 = 7 ∧
      ((x + 4 < z ∧ y = x) ∨ (x + 5 < z ∧ y = x + 1) ∨ (x + 2 < z ∧ z = x + y - 1))))
    (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  by_cases hd : y = x ∧ z = x + 1
  · -- `[x, x, x + 1]`: the move `(1, 0, 0)` reaches `[x - 1, x, x + 1]`.
    have := mt valueThree_a₂ h3
    have := mt valueThree_a₄ h3
    have := mt valueThree_b h3
    clear h1e h2g h3
    by_cases h4 : x = 4
    · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_a₅ (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_d (by omega)⟩
  have hs₂ : (y + z - x) % 2 = 1 := by clear * - hxy hx hy hz; omega
  rcases mod_eight_cases_of_odd hs₂ with hs | hs | hs | hs
  · clear h2g h3
    omega
  · have := mt valueThree_g₃ h3
    clear h1e h2g h3
    omega
  · clear h2g h3
    omega
  · have hg₁ : ¬ (x + 4 < z ∧ y = x) := fun h => h2g ⟨hs, .inl h⟩
    have hg₃ : ¬ (x + 2 < z ∧ z = x + y - 1) := fun h => h2g ⟨hs, .inr (.inr h)⟩
    rcases g₇_cases_of_not_valueThree hUR hU (by omega) h3 with h | h | h <;>
      clear h1e h2g h3
    · omega
    · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_f₁ (by omega)⟩
    · omega

private theorem exists_valueThree_of_mem_U_EOE {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 0) (hy : y % 2 = 1) (hz : z % 2 = 0)
    (h1e : ¬ ((y + z - x) % 4 = 1 ∧ x + 1 < z))
    (h2e : ¬ (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 0 ∧ x ≠ 0)) (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  have hs₂ : (y + z - x) % 2 = 1 := by clear * - hxy hx hy hz; omega
  rcases mod_eight_cases_of_odd hs₂ with hs | hs | hs | hs
  · clear h2e h3
    omega
  · have := mt valueThree_g₃ h3
    clear h1e h3
    omega
  · clear h2e h3
    omega
  · rcases g₇_cases_of_not_valueThree hUR hU (by omega) h3 with h | h | h <;> clear h1e h3
    · omega
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_f₁ (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_f₂ (by omega)⟩

private theorem exists_valueThree_of_mem_U_OEE {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 1) (hy : y % 2 = 0) (hz : z % 2 = 0)
    (h1e : ¬ ((y + z - x) % 4 = 1 ∧ x + 1 < z))
    (h2g : ¬ ((y + z - x) % 8 = 7 ∧
      ((x + 4 < z ∧ y = x) ∨ (x + 5 < z ∧ y = x + 1) ∨ (x + 2 < z ∧ z = x + y - 1))))
    (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  by_cases hd : y = x + 1 ∧ z = x + 1
  · -- `[x, x + 1, x + 1]`: the move `(1, 2, 1)` reaches `[x - 1, x - 1, x]`.
    have := mt valueThree_a₁ h3
    have := mt valueThree_a₃ h3
    have := mt valueThree_c h3
    clear h1e h2g h3
    by_cases h3' : x = 3
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueThree_a₂ (by omega)⟩
    by_cases h7 : x = 7
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueThree_a₄ (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
        (by omega), valueThree_b (by omega)⟩
  have hs₂ : (y + z - x) % 2 = 1 := by clear * - hxy hx hy hz; omega
  rcases mod_eight_cases_of_odd hs₂ with hs | hs | hs | hs
  · clear h2g h3
    omega
  · have := mt valueThree_g₃ h3
    clear h1e h2g h3
    omega
  · clear h2g h3
    omega
  · have hg₂ : ¬ (x + 5 < z ∧ y = x + 1) := fun h => h2g ⟨hs, .inr (.inl h)⟩
    rcases g₇_cases_of_not_valueThree hUR hU (by omega) h3 with h | h | h <;> clear h1e h2g h3
    · omega
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_f₁ (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_L (by omega)⟩

private theorem exists_valueThree_of_mem_U_OOO {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 1)
    (h1a : ¬ (x = 1 ∧ y = 1 ∧ z = 1)) (h1b : ¬ (y = x ∧ z = x ∧ x % 4 = 3))
    (h1e : ¬ ((y + z - x) % 4 = 1 ∧ x + 1 < z)) (h2a : ¬ (y = x ∧ z = x ∧ x % 4 = 1 ∧ x ≠ 1))
    (h2d : ¬ (y = x ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1)) (h2f : ¬ (y = x + 2 ∧ z = x + 2 ∧ x % 4 = 3))
    (h2g : ¬ ((y + z - x) % 8 = 7 ∧
      ((x + 4 < z ∧ y = x) ∨ (x + 5 < z ∧ y = x + 1) ∨ (x + 2 < z ∧ z = x + y - 1))))
    (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  have hs₂ : (y + z - x) % 2 = 1 := by clear * - hxy hx hy hz; omega
  rcases mod_eight_cases_of_odd hs₂ with hs | hs | hs | hs
  · clear h1b h2d h2f h2g h3
    omega
  · have := mt valueThree_g₃ h3
    clear h1a h1e h2a h2g h3
    omega
  · clear h1b h2d h2f h2g h3
    omega
  · have hg₁ : ¬ (x + 4 < z ∧ y = x) := fun h => h2g ⟨hs, .inl h⟩
    have hg₃ : ¬ (x + 2 < z ∧ z = x + y - 1) := fun h => h2g ⟨hs, .inr (.inr h)⟩
    rcases g₇_cases_of_not_valueThree hUR hU (by omega) h3 with h | h | h <;>
      clear h1a h1e h2a h2g h3
    · omega
    · by_cases hf : z + 3 = x + y
      · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueThree_f₂ (by omega)⟩
      · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueThree_f₁ (by omega)⟩
    · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_f₂ (by omega)⟩

private theorem exists_valueThree_of_mem_U_EOO {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 0) (hy : y % 2 = 1) (hz : z % 2 = 1)
    (h1d : ¬ (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0))
    (h2c : ¬ (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2))
    (h2i : ¬ ((y + z - x) % 4 = 2 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ x + 2 < z ∧
      ¬ ((y + z - x) % 8 = 6 ∧ x + 4 < z ∧ y ≤ x + 1) ∧ ¬ ((y + z - x) % 8 = 6 ∧ z = x + y - 2)))
    (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  have hs₂ : (y + z - x) % 2 = 0 := by clear * - hxy hx hy hz; omega
  rcases mod_eight_cases_of_even hs₂ with hs | hs | hs | hs
  · clear h1d h2i h3
    by_cases hg : ((y = x + 1 ∨ (z + 2 = x + y ∧ y < 2 * x)) ∧ y + 4 ≤ z) ∨
        (x = 4 ∧ y = 5 ∧ z = 7)
    · by_cases hL : z + 2 = x + y
      · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
          (by omega), valueThree_L (by omega)⟩
      · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
          (by omega), valueThree_f₁ (by omega)⟩
    · by_cases hR : y = 2 * x + 1
      · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueThree_R (by omega)⟩
      · have h₁ : ¬ (y = x + 1 ∧ y + 4 ≤ z) := fun h => hg (.inl ⟨.inl h.1, h.2⟩)
        have h₂ : ¬ (z + 2 = x + y ∧ y < 2 * x ∧ y + 4 ≤ z) :=
          fun h => hg (.inl ⟨.inr ⟨h.1, h.2.1⟩, h.2.2⟩)
        have h₃ : ¬ (x = 4 ∧ y = 5 ∧ z = 7) := fun h => hg (.inr h)
        clear hg
        exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
          valueThree_g₇ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  · have := mt valueThree_f₁ h3
    clear h2c h3
    by_cases hz : x + 2 < z
    · have := h2i ⟨by omega, by omega, hz, by omega, by omega⟩
      exact this.elim
    · omega
  · clear h1d h2i h3
    by_cases ha : x = 2 ∧ y = 3 ∧ z = 3
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_a₁ (by omega)⟩
    by_cases hR : y = 2 * x + 1
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_R (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_g₃ (by omega)⟩
  · have := mt valueThree_f₁ h3
    clear h2c h3
    by_cases hz : x + 2 < z
    · have := h2i ⟨by omega, by omega, hz, by omega, by omega⟩
      exact this.elim
    · omega

private theorem exists_valueThree_of_mem_U_OEO {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 1) (hy : y % 2 = 0) (hz : z % 2 = 1)
    (h2i : ¬ ((y + z - x) % 4 = 2 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ x + 2 < z ∧
      ¬ ((y + z - x) % 8 = 6 ∧ x + 4 < z ∧ y ≤ x + 1) ∧ ¬ ((y + z - x) % 8 = 6 ∧ z = x + y - 2)))
    (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  have := mt valueThree_d h3
  have hs₂ : (y + z - x) % 2 = 0 := by clear * - hxy hx hy hz; omega
  rcases mod_eight_cases_of_even hs₂ with hs | hs | hs | hs
  · clear h2i h3
    by_cases hg : y = x + 1 ∧ x + 5 ≤ z
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_f₁ (by omega)⟩
    by_cases ha : x = 5 ∧ y = 6 ∧ z = 7
    · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_a₃ (by omega)⟩
    · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_g₇ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  · by_cases hz' : x + 2 < z
    · have := h2i ⟨by omega, by omega, hz', by omega, by omega⟩
      exact this.elim
    clear h2i h3
    exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueThree_g₃ (by omega)⟩
  · clear h2i h3
    exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueThree_g₃ (by omega)⟩
  · have := mt valueThree_a₅ h3
    have := mt valueThree_f₁ h3
    have := mt valueThree_f₂ h3
    by_cases hz' : x + 2 < z
    · have := h2i ⟨by omega, by omega, hz', by omega, by omega⟩
      exact this.elim
    clear h2i h3
    exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueThree_g₇ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

-- `[O, O, E]` with `y + z - x ≡ 0 (mod 8)`.
private theorem exists_valueThree_of_mem_U_OOE_zero {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 0)
    (hs : (y + z - x) % 8 = 0) (h2b : ¬ (y = x ∧ z = x + 1 ∧ x % 4 = 3))
    (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  have ha₆ := mt valueThree_a₆ h3
  have he := mt valueThree_e h3
  clear h3
  by_cases ha : z + 2 = x + y
  · clear h2b
    exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
      (by omega), valueThree_L (by omega)⟩
  clear ha₆
  by_cases hb : y = x + 2 ∧ x + 6 ≤ z
  · clear h2b he
    exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
      (by omega), valueThree_f₁ (by omega)⟩
  by_cases hc : (y = x ∨ y = x + 2) ∧ z = x + 3
  · clear h2b he hb
    obtain ⟨hy' | hy', hz'⟩ := hc <;>
      exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_g₇ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  · have hc₁ : ¬ (y = x ∧ z = x + 3) := fun h => hc ⟨.inl h.1, h.2⟩
    have hc₂ : ¬ (y = x + 2 ∧ z = x + 3) := fun h => hc ⟨.inr h.1, h.2⟩
    clear hc
    -- The three conditions of case (g) at `[x, y, z - 1]`, each from the facts it needs.
    have hz₃ : x + 3 < z := by
      clear he hb ha
      omega
    have hz₅ : z ≤ x + 5 ∨ x + 2 < y := by
      clear h2b hc₁ hc₂ ha
      omega
    have hy₂ : 2 * x < y ∨ z + 2 < x + y := by
      clear h2b hc₁ hc₂ he hb hz₅
      omega
    clear h2b hc₁ hc₂ he hb ha
    exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueThree_g₇ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

private theorem exists_valueThree_of_mem_U_OOE {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hU : y ≤ 2 * x + 1) (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 0)
    (h1c : ¬ (y = x ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1))
    (h2b : ¬ (y = x ∧ z = x + 1 ∧ x % 4 = 3))
    (h2i : ¬ ((y + z - x) % 4 = 2 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ x + 2 < z ∧
      ¬ ((y + z - x) % 8 = 6 ∧ x + 4 < z ∧ y ≤ x + 1) ∧ ¬ ((y + z - x) % 8 = 6 ∧ z = x + y - 2)))
    (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  have hs₂ : (y + z - x) % 2 = 0 := by clear * - hxy hx hy hz; omega
  rcases mod_eight_cases_of_even hs₂ with hs | hs | hs | hs
  · clear h1c h2i
    exact exists_valueThree_of_mem_U_OOE_zero hxy hyz hUR hU hx hy hz hs h2b h3
  · have := mt valueThree_f₁ h3
    clear h2b h3
    by_cases hz' : x + 2 < z
    · have := h2i ⟨by omega, by omega, hz', by omega, by omega⟩
      exact this.elim
    · omega
  · clear h1c h2i h3
    by_cases hR : y = 2 * x + 1
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_R (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_g₃ (by omega)⟩
  · have := mt valueThree_f₁ h3
    clear h2b h3
    by_cases hz' : x + 2 < z
    · have := h2i ⟨by omega, by omega, hz', by omega, by omega⟩
      exact this.elim
    · omega

-- In `R`, the move depends on `y + z - x` modulo 4; its result stays in `R`.
private theorem exists_valueThree_of_mem_R {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hR : 2 * x + 1 < y) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1e : ¬ ((y + z - x) % 4 = 1 ∧ x + 1 < z)) (h2 : ¬ (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1))
    (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  have h₃ := mt valueThree_R h3
  clear h3
  rcases mod_four_cases (y + z - x) with hs | hs | hs | hs
  · clear h1e h₃
    by_cases hyz' : y < z
    · clear hA h2
      exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem_princessRosesHelperMoves hxy hyz hyz',
        valueThree_R (by omega)⟩
    · -- With `y = z`, `y + z - x ≡ 0 (mod 4)` makes `x` even, so the triple is `[E, O, O]` or
      -- all even.
      obtain rfl : y = z := by omega
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> omega
  · clear h2 h₃ hA
    omega
  · clear h1e h2 h₃ hA
    exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueThree_R (by omega)⟩
  · clear h1e h2 hA
    omega

-- In `L`, the move depends on `y + 2z - 2x` modulo 4; its result lies in `L` or, only when
-- `y = 2x`, in `D`.
private theorem exists_valueThree_of_mem_L {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hLD : x + y ≤ z) (hL : y ≤ 2 * x) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1 : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1)) (h2 : ¬ ((y + 2 * z - 2 * x) % 4 = 3))
    (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  have := mt valueThree_L h3
  rcases mod_four_cases (y + 2 * z - 2 * x) with ht | ht | ht | ht
  · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueThree_L (by omega)⟩
  · omega
  · by_cases hD : y = 2 * x
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_D (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
        valueThree_L (by omega)⟩
  · omega

-- In `D`, the move depends only on the parities; its result stays in `D`.
private theorem exists_valueThree_of_mem_D {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hLD : x + y ≤ z) (hD : 2 * x < y) (hA : 0 < x % 2 + y % 2 + z % 2)
    (h1 : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1)) (h2 : ¬ (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1))
    (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  have := mt valueThree_D h3
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · omega
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · exact ⟨_, _, _, sub_one_sub_one_sub_two_mem_princessRosesHelperMoves hxy hyz (by omega)
      (by omega), valueThree_D (by omega)⟩
  · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueThree_D (by omega)⟩
  · exact ⟨_, _, _, sub_one_sub_zero_sub_zero_mem_princessRosesHelperMoves hxy hyz (by omega),
      valueThree_D (by omega)⟩
  · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem_princessRosesHelperMoves hxy hyz (by omega)
      (by omega), valueThree_D (by omega)⟩

-- From a sorted triple of value neither zero, one nor two that is not in `ValueThree`, a legal
-- move reaches `ValueThree`.
private theorem exists_valueThree_mem_moves {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h0 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 0))
    (h1 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1))
    (h2 : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 2)) (h3 : ¬ ValueThree x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueThree x' y' z' := by
  rw [princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz, Nat.even_iff, Nat.even_iff,
    Nat.even_iff] at h0
  have hA : 0 < x % 2 + y % 2 + z % 2 := by omega
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add x y z hxy hyz hUR, Prod.mk.injEq,
      Prod.mk.injEq] at h1
    simp only [not_or] at h1
    obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := h1
    rcases le_or_gt y (2 * x + 1) with hU | hR
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U x y z hxy hyz ⟨hUR, hU⟩] at h2
      simp only [not_or, Nat.odd_iff, Nat.even_iff] at h2
      obtain ⟨h2a, h2b, h2c, h2d, h2e, h2f, h2g, -, h2i⟩ := h2
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
        rcases Nat.mod_two_eq_zero_or_one z with hz | hz
      · exact (h0 ⟨hx, hy, hz⟩).elim
      · exact exists_valueThree_of_mem_U_EEO hxy hyz hUR hU hx hy hz h1e h2g h3
      · exact exists_valueThree_of_mem_U_EOE hxy hyz hUR hU hx hy hz h1e h2e h3
      · exact exists_valueThree_of_mem_U_EOO hxy hyz hUR hU hx hy hz h1d h2c h2i h3
      · exact exists_valueThree_of_mem_U_OEE hxy hyz hUR hU hx hy hz h1e h2g h3
      · exact exists_valueThree_of_mem_U_OEO hxy hyz hUR hU hx hy hz h2i h3
      · exact exists_valueThree_of_mem_U_OOE hxy hyz hUR hU hx hy hz h1c h2b h2i h3
      · exact exists_valueThree_of_mem_U_OOO hxy hyz hUR hU hx hy hz h1a h1b h1e h2a h2d h2f
          h2g h3
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      exact exists_valueThree_of_mem_R hxy hyz hUR hR hA h1e h2 h3
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hLD, Nat.even_iff,
      Nat.even_iff, Nat.odd_iff] at h1
    rcases le_or_gt y (2 * x) with hL | hD
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩] at h2
      exact exists_valueThree_of_mem_L hxy hyz hLD hL hA h1 h2 h3
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      exact exists_valueThree_of_mem_D hxy hyz hLD hD hA h1 h2 h3

/-! ### The sorted triples of value three -/

-- No triple of value three is all even.
private theorem not_allEven_of_valueThree {x y z : ℕ} (h : ValueThree x y z) :
    ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) := by
  unfold ValueThree ValueThreeU at h
  rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | h | h | h <;> omega

-- No triple of value three has value one.
private theorem not_valueOne_of_valueThree {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ValueThree x y z) : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 1) := by
  intro h1
  -- With `x ≤ y + z`, `omega` need not split on the truncated subtraction.
  have hsub : x ≤ y + z := Nat.le_add_right_of_le hxy
  unfold ValueThree ValueThreeU at h
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add x y z hxy hyz hUR, Prod.mk.injEq,
      Prod.mk.injEq] at h1
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
      rcases h with ⟨h₁, h₂, h | h | h | h | h | h | h | h | h | h | h | h | h |
        ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | h | h | h <;>
      omega
  · rw [princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hLD, Nat.even_iff,
      Nat.even_iff, Nat.odd_iff] at h1
    rcases h with ⟨h₁, -⟩ | ⟨h₁, -⟩ | h | h <;> omega

-- No triple of value three in `U` has value two there. The three lemmas below treat the cases
-- (a)–(f), (g) and (h)–(i) of `princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U`.
private theorem not_valueTwo_af_of_valueThree {x y z : ℕ} (hU : y ≤ 2 * x + 1)
    (h : ValueThree x y z)
    (h2 : (y = x ∧ z = x ∧ x % 4 = 1 ∧ x ≠ 1) ∨ (y = x ∧ z = x + 1 ∧ x % 4 = 3) ∨
      (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 2 ∧ x ≠ 2) ∨ (y = x ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1) ∨
      (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 0 ∧ x ≠ 0) ∨ (y = x + 2 ∧ z = x + 2 ∧ x % 4 = 3)) :
    False := by
  unfold ValueThree ValueThreeU at h
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
    omega

private theorem not_valueTwo_g_of_valueThree {x y z : ℕ} (hxy : x ≤ y) (hUR : z < x + y)
    (hU : y ≤ 2 * x + 1) (h : ValueThree x y z)
    (h2 : (y + z - x) % 8 = 7 ∧
      ((x + 4 < z ∧ y = x) ∨ (x + 5 < z ∧ y = x + 1) ∨ (x + 2 < z ∧ z = x + y - 1))) : False := by
  -- Name the truncated differences, which `omega` would otherwise split on.
  obtain ⟨hs₂, h2⟩ := h2
  generalize hs₀ : y + z - x = s at hs₂
  generalize hw₁ : x + y - 1 = w₁ at h2
  have : x + s = y + z := by omega
  have : w₁ + 1 = x + y := by omega
  clear hs₀ hw₁
  unfold ValueThree ValueThreeU at h
  rcases h2 with h2 | h2 | h2 <;>
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
    omega

private theorem not_valueTwo_hi_of_valueThree {x y z : ℕ} (hxy : x ≤ y) (hUR : z < x + y)
    (hU : y ≤ 2 * x + 1) (h : ValueThree x y z)
    (h2 : ((y + z - x) % 8 = 4 ∧ x = y ∧ x % 2 = 1 ∧ x + 4 < z) ∨
      ((y + z - x) % 4 = 2 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ x + 2 < z ∧
        ¬ ((y + z - x) % 8 = 6 ∧ x + 4 < z ∧ y ≤ x + 1) ∧
        ¬ ((y + z - x) % 8 = 6 ∧ z = x + y - 2))) : False := by
  generalize hs₀ : y + z - x = s at h2
  generalize hw₂ : x + y - 2 = w₂ at h2
  have : x + s = y + z := by omega
  have : w₂ + 2 = x + y := by omega
  clear hs₀ hw₂
  unfold ValueThree ValueThreeU at h
  rcases h2 with h2 | ⟨hs₂, hA, hz₂, h₅, h₆⟩
  · rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · -- Most cases contradict `y + z - x ≡ 2 (mod 4)` alone; try that first.
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      first
      | (clear hA h₅ h₆; omega)
      | (clear hA h₆; exact h₅ ⟨by clear h₅; omega, by clear h₅; omega, by clear h₅; omega⟩)
      | (clear hA h₅; exact h₆ ⟨by clear h₆; omega, by clear h₆; omega⟩)

-- No triple of value three has value two.
private theorem not_valueTwo_of_valueThree {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ValueThree x y z) : ¬ Equiv (princessRosesHelper (x, y, z)) (nimHeap 2) := by
  intro h2
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · rcases le_or_gt y (2 * x + 1) with hU | hR
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_U x y z hxy hyz ⟨hUR, hU⟩] at h2
      simp only [Nat.odd_iff, Nat.even_iff] at h2
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
      · exact not_valueTwo_af_of_valueThree hU h (.inl h2)
      · exact not_valueTwo_af_of_valueThree hU h (.inr (.inl h2))
      · exact not_valueTwo_af_of_valueThree hU h (.inr (.inr (.inl h2)))
      · exact not_valueTwo_af_of_valueThree hU h (.inr (.inr (.inr (.inl h2))))
      · exact not_valueTwo_af_of_valueThree hU h (.inr (.inr (.inr (.inr (.inl h2)))))
      · exact not_valueTwo_af_of_valueThree hU h (.inr (.inr (.inr (.inr (.inr h2)))))
      · exact not_valueTwo_g_of_valueThree hxy hUR hU h h2
      · exact not_valueTwo_hi_of_valueThree hxy hUR hU h (.inl h2)
      · exact not_valueTwo_hi_of_valueThree hxy hUR hU h (.inr h2)
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R x y z hxy hyz ⟨hUR, hR⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      unfold ValueThree at h
      rcases h with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · rcases le_or_gt y (2 * x) with hL | hD
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_L x y z hxy hyz ⟨hLD, hL⟩] at h2
      unfold ValueThree at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | h | ⟨-, h, -⟩ <;> omega
    · rw [princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D x y z hxy hyz ⟨hLD, hD⟩,
        Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h2
      unfold ValueThree at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | h <;> omega

-- The sorted triples of value three are those of `ValueThree`.
private theorem princessRosesHelper_equiv_nimHeap_three_iff_valueThree {x y z : ℕ} (hxy : x ≤ y)
    (hyz : y ≤ z) : Equiv (princessRosesHelper (x, y, z)) (nimHeap 3) ↔ ValueThree x y z := by
  refine equiv_nimHeap_iff_mem_of_forall_mem_iff (princessRosesHelper (x, y, z)) 3
    {p | p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2} {p | ValueThree p.1 p.2.1 p.2.2} ?_ ?_
    (p := (x, y, z)) ⟨hxy, hyz⟩
  · rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ hq
    obtain ⟨-, -, -, hab, hbc, -⟩ := mem_princessRosesHelperMoves.mp hq
    exact ⟨hab, hbc⟩
  · rintro ⟨a, b, c⟩ ⟨hab, hbc⟩
    dsimp only at hab hbc
    -- Changing the start of the helper game gives the helper game started there.
    change ValueThree a b c ↔ (∀ m < 3, ¬ Equiv (princessRosesHelper (a, b, c)) (nimHeap m)) ∧
      ∀ q ∈ princessRosesHelperMoves (a, b, c), ¬ ValueThree q.1 q.2.1 q.2.2
    constructor
    · intro hV
      refine ⟨fun m hm hm' => ?_,
        fun ⟨a', b', c'⟩ hq => not_valueThree_of_mem_moves hab hbc hq hV⟩
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
      · rw [princessRosesHelper_equiv_nimHeap_zero_iff a b c hab hbc, Nat.even_iff, Nat.even_iff,
          Nat.even_iff] at hm'
        exact not_allEven_of_valueThree hV hm'
      · exact not_valueOne_of_valueThree hab hbc hV hm'
      · exact not_valueTwo_of_valueThree hab hbc hV hm'
    · rintro ⟨h012, hnone⟩
      by_contra hV
      obtain ⟨a', b', c', hq, hV'⟩ := exists_valueThree_mem_moves hab hbc (h012 0 (by decide))
        (h012 1 (by decide)) (h012 2 (by decide)) hV
      exact hnone (a', b', c') hq hV'

-- On `U`, `ValueThree` says what Theorem 13 lists for the value three, with `Odd` and `Even`
-- written as residues modulo 2 and the six triples of case (a) listed.
private theorem valueThree_iff_rhs_of_mem_U {x y z : ℕ} (hxy : x ≤ y)
    (hU : z < x + y ∧ y ≤ 2 * x + 1) :
    ValueThree x y z ↔
      ((x = 1 ∧ y = 2 ∧ z = 2) ∨ (x = 2 ∧ y = 2 ∧ z = 3) ∨ (x = 5 ∧ y = 6 ∧ z = 6) ∨
          (x = 6 ∧ y = 6 ∧ z = 7) ∨ (x = 3 ∧ y = 4 ∧ z = 5) ∨ (x = 5 ∧ y = 5 ∧ z = 8)) ∨
        (y = x ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4) ∨
        (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
        (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1 ∧ x ≠ 5) ∨
        ((y + z - x) % 8 = 0 ∧ x = y ∧ x % 2 = 1 ∧ x + 5 < z) ∨
        ((y + z - x) % 8 = 6 ∧ ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧
          ((x + 4 < z ∧ y ≤ x + 1) ∨ (x + 2 < z ∧ z = x + y - 2))) ∨
        ((y + z - x) % 4 = 3 ∧ x + 2 < z ∧
          ¬ ((y + z - x) % 8 = 7 ∧ x + 4 < z ∧ y ≤ x + 2) ∧
          ¬ ((y + z - x) % 8 = 7 ∧ y ≤ 2 * x ∧ x + y - z ≤ 3)) := by
  have hsub : x ≤ y + z := Nat.le_add_right_of_le hxy
  constructor
  · intro h
    unfold ValueThree ValueThreeU at h
    rcases h with ⟨-, -, h | h | h | h | h | h | h | h | h | h | h | h | h |
        ⟨hs, hz, h₃ | h₃, h₄ | h₄⟩⟩ | ⟨h, h', -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr h)))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨by omega, h.2⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, .inl h.2.2⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, .inr ⟨h.2.2.1,
        by omega⟩⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, h.2, by omega, by omega⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, hz, by omega, by omega⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, hz, by omega, by omega⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, hz, by omega, by omega⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, hz, by omega, by omega⟩)))))
    all_goals exfalso; omega
  · rintro ((h | h | h | h | h | h) | h | h | h | h | ⟨hs, hA, h | h⟩ | ⟨hs, hz, h₇, h₇'⟩)
    · exact valueThree_a₁ ⟨hU.1, hU.2, h⟩
    · exact valueThree_a₂ ⟨hU.1, hU.2, h⟩
    · exact valueThree_a₃ ⟨hU.1, hU.2, h⟩
    · exact valueThree_a₄ ⟨hU.1, hU.2, h⟩
    · exact valueThree_a₅ ⟨hU.1, hU.2, h⟩
    · exact valueThree_a₆ ⟨hU.1, hU.2, h⟩
    · exact valueThree_b ⟨hU.1, hU.2, h⟩
    · exact valueThree_c ⟨hU.1, hU.2, h⟩
    · exact valueThree_d ⟨hU.1, hU.2, h⟩
    · exact valueThree_e ⟨hU.1, hU.2, by omega, h.2⟩
    · exact valueThree_f₁ ⟨hU.1, hU.2, by omega, by omega, h⟩
    · exact valueThree_f₂ ⟨hU.1, hU.2, by omega, by omega, h.1, by omega⟩
    · rcases (by omega : (y + z - x) % 8 = 3 ∨ (y + z - x) % 8 = 7) with hs' | hs'
      · exact valueThree_g₃ ⟨hU.1, hU.2, by omega, hz⟩
      · exact valueThree_g₇ ⟨hU.1, hU.2, by omega, hz, by omega, by omega⟩

/-- **P&R Helper positions of Sprague–Grundy value 3 on region U.** For natural numbers
$x \le y \le z$ with $z < x + y$ and $y \le 2x + 1$ (the region $U$), write $s = y + z - x$. The
P&R Helper game started at $[x, y, z]$ is equivalent to the Nim heap of size $3$ (that is, has
Sprague–Grundy value $3$) if and only if one of the following holds:
(a) $(x, y, z)$ is one of $(1, 2, 2)$, $(2, 2, 3)$, $(5, 6, 6)$, $(6, 6, 7)$, $(3, 4, 5)$,
$(5, 5, 8)$;
(b) $y = x$, $z = x + 1$, $x \equiv 0 \pmod 4$ and $x \notin \{0, 4\}$;
(c) $y = x + 1$, $z = x + 1$, $x \equiv 3 \pmod 4$ and $x \notin \{3, 7\}$;
(d) $y = x + 1$, $z = x + 2$, $x \equiv 1 \pmod 4$ and $x \notin \{1, 5\}$;
(e) $s \equiv 0 \pmod 8$, $y = x$, $x$ is odd and $z > x + 5$;
(f) $s \equiv 6 \pmod 8$, $x$, $y$, $z$ are not all even, and either $z > x + 4$ and
$y \le x + 1$, or $z > x + 2$ and $z = x + y - 2$;
(g) $s \equiv 3 \pmod 4$, $z > x + 2$, it is not the case that $s \equiv 7 \pmod 8$,
$z > x + 4$ and $y \le x + 2$, and it is not the case that $s \equiv 7 \pmod 8$, $y \le 2x$
and $x + y - z \le 3$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 13 (`integers-2026-G4-thm-13`), value `3` on `U`. -/
public theorem princessRosesHelper_equiv_nimHeap_three_iff_of_mem_U (x y z : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hU : z < x + y ∧ y ≤ 2 * x + 1) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 3) ↔
      (x, y, z) ∈ [(1, 2, 2), (2, 2, 3), (5, 6, 6), (6, 6, 7), (3, 4, 5), (5, 5, 8)] ∨
        (y = x ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0 ∧ x ≠ 4) ∨
        (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 3 ∧ x ≠ 3 ∧ x ≠ 7) ∨
        (y = x + 1 ∧ z = x + 2 ∧ x % 4 = 1 ∧ x ≠ 1 ∧ x ≠ 5) ∨
        ((y + z - x) % 8 = 0 ∧ x = y ∧ Odd x ∧ x + 5 < z) ∨
        ((y + z - x) % 8 = 6 ∧ ¬ (Even x ∧ Even y ∧ Even z) ∧
          ((x + 4 < z ∧ y ≤ x + 1) ∨ (x + 2 < z ∧ z = x + y - 2))) ∨
        ((y + z - x) % 4 = 3 ∧ x + 2 < z ∧
          ¬ ((y + z - x) % 8 = 7 ∧ x + 4 < z ∧ y ≤ x + 2) ∧
          ¬ ((y + z - x) % 8 = 7 ∧ y ≤ 2 * x ∧ x + y - z ≤ 3)) := by
  rw [princessRosesHelper_equiv_nimHeap_three_iff_valueThree hxy hyz,
    valueThree_iff_rhs_of_mem_U hxy hU]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Nat.odd_iff, Nat.even_iff]

-- For `x ≤ y ≤ z` with `z < x + y` and `y > 2x + 1` (the region `R`), `[x, y, z]` has value three
-- exactly when `y + z - x ≡ 3 (mod 4)` (Theorem 13, fourth bullet). It is public for the
-- statements of Theorem 13 about the other values and about the region `R`.
public theorem princessRosesHelper_equiv_nimHeap_three_iff_of_mem_R (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hR : z < x + y ∧ 2 * x + 1 < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 3) ↔ (y + z - x) % 4 = 3 := by
  rw [princessRosesHelper_equiv_nimHeap_three_iff_valueThree hxy hyz]
  constructor
  · rintro (⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> omega
  · exact fun h => valueThree_R ⟨hR.1, hR.2, by omega⟩

-- For `x ≤ y ≤ z` with `z ≥ x + y` and `y ≤ 2x` (the region `L`), `[x, y, z]` has value three
-- exactly when `y + 2z - 2x ≡ 1 (mod 4)` (Theorem 13, fourth bullet). It is public for the
-- statements of Theorem 13 about the other values and about the region `L`.
public theorem princessRosesHelper_equiv_nimHeap_three_iff_of_mem_L (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hL : x + y ≤ z ∧ y ≤ 2 * x) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 3) ↔ (y + 2 * z - 2 * x) % 4 = 1 := by
  rw [princessRosesHelper_equiv_nimHeap_three_iff_valueThree hxy hyz]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩) <;> omega
  · exact fun h => valueThree_L ⟨hL.1, hL.2, by omega⟩

-- For `x ≤ y ≤ z` with `z ≥ x + y` and `y > 2x` (the region `D`), `[x, y, z]` has value three
-- exactly when it has parity `[E, O, E]` (Theorem 13, fourth bullet). It is public for the
-- statements of Theorem 13 about the other values and about the region `D`.
public theorem princessRosesHelper_equiv_nimHeap_three_iff_of_mem_D (x y z : ℕ) (hxy : x ≤ y)
    (hyz : y ≤ z) (hD : x + y ≤ z ∧ 2 * x < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 3) ↔ Even x ∧ Odd y ∧ Even z := by
  rw [princessRosesHelper_equiv_nimHeap_three_iff_valueThree hxy hyz, Nat.even_iff, Nat.odd_iff,
    Nat.even_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩)
    all_goals first | exact h | omega
  · exact fun h => valueThree_D ⟨hD.1, hD.2, h⟩

end MetaMathlibExt
