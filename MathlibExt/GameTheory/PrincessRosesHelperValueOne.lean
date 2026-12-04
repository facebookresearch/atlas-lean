/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessRosesHelper
import MathlibExt.GameTheory.SpragueGrundyValues

/-!
# P&R Helper positions of Sprague–Grundy value one

Let `x ≤ y ≤ z` be natural numbers. Theorem 13 of Friedman's paper lists the positions `[x, y, z]`
of P&R Helper that have Sprague–Grundy value one, that is, are equivalent to the Nim heap `*1`.
On the regions `U ∪ R`, where `z < x + y`, these are `[1, 1, 1]`, the positions `[x, x, x]` with
`x ≡ 3 (mod 4)`, `[x, x, x + 1]` with `x ≡ 1 (mod 4)` and `x ≠ 1`, `[x, x + 1, x + 1]` with
`x ≡ 0 (mod 4)` and `x ≠ 0`, and those with `y + z - x ≡ 1 (mod 4)` and `z > x + 1`. On the
regions `L ∪ D`, where `z ≥ x + y`, they are the positions with `x` and `y` even and `z` odd.

A position has value one exactly when it does not have value zero and none of its options has
value one (`equiv_nimHeap_iff_mem_of_forall_mem_iff`), and the sorted triples of value zero are
the all-even ones (`princessRosesHelper_equiv_nimHeap_zero_iff`). The proof checks three facts
about the set `V` of sorted triples listed above: no triple in `V` is all even, no legal move leads
from a triple in `V` to a triple in `V`, and from every sorted triple that is neither in `V` nor all
even some legal move leads into `V`. That move is chosen by the parities of `x`, `y` and `z` on
`L ∪ D`, and by `y + z - x` modulo 4 on `U ∪ R`, with other moves when `y = x` or `z ≤ x + 2`.

## Main results

* `MetaMathlibExt.princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add`: for `x ≤ y ≤ z` with
  `z < x + y`, the positions of P&R Helper equivalent to `*1`.
* `MetaMathlibExt.princessRosesHelper_equiv_nimHeap_one_iff_of_add_le`: for `x ≤ y ≤ z` with
  `x + y ≤ z`, the position `[x, y, z]` is equivalent to `*1` exactly when `x` and `y` are even
  and `z` is odd.

A position in one region can have options in another, so the mex rule for the other values in
Theorem 13 involves the triples of value one in every region.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 3.2, Theorem 13 (second bullet, p. 11).
  <https://math.colgate.edu/~integers/aag4/aag4.pdf>
-/

namespace MetaMathlibExt

open SpragueGrundy

-- The sorted triples of Sprague–Grundy value one in Theorem 13: the first disjunct covers the
-- regions `U ∪ R` (`z < x + y`), the second the regions `L ∪ D` (`x + y ≤ z`).
private def ValueOne (x y z : ℕ) : Prop :=
  (z < x + y ∧ ((x = 1 ∧ y = 1 ∧ z = 1) ∨ (y = x ∧ z = x ∧ x % 4 = 3) ∨
      (y = x ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1) ∨ (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0) ∨
      ((y + z - x) % 4 = 1 ∧ x + 1 < z))) ∨
    (x + y ≤ z ∧ x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1)

private theorem valueOne_one_one_one : ValueOne 1 1 1 :=
  .inl ⟨by decide, .inl ⟨rfl, rfl, rfl⟩⟩

private theorem valueOne_of_eq_of_eq {x y z : ℕ} (hUR : z < x + y) (hy : y = x) (hz : z = x)
    (hx : x % 4 = 3) : ValueOne x y z :=
  .inl ⟨hUR, .inr (.inl ⟨hy, hz, hx⟩)⟩

private theorem valueOne_of_eq_of_eq_add_one {x y z : ℕ} (hUR : z < x + y) (hy : y = x)
    (hz : z = x + 1) (hx : x % 4 = 1) (hx₁ : x ≠ 1) : ValueOne x y z :=
  .inl ⟨hUR, .inr (.inr (.inl ⟨hy, hz, hx, hx₁⟩))⟩

private theorem valueOne_of_eq_add_one_of_eq_add_one {x y z : ℕ} (hUR : z < x + y)
    (hy : y = x + 1) (hz : z = x + 1) (hx : x % 4 = 0) (hx₀ : x ≠ 0) : ValueOne x y z :=
  .inl ⟨hUR, .inr (.inr (.inr (.inl ⟨hy, hz, hx, hx₀⟩)))⟩

private theorem valueOne_of_lt_add {x y z : ℕ} (hUR : z < x + y) (hs : (y + z - x) % 4 = 1)
    (hz : x + 1 < z) : ValueOne x y z :=
  .inl ⟨hUR, .inr (.inr (.inr (.inr ⟨hs, hz⟩)))⟩

private theorem valueOne_of_add_le {x y z : ℕ} (hLD : x + y ≤ z) (hx : x % 2 = 0)
    (hy : y % 2 = 0) (hz : z % 2 = 1) : ValueOne x y z :=
  .inr ⟨hLD, hx, hy, hz⟩

-- The seven options of a sorted triple, in the order of `princessRosesHelperMoveList`, each under
-- the condition of `mem_princessRosesHelperMoves_of_le` that makes it legal.
section moves

variable {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
include hxy hyz

private theorem sub_one_sub_one_sub_one_mem (hx : 0 < x) :
    (x - 1, y - 1, z - 1) ∈ princessRosesHelperMoves (x, y, z) :=
  (mem_princessRosesHelperMoves_of_le hxy hyz).mpr (.inl ⟨hx, rfl⟩)

private theorem sub_one_mem (hx : 0 < x) : (x - 1, y, z) ∈ princessRosesHelperMoves (x, y, z) :=
  (mem_princessRosesHelperMoves_of_le hxy hyz).mpr (.inr (.inl ⟨hx, rfl⟩))

private theorem sub_one_sub_two_sub_one_mem (hx : 0 < x) (hxy' : x < y) :
    (x - 1, y - 2, z - 1) ∈ princessRosesHelperMoves (x, y, z) :=
  (mem_princessRosesHelperMoves_of_le hxy hyz).mpr (.inr (.inr (.inl ⟨hx, hxy', rfl⟩)))

private theorem sub_one_sub_one_sub_two_mem (hx : 0 < x) (hyz' : y < z) :
    (x - 1, y - 1, z - 2) ∈ princessRosesHelperMoves (x, y, z) :=
  (mem_princessRosesHelperMoves_of_le hxy hyz).mpr (.inr (.inr (.inr (.inl ⟨hx, hyz', rfl⟩))))

private theorem sub_zero_sub_one_sub_zero_mem (hxy' : x < y) :
    (x, y - 1, z) ∈ princessRosesHelperMoves (x, y, z) :=
  (mem_princessRosesHelperMoves_of_le hxy hyz).mpr
    (.inr (.inr (.inr (.inr (.inl ⟨hxy', rfl⟩)))))

private theorem sub_zero_sub_one_sub_one_mem (hxy' : x < y) :
    (x, y - 1, z - 1) ∈ princessRosesHelperMoves (x, y, z) :=
  (mem_princessRosesHelperMoves_of_le hxy hyz).mpr
    (.inr (.inr (.inr (.inr (.inr (.inl ⟨hxy', rfl⟩))))))

private theorem sub_zero_sub_zero_sub_one_mem (hyz' : y < z) :
    (x, y, z - 1) ∈ princessRosesHelperMoves (x, y, z) :=
  (mem_princessRosesHelperMoves_of_le hxy hyz).mpr
    (.inr (.inr (.inr (.inr (.inr (.inr ⟨hyz', rfl⟩))))))

end moves

-- No legal move leads from a triple of value one to another one.
private theorem not_valueOne_of_mem_moves {x y z x' y' z' : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hm : (x', y', z') ∈ princessRosesHelperMoves (x, y, z)) (h : ValueOne x y z) :
    ¬ ValueOne x' y' z' := by
  have hm' := (mem_princessRosesHelperMoves_of_le hxy hyz).mp hm
  simp only [Prod.mk.injEq] at hm'
  unfold ValueOne at h ⊢
  omega

-- From a sorted position in `L ∪ D` that is neither all even nor `[E, E, O]`, the move whose three
-- amounts have the parities of `x`, `y` and `z + 1` stays in `L ∪ D` and reaches parity
-- `[E, E, O]`.
private theorem exists_valueOne_mem_moves_of_add_le {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hLD : x + y ≤ z) (hE : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0))
    (hV : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1)) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueOne x' y' z' := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · exact (hE ⟨hx, hy, hz⟩).elim
  · exact (hV ⟨hx, hy, hz⟩).elim
  · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem hxy hyz (by omega),
      valueOne_of_add_le (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨_, _, _, sub_zero_sub_one_sub_zero_mem hxy hyz (by omega),
      valueOne_of_add_le (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem hxy hyz (by omega) (by omega),
      valueOne_of_add_le (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨_, _, _, sub_one_mem hxy hyz (by omega),
      valueOne_of_add_le (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem hxy hyz (by omega),
      valueOne_of_add_le (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨_, _, _, sub_one_sub_one_sub_two_mem hxy hyz (by omega) (by omega),
      valueOne_of_add_le (by omega) (by omega) (by omega) (by omega)⟩

-- On `U ∪ R`, the move is chosen by `y + z - x` modulo 4, with other moves when `y = x` or
-- `z ≤ x + 2`.
private theorem exists_valueOne_mem_moves_of_lt_add {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hUR : z < x + y) (hE : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0)) (hV : ¬ ValueOne x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueOne x' y' z' := by
  have hx : 0 < x := by omega
  rcases (by omega : (y + z - x) % 4 = 0 ∨ (y + z - x) % 4 = 1 ∨ (y + z - x) % 4 = 2 ∨
      (y + z - x) % 4 = 3) with hs | hs | hs | hs
  · -- `y + z - x ≡ 0`: the move `(1, 0, 0)` raises it to `1`.
    exact ⟨_, _, _, sub_one_mem hxy hyz hx,
      valueOne_of_lt_add (by omega) (by omega) (by omega)⟩
  · -- `y + z - x ≡ 1` with `z ≤ x + 1`: the triples `[x, x, x]`, `[x, x, x + 1]` and
    -- `[x, x + 1, x + 1]`.
    have hz : z ≤ x + 1 := by
      by_contra hz
      exact hV (valueOne_of_lt_add hUR hs (by omega))
    rcases (by omega : (y = x ∧ z = x) ∨ (y = x ∧ z = x + 1) ∨ (y = x + 1 ∧ z = x + 1)) with
      ⟨hy, hz'⟩ | ⟨hy, hz'⟩ | ⟨hy, hz'⟩
    · have hx₁ : x ≠ 1 := by
        rintro rfl
        exact hV (by subst hy hz'; exact valueOne_one_one_one)
      exact ⟨_, _, _, sub_one_mem hxy hyz hx,
        valueOne_of_eq_add_one_of_eq_add_one (by omega) (by omega) (by omega) (by omega)
          (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_one_sub_two_mem hxy hyz hx (by omega),
        valueOne_of_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem hxy hyz (by omega),
        valueOne_of_eq_of_eq (by omega) (by omega) (by omega) (by omega)⟩
  · -- `y + z - x ≡ 2`: the move `(1, 1, 1)` lowers it to `1`.
    have hz : x + 1 < z := by
      by_contra hz
      apply hV
      rcases (by omega : (y = x ∧ z = x + 1) ∨ (y = x + 1 ∧ z = x + 1)) with ⟨hy, hz'⟩ | ⟨hy, hz'⟩
      · exact valueOne_of_eq_of_eq_add_one hUR hy hz' (by omega) (by omega)
      · exact valueOne_of_eq_add_one_of_eq_add_one hUR hy hz' (by omega) (by omega)
    exact ⟨_, _, _, sub_one_sub_one_sub_one_mem hxy hyz hx,
      valueOne_of_lt_add (by omega) (by omega) (by omega)⟩
  · -- `y + z - x ≡ 3`: if `x < y` and `z > x + 2`, the move `(0, 1, 1)` lowers it to `1`.
    by_cases h₁ : x < y ∧ x + 2 < z
    · exact ⟨_, _, _, sub_zero_sub_one_sub_one_mem hxy hyz h₁.1,
        valueOne_of_lt_add (by omega) (by omega) (by omega)⟩
    by_cases h₂ : x = 1 ∧ y = 2 ∧ z = 2
    · obtain ⟨rfl, rfl, rfl⟩ := h₂
      exact ⟨1, 1, 1, by decide, valueOne_one_one_one⟩
    by_cases hy : y = x
    · have hz : x + 1 ≤ z := by
        by_contra hz
        exact hV (valueOne_of_eq_of_eq hUR hy (by omega) (by omega))
      by_cases hz₁ : z = x + 1
      · by_cases hx₂ : x = 2
        · subst hx₂ hy hz₁
          exact ⟨1, 1, 1, by decide, valueOne_one_one_one⟩
        · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem hxy hyz hx,
            valueOne_of_eq_of_eq_add_one (by omega) (by omega) (by omega) (by omega) (by omega)⟩
      by_cases hz₂ : z = x + 2
      · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem hxy hyz (by omega),
          valueOne_of_eq_of_eq_add_one (by omega) (by omega) (by omega) (by omega) (by omega)⟩
      · exact ⟨_, _, _, sub_one_sub_one_sub_two_mem hxy hyz hx (by omega),
          valueOne_of_lt_add (by omega) (by omega) (by omega)⟩
    rcases (by omega : (y = x + 1 ∧ z = x + 1) ∨ (y = x + 1 ∧ z = x + 2) ∨
        (y = x + 2 ∧ z = x + 2)) with ⟨hy', hz'⟩ | ⟨hy', hz'⟩ | ⟨hy', hz'⟩
    · exact ⟨_, _, _, sub_one_sub_one_sub_one_mem hxy hyz hx,
        valueOne_of_eq_add_one_of_eq_add_one (by omega) (by omega) (by omega) (by omega)
          (by omega)⟩
    · exact ⟨_, _, _, sub_zero_sub_zero_sub_one_mem hxy hyz (by omega),
        valueOne_of_eq_add_one_of_eq_add_one (by omega) (by omega) (by omega) (by omega)
          (by omega)⟩
    · exact ⟨_, _, _, sub_one_sub_two_sub_one_mem hxy hyz hx (by omega),
        valueOne_of_lt_add (by omega) (by omega) (by omega)⟩

-- From a sorted triple that is neither all even nor of value one, a legal move reaches value one.
private theorem exists_valueOne_mem_moves {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hE : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0)) (hV : ¬ ValueOne x y z) :
    ∃ x' y' z', (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ∧ ValueOne x' y' z' := by
  rcases Nat.lt_or_ge z (x + y) with hUR | hLD
  · exact exists_valueOne_mem_moves_of_lt_add hxy hyz hUR hE hV
  · exact exists_valueOne_mem_moves_of_add_le hxy hyz hLD hE
      fun h => hV (valueOne_of_add_le hLD h.1 h.2.1 h.2.2)

-- The sorted triples of value one are those that are not all even and have no option of value one.
private theorem princessRosesHelper_equiv_nimHeap_one_iff_valueOne {x y z : ℕ} (hxy : x ≤ y)
    (hyz : y ≤ z) : Equiv (princessRosesHelper (x, y, z)) (nimHeap 1) ↔ ValueOne x y z := by
  refine equiv_nimHeap_iff_mem_of_forall_mem_iff (princessRosesHelper (x, y, z)) 1
    {p | p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2} {p | ValueOne p.1 p.2.1 p.2.2} ?_ ?_
    (p := (x, y, z)) ⟨hxy, hyz⟩
  · rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ hq
    obtain ⟨-, -, -, hab, hbc, -⟩ := mem_princessRosesHelperMoves.mp hq
    exact ⟨hab, hbc⟩
  · rintro ⟨a, b, c⟩ ⟨hab, hbc⟩
    dsimp only at hab hbc
    -- Changing the start of the helper game gives the helper game started there.
    change ValueOne a b c ↔ (∀ m < 1, ¬ Equiv (princessRosesHelper (a, b, c)) (nimHeap m)) ∧
      ∀ q ∈ princessRosesHelperMoves (a, b, c), ¬ ValueOne q.1 q.2.1 q.2.2
    have hzero : (∀ m < 1, ¬ Equiv (princessRosesHelper (a, b, c)) (nimHeap m)) ↔
        ¬ (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0) := by
      simp only [Nat.lt_one_iff, forall_eq, ← Nat.even_iff]
      exact not_congr (princessRosesHelper_equiv_nimHeap_zero_iff a b c hab hbc)
    rw [hzero]
    constructor
    · intro hV
      refine ⟨fun hE => ?_, fun ⟨a', b', c'⟩ hq => not_valueOne_of_mem_moves hab hbc hq hV⟩
      unfold ValueOne at hV
      omega
    · rintro ⟨hE, hnone⟩
      by_contra hV
      obtain ⟨a', b', c', hq, hV'⟩ := exists_valueOne_mem_moves hab hbc hE hV
      exact hnone (a', b', c') hq hV'

/-- **P&R Helper positions of Sprague–Grundy value 1 on regions U and R.** For natural numbers
$x \le y \le z$ with $z < x + y$ (the union of the regions $U$ and $R$), the P&R Helper game
started at $[x, y, z]$ is equivalent to the Nim heap of size $1$ (that is, has Sprague–Grundy
value $1$) if and only if one of the following holds: $(x, y, z) = (1, 1, 1)$; or $y = x$,
$z = x$ and $x \equiv 3 \pmod 4$; or $y = x$, $z = x + 1$, $x \equiv 1 \pmod 4$ and $x \ne 1$;
or $y = x + 1$, $z = x + 1$, $x \equiv 0 \pmod 4$ and $x \ne 0$; or $y + z - x \equiv 1 \pmod 4$
and $z > x + 1$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 13 (`integers-2026-G4-thm-13`), value `1` on
`U ∪ R`. -/
public theorem princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add (x y z : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hUR : z < x + y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 1) ↔
      (x, y, z) = (1, 1, 1) ∨
        (y = x ∧ z = x ∧ x % 4 = 3) ∨
        (y = x ∧ z = x + 1 ∧ x % 4 = 1 ∧ x ≠ 1) ∨
        (y = x + 1 ∧ z = x + 1 ∧ x % 4 = 0 ∧ x ≠ 0) ∨
        ((y + z - x) % 4 = 1 ∧ x + 1 < z) := by
  rw [princessRosesHelper_equiv_nimHeap_one_iff_valueOne hxy hyz, ValueOne, Prod.mk.injEq,
    Prod.mk.injEq]
  constructor
  · rintro (⟨-, h⟩ | ⟨hLD, -⟩)
    · exact h
    · omega
  · exact fun h => .inl ⟨hUR, h⟩

/-- **P&R Helper positions of Sprague–Grundy value 1 on regions L and D.** For natural numbers
$x \le y \le z$ with $z \ge x + y$ (the union of the regions $L$ and $D$), the P&R Helper game
started at $[x, y, z]$ is equivalent to the Nim heap of size $1$ (that is, has Sprague–Grundy
value $1$) if and only if $x$ and $y$ are even and $z$ is odd.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 13 (`integers-2026-G4-thm-13`), value `1` on `L ∪ D`
(second bullet, p. 11). -/
public theorem princessRosesHelper_equiv_nimHeap_one_iff_of_add_le (x y z : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hLD : x + y ≤ z) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap 1) ↔ Even x ∧ Even y ∧ Odd z := by
  rw [princessRosesHelper_equiv_nimHeap_one_iff_valueOne hxy hyz, ValueOne, Nat.even_iff,
    Nat.even_iff, Nat.odd_iff]
  constructor
  · rintro (⟨hUR, -⟩ | ⟨-, h⟩)
    · omega
    · exact h
  · exact fun h => .inr ⟨hLD, h⟩

end MetaMathlibExt
