/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessRosesHelperValueSixSeven
import MathlibExt.GameTheory.SpragueGrundyValues

/-!
# Sprague–Grundy values of P&R Helper on region D

Let `x ≤ y ≤ z` be natural numbers with `z ≥ x + y` and `y > 2x` (the region `D`). Theorem 13 of
Friedman's paper gives the Sprague–Grundy value of the P&R Helper position `[x, y, z]` by the
parities of `x`, `y`, `z`: zero for `[E, E, E]`, one for `[E, E, O]`, two for `[E, O, O]`, three
for `[E, O, E]`, four for `[O, E, O]`, five for `[O, E, E]`, six for `[O, O, E]` and seven for
`[O, O, O]`.

The modules for the values zero to seven prove each of these criteria on `D`. Each triple has one
of the eight parity patterns, and a position equivalent to one Nim heap is equivalent to no other
(`equiv_nimHeap_iff_eq_of_equiv_nimHeap`), so each triple of `D` has the value that its parity
pattern gives, and no other.

## Main results

* `MetaMathlibExt.princessRosesHelper_equiv_nimHeap_iff_of_mem_D`: for `x ≤ y ≤ z` in `D` and
  every `n`, the position `[x, y, z]` of P&R Helper is equivalent to `*n` exactly when Theorem 13
  gives it the value `n`.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 3.2, Theorem 13 (pp. 11–13).
  <https://math.colgate.edu/~integers/aag4/aag4.pdf>
-/

namespace MetaMathlibExt

open SpragueGrundy

/-- **Sprague–Grundy values of P&R Helper on region D.** Let $x \le y \le z$ be natural numbers
with $z \ge x + y$ and $y > 2x$ (the region $D$). For every natural number $n$, the P&R Helper
game started at $[x, y, z]$ is equivalent to the Nim heap of size $n$ (that is, has
Sprague–Grundy value $n$) if and only if $n$ is the number assigned to the parities of
$(x, y, z)$ as follows: $0$ to (even, even, even), $1$ to (even, even, odd), $2$ to
(even, odd, odd), $3$ to (even, odd, even), $4$ to (odd, even, odd), $5$ to (odd, even, even),
$6$ to (odd, odd, even) and $7$ to (odd, odd, odd).

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 13 (`integers-2026-G4-thm-13`), region `D`. -/
public theorem princessRosesHelper_equiv_nimHeap_iff_of_mem_D (x y z n : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hD : x + y ≤ z ∧ 2 * x < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap n) ↔
      (n = 0 ∧ Even x ∧ Even y ∧ Even z) ∨
        (n = 1 ∧ Even x ∧ Even y ∧ Odd z) ∨
        (n = 2 ∧ Even x ∧ Odd y ∧ Odd z) ∨
        (n = 3 ∧ Even x ∧ Odd y ∧ Even z) ∨
        (n = 4 ∧ Odd x ∧ Even y ∧ Odd z) ∨
        (n = 5 ∧ Odd x ∧ Even y ∧ Even z) ∨
        (n = 6 ∧ Odd x ∧ Odd y ∧ Even z) ∨
        (n = 7 ∧ Odd x ∧ Odd y ∧ Odd z) := by
  have h0 := princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz
  have h1 := princessRosesHelper_equiv_nimHeap_one_iff_of_add_le x y z hxy hyz hD.1
  have h2 := princessRosesHelper_equiv_nimHeap_two_iff_of_mem_D x y z hxy hyz hD
  have h3 := princessRosesHelper_equiv_nimHeap_three_iff_of_mem_D x y z hxy hyz hD
  have h4 := princessRosesHelper_equiv_nimHeap_four_iff_of_mem_D x y z hxy hyz hD
  have h5 := princessRosesHelper_equiv_nimHeap_five_iff_of_mem_D x y z hxy hyz hD
  have h6 := princessRosesHelper_equiv_nimHeap_six_iff_of_mem_D x y z hxy hyz hD
  have h7 := princessRosesHelper_equiv_nimHeap_seven_iff_of_mem_D x y z hxy hyz hD
  constructor
  · intro h
    -- The parity pattern of the triple meets one of the eight criteria, and a position
    -- equivalent to that Nim heap is equivalent to no other, so `n` is the value of that
    -- criterion.
    have eq_of {m : ℕ} (hm : Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) : n = m :=
      (equiv_nimHeap_iff_eq_of_equiv_nimHeap hm n).1 h
    rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy <;>
      rcases Nat.even_or_odd z with hz | hz
    · exact .inl ⟨eq_of (h0.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩
    · exact .inr (.inl ⟨eq_of (h1.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩)
    · exact .inr (.inr (.inr (.inl ⟨eq_of (h3.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩)))
    · exact .inr (.inr (.inl ⟨eq_of (h2.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨eq_of (h5.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩)))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨eq_of (h4.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨eq_of (h6.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨eq_of (h7.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩))))))
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩)
    · exact h0.2 h
    · exact h1.2 h
    · exact h2.2 h
    · exact h3.2 h
    · exact h4.2 h
    · exact h5.2 h
    · exact h6.2 h
    · exact h7.2 h

end MetaMathlibExt
