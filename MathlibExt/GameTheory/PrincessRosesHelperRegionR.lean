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
# Sprague–Grundy values of P&R Helper on region R

Let `x ≤ y ≤ z` be natural numbers with `z < x + y` and `y > 2x + 1` (the region `R`), and write
`s = y + z - x`. Theorem 13 of Friedman's paper gives the Sprague–Grundy value of the P&R Helper
position `[x, y, z]`: zero if `x`, `y`, `z` are all even, one if `s ≡ 1 (mod 4)`, two if `x` is
even and `y` and `z` are odd, three if `s ≡ 3 (mod 4)`, four if `x` is odd and `s ≡ 0 (mod 4)`,
and five if `x` is odd and `s ≡ 2 (mod 4)`.

The modules for the values zero to five prove each of these criteria on `R`; the criterion for
the value one on `U ∪ R` reduces on `R` to `s ≡ 1 (mod 4)`, since its other cases have
`y ≤ x + 1` and `R` has `z ≥ y > x + 1`. Every triple of `R` meets one of the criteria: `s ≡ 1`
and `s ≡ 3 (mod 4)` give the values one and three; for `s ≡ 0` or `≡ 2 (mod 4)`, odd `x` gives
four or five, and even `x` makes `y` and `z` of the same parity, which gives zero or two. A
position equivalent to one Nim heap is equivalent to no other
(`equiv_nimHeap_iff_eq_of_equiv_nimHeap`), so each triple of `R` has the value that its criterion
gives, and no other.

## Main results

* `MetaMathlibExt.princessRosesHelper_equiv_nimHeap_iff_of_mem_R`: for `x ≤ y ≤ z` in `R` and
  every `n`, the position `[x, y, z]` of P&R Helper is equivalent to `*n` exactly when Theorem 13
  gives it the value `n`.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 3.2, Theorem 13 (pp. 11–13).
  <https://math.colgate.edu/~integers/aag4/aag4.pdf>
-/

namespace MetaMathlibExt

open SpragueGrundy

/-- **Sprague–Grundy values of P&R Helper on region R.** Let $x \le y \le z$ be natural numbers
with $z < x + y$ and $y > 2x + 1$ (the region $R$), and write $s = y + z - x$. For every natural
number $n$, the P&R Helper game started at $[x, y, z]$ is equivalent to the Nim heap of size $n$
(that is, has Sprague–Grundy value $n$) if and only if one of the following holds: $n = 0$ and
$x$, $y$, $z$ are all even; $n = 1$ and $s \equiv 1 \pmod 4$; $n = 2$, $x$ is even and $y$, $z$
are odd; $n = 3$ and $s \equiv 3 \pmod 4$; $n = 4$, $x$ is odd and $s \equiv 0 \pmod 4$;
$n = 5$, $x$ is odd and $s \equiv 2 \pmod 4$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 13 (`integers-2026-G4-thm-13`), region `R`. -/
public theorem princessRosesHelper_equiv_nimHeap_iff_of_mem_R (x y z n : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hR : z < x + y ∧ 2 * x + 1 < y) :
    Equiv (princessRosesHelper (x, y, z)) (nimHeap n) ↔
      (n = 0 ∧ Even x ∧ Even y ∧ Even z) ∨
        (n = 1 ∧ (y + z - x) % 4 = 1) ∨
        (n = 2 ∧ Even x ∧ Odd y ∧ Odd z) ∨
        (n = 3 ∧ (y + z - x) % 4 = 3) ∨
        (n = 4 ∧ Odd x ∧ (y + z - x) % 4 = 0) ∨
        (n = 5 ∧ Odd x ∧ (y + z - x) % 4 = 2) := by
  have h0 := princessRosesHelper_equiv_nimHeap_zero_iff x y z hxy hyz
  -- The other cases of the value-one criterion on `U ∪ R` have `y ≤ x + 1`, and `R` has
  -- `z ≥ y > x + 1`.
  have h1 : Equiv (princessRosesHelper (x, y, z)) (nimHeap 1) ↔ (y + z - x) % 4 = 1 := by
    rw [princessRosesHelper_equiv_nimHeap_one_iff_of_lt_add x y z hxy hyz hR.1, Prod.mk.injEq,
      Prod.mk.injEq]
    constructor
    · rintro (h | h | h | h | ⟨h, -⟩) <;> omega
    · exact fun h => .inr (.inr (.inr (.inr ⟨h, by omega⟩)))
  have h2 := princessRosesHelper_equiv_nimHeap_two_iff_of_mem_R x y z hxy hyz hR
  have h3 := princessRosesHelper_equiv_nimHeap_three_iff_of_mem_R x y z hxy hyz hR
  have h4 := princessRosesHelper_equiv_nimHeap_four_iff_of_mem_R x y z hxy hyz hR
  have h5 := princessRosesHelper_equiv_nimHeap_five_iff_of_mem_R x y z hxy hyz hR
  constructor
  · intro h
    -- The triple meets one of the six criteria, and a position equivalent to that Nim heap is
    -- equivalent to no other, so `n` is the value of that criterion.
    have eq_of {m : ℕ} (hm : Equiv (princessRosesHelper (x, y, z)) (nimHeap m)) : n = m :=
      (equiv_nimHeap_iff_eq_of_equiv_nimHeap hm n).1 h
    rcases (by omega : (y + z - x) % 4 = 1 ∨ (y + z - x) % 4 = 3 ∨
        (y + z - x) % 4 = 0 ∨ (y + z - x) % 4 = 2) with hs | hs | hs
    · exact .inr (.inl ⟨eq_of (h1.2 hs), hs⟩)
    · exact .inr (.inr (.inr (.inl ⟨eq_of (h3.2 hs), hs⟩)))
    · rcases Nat.even_or_odd x with hx | hx
      · -- With `x` and `y + z - x` even, `y` and `z` have the same parity.
        have hx' := Nat.even_iff.mp hx
        rcases Nat.even_or_odd y with hy | hy
        · have hz : Even z := Nat.even_iff.mpr (by have := Nat.even_iff.mp hy; omega)
          exact .inl ⟨eq_of (h0.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩
        · have hz : Odd z := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hy; omega)
          exact .inr (.inr (.inl ⟨eq_of (h2.2 ⟨hx, hy, hz⟩), hx, hy, hz⟩))
      · rcases hs with hs | hs
        · exact .inr (.inr (.inr (.inr (.inl ⟨eq_of (h4.2 ⟨hx, hs⟩), hx, hs⟩))))
        · exact .inr (.inr (.inr (.inr (.inr ⟨eq_of (h5.2 ⟨hx, hs⟩), hx, hs⟩))))
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact h0.2 h
    · exact h1.2 h
    · exact h2.2 h
    · exact h3.2 h
    · exact h4.2 h
    · exact h5.2 h

end MetaMathlibExt
