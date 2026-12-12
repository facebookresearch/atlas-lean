/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mordell's residue classes for the Erdős–Straus equation

The residues outside the six possible exceptions are covered by a small collection of
identities modulo 2, 3, 4, 5, 7, 8, and 20. Divisible inputs inherit solutions by scaling.
For the nonzero classes we give positive polynomial denominators. This is only a sufficient
condition; membership in the list does not assert failure of the equation.

## References

* C. Elsholtz and T. Tao, *Counting the number of solutions to the Erdős–Straus equation
  on unit fractions*, [arXiv:1107.1010v6](https://arxiv.org/abs/1107.1010v6), p. 8 preceding
  Proposition 1.9, and §10, p. 38 (polynomial constructions).
* M. A. López, *A Complete Congruence System for the Erdos-Straus Conjecture*,
  [arXiv:2404.01508v3](https://arxiv.org/abs/2404.01508v3), §1, p. 2 (Mordell's six classes).
-/

namespace MathlibExt.NumberTheory

private def solved (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

private lemma of_identity {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : 4 * x * y * z = n * (y * z + x * z + x * y)) : solved n := by
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  field_simp
  exact_mod_cast (by nlinarith only [he] : 4 * x * y * z = n * ((y + x) * z + x * y))

private lemma scale {d n : ℕ} (h : solved d) (hd : d ∣ n) (hn : 0 < n) : solved n := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := h
  have hk : 0 < k := by by_contra! H; simp [Nat.eq_zero_of_le_zero H] at hn
  refine ⟨k * x, k * y, k * z, by positivity, by positivity, by positivity, ?_⟩
  push_cast
  rw [← div_div, he]
  ring

private lemma covered {n m r : ℕ} (_hm : 0 < m) (h : n % m = r) : n = m * (n / m) + r := by
  rw [← h, Nat.div_add_mod]

private lemma class_3_2 (t : ℕ) : solved (3 * t + 2) := by
  apply of_identity (x := 3 * t + 2) (y := t + 1)
    (z := (3 * t + 2) * (t + 1)) <;> first | positivity | ring

private lemma class_4_3 (t : ℕ) : solved (4 * t + 3) := by
  apply of_identity (x := t + 1) (y := 2 * (4 * t + 3) * (t + 1))
    (z := 2 * (4 * t + 3) * (t + 1)) <;> first | positivity | ring

private lemma class_7_3 (t : ℕ) : solved (7 * t + 3) := by
  apply of_identity (x := 2 * (7 * t + 3)) (y := 2 * t + 1)
    (z := 2 * (7 * t + 3) * (2 * t + 1)) <;> first | positivity | ring

private lemma class_7_5 (t : ℕ) : solved (7 * t + 5) := by
  apply of_identity (x := 2 * (7 * t + 5)) (y := 2 * t + 2)
    (z := (7 * t + 5) * (t + 1)) <;> first | positivity | ring

private lemma class_7_6 (t : ℕ) : solved (7 * t + 6) := by
  apply of_identity (x := 2 * (7 * t + 6)) (y := 2 * t + 2)
    (z := (7 * t + 6) * (2 * t + 2)) <;> first | positivity | ring

private lemma class_8_5 (t : ℕ) : solved (8 * t + 5) := by
  apply of_identity (x := 2 * (3 * t + 2) * (8 * t + 5)) (y := 2 * (t + 1))
    (z := 2 * (3 * t + 2) * (t + 1)) <;> first | positivity | ring

private lemma class_20_13 (t : ℕ) : solved (20 * t + 13) := by
  apply of_identity (x := 5 * (3 * t + 2) * (20 * t + 13)) (y := 5 * (t + 1))
    (z := 5 * (3 * t + 2) * (t + 1)) <;> first | positivity | ring

private lemma class_20_17 (t : ℕ) : solved (20 * t + 17) := by
  apply of_identity (x := 5 * (7 * t + 6) * (20 * t + 17)) (y := 5 * (t + 1))
    (z := 5 * (7 * t + 6) * (t + 1)) <;> first | positivity | ring

/-- **Mordell's sufficient condition modulo 840.** For $n\ge2$ outside the residue classes
$1,121,169,289,361,529$ modulo $840$, $4/n$ is a sum of three unit fractions with positive
integer denominators. The denominators are not required to be distinct.

Source: C. Elsholtz and T. Tao, p. 8 before Proposition 1.9,
[arXiv:1107.1010v6](https://arxiv.org/abs/1107.1010v6); M. A. López, §1, p. 2,
[arXiv:2404.01508v3](https://arxiv.org/abs/2404.01508v3), reporting Mordell's list; the extension to
composite $n$ and non-primitive classes, by scaling, is derived here. -/
public theorem erdosStraus_of_mod_840 (n : ℕ) (hn : 2 ≤ n)
    (hex : n % 840 ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  change solved n
  let r : Fin 840 := ⟨n % 840, Nat.mod_lt _ (by decide)⟩
  have table : ∀ j : Fin 840, j.val ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ) →
        j.val % 2 = 0 ∨ j.val % 3 = 0 ∨ j.val % 5 = 0 ∨
        j.val % 7 = 0 ∨ j.val % 3 = 2 ∨ j.val % 4 = 3 ∨
        j.val % 7 = 3 ∨ j.val % 7 = 5 ∨ j.val % 7 = 6 ∨
        j.val % 8 = 5 ∨ j.val % 20 = 13 ∨ j.val % 20 = 17 := by decide +kernel
  have cases := table r hex
  dsimp only [r] at cases
  simp only [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 840),
    Nat.mod_mod_of_dvd n (by decide : 3 ∣ 840),
    Nat.mod_mod_of_dvd n (by decide : 4 ∣ 840),
    Nat.mod_mod_of_dvd n (by decide : 5 ∣ 840),
    Nat.mod_mod_of_dvd n (by decide : 7 ∣ 840),
    Nat.mod_mod_of_dvd n (by decide : 8 ∣ 840),
    Nat.mod_mod_of_dvd n (by decide : 20 ∣ 840)] at cases
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h
  · apply scale (d := 2) _ (Nat.dvd_of_mod_eq_zero h) (by omega)
    exact of_identity (x := 1) (y := 2) (z := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · apply scale (d := 3) _ (Nat.dvd_of_mod_eq_zero h) (by omega)
    exact of_identity (x := 1) (y := 6) (z := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · apply scale (d := 5) _ (Nat.dvd_of_mod_eq_zero h) (by omega)
    exact of_identity (x := 2) (y := 4) (z := 20) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · apply scale (d := 7) _ (Nat.dvd_of_mod_eq_zero h) (by omega)
    exact of_identity (x := 2) (y := 28) (z := 28) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact (covered (by decide) h) ▸ class_3_2 (n / 3)
  · exact (covered (by decide) h) ▸ class_4_3 (n / 4)
  · exact (covered (by decide) h) ▸ class_7_3 (n / 7)
  · exact (covered (by decide) h) ▸ class_7_5 (n / 7)
  · exact (covered (by decide) h) ▸ class_7_6 (n / 7)
  · exact (covered (by decide) h) ▸ class_8_5 (n / 8)
  · exact (covered (by decide) h) ▸ class_20_13 (n / 20)
  · exact (covered (by decide) h) ▸ class_20_17 (n / 20)

end MathlibExt.NumberTheory
