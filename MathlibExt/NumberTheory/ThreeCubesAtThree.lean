/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The three-cube obstruction at three

Integer cubes reduce to zero or either sign of one modulo nine. Conversely any admissible
residue can be written with one summand congruent to a signed unit cube modulo nine. To lift
that summand, expand $(1+3u)^3=1+9(u+3u^2+3u^3)$ and lift the inner polynomial one digit at
a time. Solving every congruence does not assert a solution over the integers.

## References

* A. V. Sutherland, *Sums of three cubes*, Number Theory Web Seminar, 7 May 2020, slide 8,
  <https://math.mit.edu/~drew/NTW2020.pdf>.
* A. R. Booker, *Cracking the problem with 33*, §2, p. 2,
  [arXiv:1903.04284v2](https://arxiv.org/abs/1903.04284v2).
-/

namespace MathlibExt.NumberTheory

private lemma cube_residues (x : ℤ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have H : x % 9 ≡ x [ZMOD 9] := by simp [Int.ModEq]
  have he := (H.pow 3).eq
  rw [← he]; have h₁ := Int.emod_nonneg x (by decide : (9 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 9)
  interval_cases x % 9 <;> decide

/-- **Three signed cubes avoid two classes.** A sum of three integer cubes is never congruent
to $4$ or $5$ modulo $9$.

Source: A. V. Sutherland, *Sums of three cubes*, slide 8, 7 May 2020,
<https://math.mit.edu/~drew/NTW2020.pdf>. -/
public theorem three_cubes_mod_nine (x y z : ℤ) :
    (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  have := cube_residues x; have := cube_residues y; have := cube_residues z; omega

private def inner (u : ℤ) := u + 3 * u ^ 2 + 3 * u ^ 3

private lemma lift_inner (e : ℕ) (t : ℤ) : ∃ u h : ℤ, t = inner u + 3 ^ e * h := by
  induction e with
  | zero => exact ⟨0, t, by simp [inner]⟩
  | succ e ih =>
    obtain ⟨u, h, H⟩ := ih
    let v := (3 : ℤ) ^ e * h
    refine ⟨u + v, -h * (2 * u + v + 3 * u ^ 2 + 3 * u * v + v ^ 2), ?_⟩
    rw [H, pow_succ]; dsimp [inner, v]; ring

private lemma choose_sign (n : ℤ) (h4 : n % 9 ≠ 4) (h5 : n % 9 ≠ 5) :
    ∃ s t y z : ℤ, s ^ 3 = s ∧ n = s * (1 + 9 * t) + y ^ 3 + z ^ 3 := by
  have h₁ := Int.emod_nonneg n (by decide : (9 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 9)
  have H := Int.emod_add_mul_ediv n 9
  let t := n / 9
  interval_cases h : n % 9
  · exact ⟨1, t, -1, 0, rfl, by dsimp [t]; linarith only [H]⟩
  · exact ⟨1, t, 0, 0, rfl, by dsimp [t]; linarith only [H]⟩
  · exact ⟨1, t, 1, 0, rfl, by dsimp [t]; linarith only [H]⟩
  · exact ⟨1, t, 1, 1, rfl, by dsimp [t]; linarith only [H]⟩
  · contradiction
  · contradiction
  · exact ⟨-1, -t - 1, -1, -1, rfl, by dsimp [t]; linarith only [H]⟩
  · exact ⟨-1, -t - 1, -1, 0, rfl, by dsimp [t]; linarith only [H]⟩
  · exact ⟨-1, -t - 1, 0, 0, rfl, by dsimp [t]; linarith only [H]⟩

/-- **Three cubes modulo powers of three.** The congruence $x^3+y^3+z^3\equiv n\pmod{3^e}$
has an integer solution for every $e\ge0$ exactly when $n\not\equiv\pm4\pmod9$.

Source: A. V. Sutherland, *Sums of three cubes*, slide 8,
<https://math.mit.edu/~drew/NTW2020.pdf>, for the modulo-nine obstruction; the equivalence at all powers of three is derived here; it is not a criterion for an integer equality. -/
public theorem three_cubes_three_power_iff (n : ℤ) :
    (∀ e : ℕ, ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 ≡ n [ZMOD 3 ^ e]) ↔ n % 9 ≠ 4 ∧ n % 9 ≠ 5 := by
  constructor
  · intro h; obtain ⟨x, y, z, H⟩ := h 2
    have he : (x ^ 3 + y ^ 3 + z ^ 3) % 9 = n % 9 := H
    rw [← he]; exact three_cubes_mod_nine ..
  · rintro ⟨h4, h5⟩ e; obtain ⟨s, t, y, z, hs, hn⟩ := choose_sign n h4 h5
    obtain ⟨u, h, hu⟩ := lift_inner e t
    refine ⟨s * (1 + 3 * u), y, z, Int.modEq_iff_dvd.mpr ⟨9 * s * h, ?_⟩⟩
    rw [hn, hu, mul_pow, hs]; unfold inner; ring

end MathlibExt.NumberTheory
