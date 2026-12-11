/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.LinearCombination

/-!
# Zeros of primitive Dirichlet `L`-functions outside the critical strip

Let `χ` be a primitive Dirichlet character modulo `q` with `NeZero q`. Every zero `s` of
`DirichletCharacter.LFunction χ` with `s.re ≤ 0` is the cast of an integer in the set
`{-2 * (n + 1) | n : ℕ}` if `q = 1`, `{-2 * n - 1 | n : ℕ}` if `q ≠ 1` and `χ` is odd, and
`{-2 * n | n : ℕ}` otherwise; and every zero satisfies `s.re < 1`. Hence a zero that is not the
cast of an integer in that set satisfies `0 < s.re` and `s.re < 1`.

The integer set is written out as the `trivialZeros χ` of
`WantedExt/NumberTheory/RiemannHypothesisWanted.lean` defines it, since this library does not
import that one.

## Main results

* `MetaMathlibExt.mem_image_intCast_of_LFunction_eq_zero_of_re_nonpos`
* `MetaMathlibExt.re_lt_one_of_LFunction_eq_zero`
* `MetaMathlibExt.re_pos_and_re_lt_one_of_LFunction_eq_zero`
-/

@[expose] public section

namespace MetaMathlibExt

open scoped Classical in
/-- **Zeros of a primitive Dirichlet `L`-function with `re s ≤ 0`.** Let `χ` be a primitive
Dirichlet character modulo `q` with `NeZero q`, and let `s : ℂ` satisfy
`DirichletCharacter.LFunction χ s = 0` and `s.re ≤ 0`. Then `s` is the cast of an integer in
`{-2 * (n + 1) | n : ℕ}` if `q = 1`, in `{-2 * n - 1 | n : ℕ}` if `q ≠ 1` and `χ` is odd, and in
`{-2 * n | n : ℕ}` otherwise.

Proved from Mathlib's `DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos` and the zeros of
the archimedean Gamma factor, `DirichletCharacter.gammaFactor_eq_zero_iff_of_even` and
`DirichletCharacter.gammaFactor_eq_zero_iff_of_odd`. -/
theorem mem_image_intCast_of_LFunction_eq_zero_of_re_nonpos {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {s : ℂ} (hs : χ.LFunction s = 0)
    (hre : s.re ≤ 0) :
    s ∈ (Int.cast : ℤ → ℂ) ''
      (if q = 1 then {-2 * (n + 1) | (n : ℕ)} else
        if χ.Odd then {-2 * n - 1 | (n : ℕ)} else {-2 * n | (n : ℕ)}) := by
  obtain ⟨hγ, hq⟩ := (DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hχ hre).mp hs
  rcases χ.even_or_odd with hev | hodd
  · obtain ⟨n, rfl⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_even hev).mp hγ
    split_ifs with h1 h2
    · have hn : n ≠ 0 := by
        rintro rfl
        rcases hq with h | h
        · exact h h1
        · exact h (by simp)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨-2 * ((m : ℤ) + 1), ⟨m, rfl⟩, ?_⟩
      push_cast
      ring
    · exact absurd hev h2.not_even
    · refine ⟨-2 * (n : ℤ), ⟨n, rfl⟩, ?_⟩
      push_cast
      ring
  · obtain ⟨n, hn⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_odd hodd).mp hγ
    split_ifs with h1
    · subst h1
      exact absurd (show χ.Even from map_one χ) hodd.not_even
    · refine ⟨-2 * (n : ℤ) - 1, ⟨n, rfl⟩, ?_⟩
      push_cast
      linear_combination -hn

/-- **Zeros of a primitive Dirichlet `L`-function have real part less than one.** Let `χ` be a
primitive Dirichlet character modulo `q` with `NeZero q`. If
`DirichletCharacter.LFunction χ s = 0`, then `s.re < 1`.

Proved from Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re` and, for the trivial
character modulo `1`, `riemannZeta_ne_zero_of_one_le_re`. -/
theorem re_lt_one_of_LFunction_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : χ.LFunction s = 0) : s.re < 1 := by
  refine not_le.mp fun h => ?_
  by_cases hχ1 : χ = 1
  · have hq : q = 1 := by
      have h' := hχ
      rw [DirichletCharacter.IsPrimitive, hχ1, DirichletCharacter.conductor_one] at h'
      exact h'.symm
    subst hq
    rw [DirichletCharacter.LFunction_modOne_eq] at hs
    exact riemannZeta_ne_zero_of_one_le_re h hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ1) h hs

open scoped Classical in
/-- **Zeros of a primitive Dirichlet `L`-function off the integer set above lie in the strip
`0 < re s < 1`.** Let `χ` be a primitive Dirichlet character modulo `q` with
`NeZero q`, and let `s : ℂ` satisfy `DirichletCharacter.LFunction χ s = 0`. If `s` is not the cast
of an integer in `{-2 * (n + 1) | n : ℕ}` when `q = 1`, in `{-2 * n - 1 | n : ℕ}` when `q ≠ 1` and
`χ` is odd, and in `{-2 * n | n : ℕ}` otherwise, then `0 < s.re` and `s.re < 1`. -/
theorem re_pos_and_re_lt_one_of_LFunction_eq_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {s : ℂ} (hs : χ.LFunction s = 0)
    (hs_nontrivial : s ∉ (Int.cast : ℤ → ℂ) ''
      (if q = 1 then {-2 * (n + 1) | (n : ℕ)} else
        if χ.Odd then {-2 * n - 1 | (n : ℕ)} else {-2 * n | (n : ℕ)})) :
    0 < s.re ∧ s.re < 1 :=
  ⟨not_le.mp fun hre =>
      hs_nontrivial (mem_image_intCast_of_LFunction_eq_zero_of_re_nonpos hχ hs hre),
    re_lt_one_of_LFunction_eq_zero hχ hs⟩

end MetaMathlibExt
