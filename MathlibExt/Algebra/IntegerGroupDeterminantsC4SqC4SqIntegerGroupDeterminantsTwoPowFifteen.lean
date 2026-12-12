/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqBasicMembers
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses
import Mathlib.RingTheory.Int.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer group determinants of `C₄ × C₄` with odd part divisible by a prime `5 mod 8`

For every integer `m` and positive prime `p ≡ 5 (mod 8)`, an explicit coefficient table
realizes `2 ^ 15 * p * (2 * m + 1)`. Fermat's sum of two squares theorem supplies a
representation of `2 * p` by squares of integers congruent to `1` modulo `4`.
After orienting their parity, the four circulant factors evaluate the table's determinant.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants
for C_4^2*, INTEGERS 24 (2024), Article A30 (arXiv:2211.01597), Lemma 22.
-/

namespace MetaMathlibExt

open Matrix

private theorem odd_square_form (x : ℤ) (hx : x % 2 = 1) :
    ∃ t : ℤ, (4 * t + 1) ^ 2 = x ^ 2 := by
  by_cases h : x % 4 = 1
  · refine ⟨x / 4, ?_⟩
    have he : 4 * (x / 4) + 1 = x := by omega
    rw [he]
  · refine ⟨(-x) / 4, ?_⟩
    have he : 4 * ((-x) / 4) + 1 = -x := by omega
    rw [he, neg_sq]

private theorem prime_representation (p : ℤ) (hp : 0 < p ∧ Prime p ∧ p % 8 = 5) :
    ∃ t s : ℤ, (4 * t + 1) ^ 2 + (4 * s + 1) ^ 2 = 2 * p ∧ (t + s) % 2 = 1 := by
  have hpabs : (p.natAbs : ℤ) = p := by
    rw [Int.natCast_natAbs, abs_of_pos hp.1]
  let : Fact p.natAbs.Prime := ⟨Int.prime_iff_natAbs_prime.mp hp.2.1⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p.natAbs) (by omega)
  have hcast : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by
    rw [← hpabs]
    exact_mod_cast hab
  have hpar : ((a : ℤ) % 2 + (b : ℤ) % 2) % 2 = 1 := by
    rw [← Int.sq_emod_two (a : ℤ), ← Int.sq_emod_two (b : ℤ), ← Int.add_emod, hcast]
    omega
  obtain ⟨t, ht⟩ := odd_square_form ((a : ℤ) + (b : ℤ)) (by omega)
  obtain ⟨s, hs⟩ := odd_square_form ((a : ℤ) - (b : ℤ)) (by omega)
  have hnorm : (4 * t + 1) ^ 2 + (4 * s + 1) ^ 2 = 2 * p := by
    rw [ht, hs]
    nlinarith only [hcast]
  have he : p = 8 * (t ^ 2 + s ^ 2) + 4 * (t + s) + 1 := by
    nlinarith only [hnorm]
  exact ⟨t, s, hnorm, by omega⟩

private def coefficients (m k l : ℤ) (i : Fin 4 × Fin 4) : ℤ :=
  ![![k + 2, l + 1, m - k, m - l], ![k + 1, l, m - k, m - l],
    ![k + 1, l, m - k, m - l], ![k, l, m - k - 1, m - l]] i.1 i.2

private theorem coefficients_det (m k l : ℤ) :
    (circulant (coefficients m k l)).det =
      2 ^ 14 * (2 * m + 1) * ((8 * k + 5 - 4 * m) ^ 2 + (8 * l + 1 - 4 * m) ^ 2) := by
  let f (j r : Fin 4) : ℂ :=
    ∑ s : Fin 4, Complex.I ^ (j.val * s.val) * (coefficients m k l (r, s) : ℂ)
  have hf (j : Fin 4) : f j = ![f j 0, f j 1, f j 2, f j 3] := by
    funext r
    fin_cases r <;> rfl
  have h0 : circulantDetFour (f 0) = 128 * (2 * (m : ℂ) + 1) := by
    rw [hf 0, circulantDetFour_eq]
    norm_num [f, coefficients, Fin.sum_univ_four]
    ring
  have h2 : circulantDetFour (f 2) = 16 := by
    rw [hf 2, circulantDetFour_eq]
    norm_num [f, coefficients, Fin.sum_univ_four]
    ring
  have h1 : circulantDetFour (f 1) =
      (-2 + 2 * Complex.I) *
        ((8 * (k : ℂ) + 5 - 4 * m) + Complex.I * (8 * l + 1 - 4 * m)) := by
    rw [hf 1, circulantDetFour_eq]
    norm_num [f, coefficients, Fin.sum_univ_four]
    ring_nf
    norm_num
    ring
  have h3 : circulantDetFour (f 3) =
      (-2 - 2 * Complex.I) *
        ((8 * (k : ℂ) + 5 - 4 * m) - Complex.I * (8 * l + 1 - 4 * m)) := by
    rw [hf 3, circulantDetFour_eq]
    norm_num [f, coefficients, Fin.sum_univ_four]
    ring_nf
    norm_num
    ring
  apply Int.cast_injective (α := ℂ)
  change Int.castRingHom ℂ (circulant (coefficients m k l)).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_circulant,
    c4Sq_groupDet_eq_prod_circulantDetFour]
  change (∏ j : Fin 4, circulantDetFour (f j)) = _
  rw [Fin.prod_univ_four, h0, h1, h2, h3]
  push_cast
  ring_nf
  norm_num
  ring

@[expose] public section

/-- **Integer group determinants of $C_4^2$ of the form $2^{15} p (2m + 1)$.** Let $P$ be
the set of positive primes $p \equiv 5 \pmod 8$. For every integer $m$ and every $p \in P$, the
integer $2^{15} p (2m + 1)$ lies in the set $S(C_4^2)$ of integer group determinants of
$C_4^2 = \mathbb{Z}/4 \times \mathbb{Z}/4$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 22 (`integers-2024-A30-lem-22`). -/
public theorem c4Sq_integerGroupDeterminants_two_pow_fifteen (m p : ℤ)
    (hp : p ∈ primesFiveModEight) :
    2 ^ 15 * p * (2 * m + 1) ∈ integerGroupDeterminants (Fin 4 × Fin 4)
    := by
  obtain ⟨t, s, hnorm, hpar⟩ := prime_representation p hp
  obtain ⟨t, s, hnorm, ht, hs⟩ :
      ∃ t s : ℤ, (4 * t + 1) ^ 2 + (4 * s + 1) ^ 2 = 2 * p ∧
        (m + t) % 2 = 1 ∧ (m + s) % 2 = 0 := by
    by_cases h : (m + s) % 2 = 0
    · exact ⟨t, s, hnorm, by omega, h⟩
    · exact ⟨s, t, by simpa only [add_comm] using hnorm, by omega, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, t = 2 * k + 1 - m := ⟨(m + t) / 2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℤ, s = 2 * l - m := ⟨(m + s) / 2, by omega⟩
  have he : (8 * k + 5 - 4 * m) ^ 2 + (8 * l + 1 - 4 * m) ^ 2 = 2 * p := by
    convert hnorm using 1
    ring
  refine ⟨coefficients m k l, ?_⟩
  change (circulant (coefficients m k l)).det = _
  rw [coefficients_det, he]
  ring

end

end MetaMathlibExt
