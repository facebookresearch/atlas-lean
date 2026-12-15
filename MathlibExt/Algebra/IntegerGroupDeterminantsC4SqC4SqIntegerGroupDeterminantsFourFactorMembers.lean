/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqBasicMembers
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring


/-!
# Four-factor integer group determinants of `C₄ × C₄`

Explicit coefficient tables realize the four products in Lemma 21, using normalized
representations of the three positive prime factors as sums of two squares.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 21 (arXiv:2211.01597).
-/

namespace MetaMathlibExt

open Matrix

private theorem normalize_square (a r : ℤ) (hr : 0 < r ∧ r < 8) (h : a % 8 = r ∨ a % 8 = 8 - r) :
    ∃ u : ℤ, (8 * u + r) ^ 2 = a ^ 2 := by
  rcases h with h | h
  · refine ⟨a / 8, ?_⟩
    congr 1
    omega
  · refine ⟨(-a) / 8, ?_⟩
    have heq : 8 * ((-a) / 8) + r = -a := by omega
    rw [heq, neg_sq]

private theorem normalize_coordinates (a b r : ℤ) (hr : r = 1 ∨ r = 3)
    (h : (a ^ 2 + b ^ 2) % 16 = (r ^ 2 + 4) % 16) :
    ∃ u v : ℤ, (8 * u + r) ^ 2 + (8 * v + 2) ^ 2 = a ^ 2 + b ^ 2 := by
  have finite : ∀ x y : ZMod 16, x ^ 2 + y ^ 2 = (r : ZMod 16) ^ 2 + 4 →
      (((x.val % 8 : ℕ) : ℤ) = r ∨ ((x.val % 8 : ℕ) : ℤ) = 8 - r) ∧
        (y.val % 8 = 2 ∨ y.val % 8 = 6) ∨
      (((y.val % 8 : ℕ) : ℤ) = r ∨ ((y.val % 8 : ℕ) : ℤ) = 8 - r) ∧
        (x.val % 8 = 2 ∨ x.val % 8 = 6) := by
    rcases hr with rfl | rfl <;> decide
  have cast_eq : (a : ZMod 16) ^ 2 + (b : ZMod 16) ^ 2 = (r : ZMod 16) ^ 2 + 4 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 16).mpr h
  have val_eq (x : ℤ) : (((x : ZMod 16).val % 8 : ℕ) : ℤ) = x % 8 := by
    have := ZMod.val_intCast (n := 16) x
    omega
  have hres := finite a b cast_eq
  rcases hres with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have ha' : a % 8 = r ∨ a % 8 = 8 - r := by simpa only [val_eq] using ha
    have hb' : b % 8 = 2 ∨ b % 8 = 8 - 2 := by
      have := val_eq b
      omega
    obtain ⟨u, hu⟩ := normalize_square a r (by rcases hr with rfl | rfl <;> norm_num) ha'
    obtain ⟨v, hv⟩ := normalize_square b 2 (by norm_num) hb'
    exact ⟨u, v, by rw [hu, hv]⟩
  · have hb' : b % 8 = r ∨ b % 8 = 8 - r := by simpa only [val_eq] using hb
    have ha' : a % 8 = 2 ∨ a % 8 = 8 - 2 := by
      have := val_eq a
      omega
    obtain ⟨u, hu⟩ := normalize_square b r (by rcases hr with rfl | rfl <;> norm_num) hb'
    obtain ⟨v, hv⟩ := normalize_square a 2 (by norm_num) ha'
    exact ⟨u, v, by rw [hu, hv, add_comm]⟩

private theorem prime_four_factor_coordinates (p r : ℤ) (hp : p ∈ primesFiveModEight)
    (hr : r = 1 ∨ r = 3) (hpr : p % 16 = (r ^ 2 + 4) % 16) :
    ∃ u v : ℤ, (8 * u + r) ^ 2 + (8 * v + 2) ^ 2 = p := by
  have habs : (p.natAbs : ℤ) = p := by
    rw [Int.natCast_natAbs, abs_of_pos hp.1]
  have : Fact p.natAbs.Prime := ⟨Int.prime_iff_natAbs_prime.mp hp.2.1⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p.natAbs) (by
    have := hp.2.2
    omega)
  have hab' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by
    rw [← habs]
    exact_mod_cast hab
  obtain ⟨u, v, huv⟩ := normalize_coordinates a b r hr (by rw [hab']; exact hpr)
  exact ⟨u, v, huv.trans hab'⟩


private def fourFactorCoefficients (t : Fin 4) (k u v w x y z : ℤ)
    (p : Fin 4 × Fin 4) : ℤ :=
  k + ![![![1, 0, 1, 1], ![1, 1, 1, 1], ![2, 1, 0, 1], ![1, 0, 0, 1]],
    ![![1, 1, 1, 0], ![1, 1, 1, 1], ![1, 1, 1, 1], ![0, 1, 1, 0]],
    ![![1, 1, 1, 0], ![1, 1, 0, 0], ![1, 0, -1, 0], ![0, 0, 0, 0]],
    ![![1, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]] t p.1 p.2 +
    ![u, -v, -u, v] p.1 + ![w, -x, -w, x] p.2 + ![y, -z, -y, z] (p.1 + p.2)

private def fourFactorFourier (t : Fin 4) (k u v w x y z : ℤ)
    (j r : Fin 4) : ℂ :=
  ∑ s : Fin 4, Complex.I ^ (j.val * s.val) *
    (fourFactorCoefficients t k u v w x y z (r, s) : ℂ)

private theorem four_factor_transform_0 (t : Fin 4) (k u v w x y z : ℤ) :
    let f := fourFactorFourier t k u v w x y z
    f 0 = ![4 * (k : ℂ) + 4 * u + 3,
      4 * (k : ℂ) - 4 * v + ![4, 4, 2, 2] t,
      4 * (k : ℂ) - 4 * u + ![4, 4, 0, 0] t,
      4 * (k : ℂ) + 4 * v + ![2, 2, 0, 0] t] := by
  dsimp only
  funext r
  fin_cases t <;> fin_cases r <;> norm_num [fourFactorFourier, fourFactorCoefficients,
    Fin.sum_univ_four] <;> ring

private theorem four_factor_transform_1 (t : Fin 4) (k u v w x y z : ℤ) :
    let f := fourFactorFourier t k u v w x y z
    let W : ℂ := 2 * (w : ℂ) - 2 * (x : ℂ) * Complex.I
    let Y : ℂ := 2 * (y : ℂ) - 2 * (z : ℂ) * Complex.I
    let b : Fin 4 → ℂ := ![![-Complex.I, 0, 2, 1 - Complex.I],
      ![Complex.I, 0, 0, -1 + Complex.I], ![Complex.I, 1 + Complex.I, 2, 0],
      ![-Complex.I, -1 - Complex.I, 0, 0]] t
    f 1 = ![W + Y + b 0, W - Complex.I * Y + b 1,
      W - Y + b 2, W + Complex.I * Y + b 3] := by
  dsimp only
  funext r
  fin_cases t <;> fin_cases r <;> norm_num [fourFactorFourier, fourFactorCoefficients,
    Fin.sum_univ_four] <;> ring_nf <;> norm_num <;> ring

private theorem four_factor_transform_2 (t : Fin 4) (k u v w x y z : ℤ) :
    let f := fourFactorFourier t k u v w x y z
    f 2 = ![1, 0, 0, 0] := by
  dsimp only
  funext r
  fin_cases t <;> fin_cases r <;> norm_num [fourFactorFourier, fourFactorCoefficients,
    Fin.sum_univ_four] <;> ring

private theorem four_factor_witness (t : Fin 4) (k u v w x y z : ℤ) :
    (16 * k + ![13, 13, 5, 5] t) *
      ((8 * u + ![-1, -1, 3, 3] t) ^ 2 + (8 * v - 2) ^ 2) *
      ((8 * w + ![3, -1, 3, -1] t) ^ 2 + (8 * x + ![2, -2, -2, 2] t) ^ 2) *
      ((8 * y + ![-3, 1, -3, 1] t) ^ 2 + (8 * z + ![2, -2, -2, 2] t) ^ 2) ∈
        integerGroupDeterminants (Fin 4 × Fin 4) := by
  let f := fourFactorFourier t k u v w x y z
  let P : ℂ := 8 * (w : ℂ) + ![3, -1, 3, -1] t -
    (8 * (x : ℂ) + ![2, -2, -2, 2] t) * Complex.I
  let Q : ℂ := 8 * (y : ℂ) + ![-3, 1, -3, 1] t -
    (8 * (z : ℂ) + ![2, -2, -2, 2] t) * Complex.I
  have h0 : circulantDetFour (f 0) =
      (16 * (k : ℂ) + ![13, 13, 5, 5] t) *
        ((8 * (u : ℂ) + ![-1, -1, 3, 3] t) ^ 2 + (8 * (v : ℂ) - 2) ^ 2) := by
    dsimp only [f]
    rw [four_factor_transform_0, circulantDetFour_eq]
    fin_cases t <;> norm_num <;> ring
  have h1 : circulantDetFour (f 1) = -P * Q := by
    dsimp only [f]
    rw [four_factor_transform_1]
    rw [circulantDetFour_eq]
    fin_cases t <;> norm_num [P, Q]
    all_goals ring_nf
    all_goals norm_num; ring
  have h2 : circulantDetFour (f 2) = 1 := by
    dsimp only [f]
    rw [four_factor_transform_2, circulantDetFour_eq]
    norm_num
  have h3 : f 3 = fun r => star (f 1 r) := by
    funext r
    norm_num [f, fourFactorFourier, Fin.sum_univ_four]
  have h3det : circulantDetFour (f 3) = star (circulantDetFour (f 1)) := by
    rw [h3, circulantDetFour, circulantDetFour]
    change (circulant (fun r => (starRingEnd ℂ) (f 1 r))).det =
      (starRingEnd ℂ) (circulant (f 1)).det
    rw [← Matrix.map_circulant]
    simpa only [RingHom.mapMatrix_apply] using
      (RingHom.map_det (starRingEnd ℂ) (circulant (f 1))).symm
  have hP : P * star P =
      (8 * (w : ℂ) + ![3, -1, 3, -1] t) ^ 2 +
        (8 * (x : ℂ) + ![2, -2, -2, 2] t) ^ 2 := by
    fin_cases t <;> norm_num [P]
    all_goals ring_nf
    all_goals norm_num; ring
  have hQ : Q * star Q =
      (8 * (y : ℂ) + ![-3, 1, -3, 1] t) ^ 2 +
        (8 * (z : ℂ) + ![2, -2, -2, 2] t) ^ 2 := by
    fin_cases t <;> norm_num [Q]
    all_goals ring_nf
    all_goals norm_num; ring
  refine ⟨fourFactorCoefficients t k u v w x y z, ?_⟩
  apply Int.cast_injective (α := ℂ)
  change Int.castRingHom ℂ (circulant (fourFactorCoefficients t k u v w x y z)).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_circulant,
    c4Sq_groupDet_eq_prod_circulantDetFour]
  change (∏ j : Fin 4, circulantDetFour (f j)) = _
  rw [Fin.prod_univ_four, h0, h1, h2, h3det, h1]
  simp only [star_mul, star_neg, mul_one]
  calc
    _ = ((16 * (k : ℂ) + ![13, 13, 5, 5] t) *
        ((8 * (u : ℂ) + ![-1, -1, 3, 3] t) ^ 2 + (8 * (v : ℂ) - 2) ^ 2)) *
        (P * star P) * (Q * star Q) := by ring
    _ = _ := by
      rw [hP, hQ]
      fin_cases t <;> norm_num

@[expose] public section

/-- **Four-factor integer group determinants of $C_4^2$.** Let
$P$ be the set of positive primes $p \equiv 5 \pmod 8$, and let $k, l, m, n$ be integers such
that $16l - 3$, $16l + 5$, $16m - 3$, $16m + 5$, $16n - 3$ and $16n + 5$ all lie in $P$. Then
the four integers $(16k - 3)(16l + 5)(16m - 3)(16n - 3)$,
$(16k - 3)(16l + 5)(16m + 5)(16n + 5)$, $(16k + 5)(16l - 3)(16m - 3)(16n - 3)$ and
$(16k + 5)(16l - 3)(16m + 5)(16n + 5)$ all lie in the set $S(C_4^2)$ of integer group
determinants of $C_4^2 = \mathbb{Z}/4 \times \mathbb{Z}/4$.

All six membership hypotheses are assumed for each of the four conclusions, as in the paper's
shared hypothesis list.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 21 (`integers-2024-A30-lem-21`). -/
public theorem c4Sq_integerGroupDeterminants_four_factor_members (k l m n : ℤ)
    (hl₃ : 16 * l - 3 ∈ primesFiveModEight) (hl₅ : 16 * l + 5 ∈ primesFiveModEight)
    (hm₃ : 16 * m - 3 ∈ primesFiveModEight) (hm₅ : 16 * m + 5 ∈ primesFiveModEight)
    (hn₃ : 16 * n - 3 ∈ primesFiveModEight) (hn₅ : 16 * n + 5 ∈ primesFiveModEight) :
    (16 * k - 3) * (16 * l + 5) * (16 * m - 3) * (16 * n - 3) ∈
        integerGroupDeterminants (Fin 4 × Fin 4) ∧
      (16 * k - 3) * (16 * l + 5) * (16 * m + 5) * (16 * n + 5) ∈
        integerGroupDeterminants (Fin 4 × Fin 4) ∧
      (16 * k + 5) * (16 * l - 3) * (16 * m - 3) * (16 * n - 3) ∈
        integerGroupDeterminants (Fin 4 × Fin 4) ∧
      (16 * k + 5) * (16 * l - 3) * (16 * m + 5) * (16 * n + 5) ∈
        integerGroupDeterminants (Fin 4 × Fin 4)
    := by
  obtain ⟨l₃a, l₃b, hl₃'⟩ := prime_four_factor_coordinates (16 * l - 3) 3 hl₃
    (Or.inr rfl) (by norm_num)
  obtain ⟨l₅a, l₅b, hl₅'⟩ := prime_four_factor_coordinates (16 * l + 5) 1 hl₅
    (Or.inl rfl) (by norm_num)
  obtain ⟨m₃a, m₃b, hm₃'⟩ := prime_four_factor_coordinates (16 * m - 3) 3 hm₃
    (Or.inr rfl) (by norm_num)
  obtain ⟨m₅a, m₅b, hm₅'⟩ := prime_four_factor_coordinates (16 * m + 5) 1 hm₅
    (Or.inl rfl) (by norm_num)
  obtain ⟨n₃a, n₃b, hn₃'⟩ := prime_four_factor_coordinates (16 * n - 3) 3 hn₃
    (Or.inr rfl) (by norm_num)
  obtain ⟨n₅a, n₅b, hn₅'⟩ := prime_four_factor_coordinates (16 * n + 5) 1 hn₅
    (Or.inl rfl) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hl₅', ← hm₃', ← hn₃']
    convert four_factor_witness 0 (k - 1) (-l₅a) (-l₅b) m₃a m₃b (-n₃a) n₃b
      using 1
    norm_num
    ring
  · rw [← hl₅', ← hm₅', ← hn₅']
    convert four_factor_witness 1 (k - 1) (-l₅a) (-l₅b) (-m₅a) (-m₅b) n₅a (-n₅b)
      using 1
    norm_num
    ring
  · rw [← hl₃', ← hm₃', ← hn₃']
    convert four_factor_witness 2 k l₃a (-l₃b) m₃a (-m₃b) (-n₃a) (-n₃b)
      using 1
    norm_num
    ring
  · rw [← hl₃', ← hm₅', ← hn₅']
    convert four_factor_witness 3 k l₃a (-l₃b) (-m₅a) m₅b n₅a n₅b
      using 1
    norm_num
    ring_nf
    simp


end

end MetaMathlibExt
