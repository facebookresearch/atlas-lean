/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqSums
public import MathlibExt.LinearAlgebra.Matrix.CirculantDetFour
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductModSixteen
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormDifference
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqDCrossTermsModFour
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct
import Mathlib.Tactic.FinCases
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Factorization shapes for the circulant determinant product on `C₄ × C₄`

For an integer-valued function on `C₄ × C₄` whose sums `b₀ + b₂` and `b₁ + b₃` have opposite
parity, the opposite-pair products of `b` and `c` modulo 4 determine the shapes of the two
factors of `D₄(b) D₄(c)` and whether their integer parameters have the same parity.

If the norm of β is also congruent to 5 modulo 8, Lemma 13 gives a prime factor congruent
to 5 modulo 8 from each Gaussian norm, with the parity of the cofactor parameter relative
to the prime parameters determined by the cross-term sum when it is 0 or 2 modulo 4.
Lemma 11 assumes only that `b₀ + b₂` and `b₁ + b₃` have opposite parity and that the norm of β
is congruent to 5 modulo 8. With `Q = b₀ b₂ + b₁ b₃ + c₀ c₂ + c₁ c₃`, it writes
`D₄(b) D₄(c) = (8k - 3)(8l - 3)` with `8l - 3` a positive prime congruent to 5 modulo 8, where
`k` and `l` have opposite parity if `Q ≡ 0 (mod 4)` and the same parity if `Q ≡ 2 (mod 4)`.

## References

* Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for C_4^2*,
  INTEGERS 24 (2024), Article A30, pp. 1–21, Remark 2 (1) (p. 3), Corollary 3 (p. 5),
  Lemmas 9–10 (p. 8), 11 (pp. 8–9) and 12–13 (p. 10).
  https://math.colgate.edu/~integers/y30/y30.pdf
* The proof of Lemma 11 uses the norm factorization in Lemma 1 (p. 3) via
  `c4Sq_norm_beta_gamma_eq`.
* Instead of rotating both vectors as in the paper, we use the signed congruence
  `circulantDetFour_mod_sixteen_signed` from
  `MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductModSixteen`.
-/

namespace MetaMathlibExt

/-- **Factorization shapes of $D_4(b) D_4(c)$.** Let
$a \colon \mathbb{Z}/4 \times \mathbb{Z}/4 \to \mathbb{Z}$ have sums $b_i$ and alternating sums
$c_i$, let $D_4$ be the $4 \times 4$ circulant determinant, and suppose
$b_0 + b_2 \not\equiv b_1 + b_3 \pmod 2$. Put $x = b_0 b_2 + b_1 b_3$, $y = c_0 c_2 + c_1 c_3$
and $D = D_4(b) D_4(c)$. If $(x, y) \equiv (0, 0)$ or $(2, 2) \pmod 4$, then
$D = (8k + 1)(8l + 1)$ for some integers $k \equiv l \pmod 2$. If
$(x, y) \equiv (0, 2)$ or $(2, 0) \pmod 4$, then $D = (8k + 1)(8l + 1)$ for some integers
$k \not\equiv l \pmod 2$. If $(x, y) \equiv (1, 1)$ or $(-1, -1) \pmod 4$, then
$D = (8k - 3)(8l - 3)$ for some integers $k \equiv l \pmod 2$. If
$(x, y) \equiv (1, -1)$ or $(-1, 1) \pmod 4$, then $D = (8k - 3)(8l - 3)$ for some integers
$k \not\equiv l \pmod 2$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 9 (`integers-2024-A30-lem-9`). -/
public theorem c4Sq_circulantDetFour_product_classes (a : Fin 4 × Fin 4 → ℤ)
    (h : ¬ c4SqB a 0 + c4SqB a 2 ≡ c4SqB a 1 + c4SqB a 3 [ZMOD 2]) :
    let x := c4SqB a 0 * c4SqB a 2 + c4SqB a 1 * c4SqB a 3
    let y := c4SqC a 0 * c4SqC a 2 + c4SqC a 1 * c4SqC a 3
    let D := circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a)
    ((x ≡ 0 [ZMOD 4] ∧ y ≡ 0 [ZMOD 4]) ∨ (x ≡ 2 [ZMOD 4] ∧ y ≡ 2 [ZMOD 4]) →
        ∃ k l : ℤ, k ≡ l [ZMOD 2] ∧ D = (8 * k + 1) * (8 * l + 1)) ∧
      ((x ≡ 0 [ZMOD 4] ∧ y ≡ 2 [ZMOD 4]) ∨ (x ≡ 2 [ZMOD 4] ∧ y ≡ 0 [ZMOD 4]) →
        ∃ k l : ℤ, ¬ k ≡ l [ZMOD 2] ∧ D = (8 * k + 1) * (8 * l + 1)) ∧
      ((x ≡ 1 [ZMOD 4] ∧ y ≡ 1 [ZMOD 4]) ∨ (x ≡ -1 [ZMOD 4] ∧ y ≡ -1 [ZMOD 4]) →
        ∃ k l : ℤ, k ≡ l [ZMOD 2] ∧ D = (8 * k - 3) * (8 * l - 3)) ∧
      ((x ≡ 1 [ZMOD 4] ∧ y ≡ -1 [ZMOD 4]) ∨ (x ≡ -1 [ZMOD 4] ∧ y ≡ 1 [ZMOD 4]) →
        ∃ k l : ℤ, ¬ k ≡ l [ZMOD 2] ∧ D = (8 * k - 3) * (8 * l - 3)) := by
  intro x y D
  let b := c4SqB a
  let c := c4SqC a
  let s := (b 0 + b 2) % 2 - (b 1 + b 3) % 2
  have hs : s ^ 2 = 1 := by
    have hne : (b 0 + b 2) % 2 ≠ (b 1 + b 3) % 2 := h
    have hsign : s = 1 ∨ s = -1 := by dsimp only [s]; omega
    rcases hsign with hsign | hsign <;> rw [hsign] <;> decide
  have hparity (i j : Fin 4) : (b i + b j) % 2 = (c i + c j) % 2 := by
    simp only [b, c, c4SqB_apply, c4SqC_apply]
    omega
  have hb : circulantDetFour b ≡ s * (1 - 4 * x) [ZMOD 16] :=
    circulantDetFour_mod_sixteen_signed b
  have hc : circulantDetFour c ≡ s * (1 - 4 * y) [ZMOD 16] := by
    simpa only [s, hparity 0 2, hparity 1 3] using circulantDetFour_mod_sixteen_signed c
  -- The residue modulo 4 gives the exact sign-normalized factor up to a multiple of 16.
  have factor {d z r : ℤ} (hz : z ≡ r [ZMOD 4])
      (hd : d ≡ s * (1 - 4 * z) [ZMOD 16]) :
      ∃ n : ℤ, s * d = 16 * n + (1 - 4 * r) := by
    have hn : s * d ≡ 1 - 4 * r [ZMOD 16] := calc
      s * d ≡ s * (s * (1 - 4 * z)) [ZMOD 16] := hd.mul_left s
      _ = 1 - 4 * z := by rw [← mul_assoc, ← pow_two, hs, one_mul]
      _ ≡ 1 - 4 * r [ZMOD 16] := Int.ModEq.rfl.sub (hz.mul_left' (c := 4))
    obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp hn.symm
    exact ⟨n, by omega⟩
  -- Writing the factors as `8*k + q` leaves the parity of `k` determined by the offset.
  have factors {r t q i j : ℤ} (hx : x ≡ r [ZMOD 4]) (hy : y ≡ t [ZMOD 4])
      (hr : 1 - 4 * r = 8 * i + q) (ht : 1 - 4 * t = 8 * j + q) :
      ∃ k l : ℤ, (k ≡ l [ZMOD 2] ↔ i ≡ j [ZMOD 2]) ∧ D = (8 * k + q) * (8 * l + q) := by
    obtain ⟨m, hm⟩ := factor hx hb
    obtain ⟨n, hn⟩ := factor hy hc
    refine ⟨2 * m + i, 2 * n + j, ?_, ?_⟩
    · change (2 * m + i) % 2 = (2 * n + j) % 2 ↔ i % 2 = j % 2
      omega
    · change circulantDetFour b * circulantDetFour c = _
      calc
        _ = (s * circulantDetFour b) * (s * circulantDetFour c) := by
          rw [mul_mul_mul_comm, ← pow_two, hs, one_mul]
        _ = _ := by rw [hm, hn, hr, ht]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · simpa only [iff_true_intro (Int.ModEq.rfl : (0 : ℤ) ≡ 0 [ZMOD 2]), iff_true] using
      factors (q := 1) (i := 0) (j := 0) hx hy (by decide) (by decide)
  · simpa only [iff_true_intro (Int.ModEq.rfl : (-1 : ℤ) ≡ -1 [ZMOD 2]), iff_true] using
      factors (q := 1) (i := -1) (j := -1) hx hy (by decide) (by decide)
  · simpa only [iff_false_intro (by decide : ¬ (0 : ℤ) ≡ -1 [ZMOD 2]), iff_false] using
      factors (q := 1) (i := 0) (j := -1) hx hy (by decide) (by decide)
  · simpa only [iff_false_intro (by decide : ¬ (-1 : ℤ) ≡ 0 [ZMOD 2]), iff_false] using
      factors (q := 1) (i := -1) (j := 0) hx hy (by decide) (by decide)
  · simpa only [iff_true_intro (Int.ModEq.rfl : (0 : ℤ) ≡ 0 [ZMOD 2]), iff_true,
      sub_eq_add_neg] using factors (q := -3) (i := 0) (j := 0) hx hy (by decide) (by decide)
  · simpa only [iff_true_intro (Int.ModEq.rfl : (1 : ℤ) ≡ 1 [ZMOD 2]), iff_true,
      sub_eq_add_neg] using factors (q := -3) (i := 1) (j := 1) hx hy (by decide) (by decide)
  · simpa only [iff_false_intro (by decide : ¬ (0 : ℤ) ≡ 1 [ZMOD 2]), iff_false,
      sub_eq_add_neg] using factors (q := -3) (i := 0) (j := 1) hx hy (by decide) (by decide)
  · simpa only [iff_false_intro (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD 2]), iff_false,
      sub_eq_add_neg] using factors (q := -3) (i := 1) (j := 0) hx hy (by decide) (by decide)

/-- **Primes congruent to $-3$ modulo $8$.** $P$ is the set of positive prime integers $p$
with $p \equiv -3 \pmod 8$, that is, $p \equiv 5 \pmod 8$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Theorem 1 (definition of `P`). -/
@[expose] public def primesFiveModEight : Set ℤ :=
  {p | 0 < p ∧ Prime p ∧ p % 8 = 5}

/-- **$5$ and $13$ lie in $P$.** The integers $5$ and $13$ both belong to the set $P$ of
positive primes $p \equiv -3 \pmod 8$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Theorem 1 (definition of `P`). -/
public theorem five_thirteen_mem_primesFiveModEight :
    (5 : ℤ) ∈ primesFiveModEight ∧ (13 : ℤ) ∈ primesFiveModEight :=
  ⟨⟨by norm_num, Int.prime_iff_natAbs_prime.2 (by decide), by norm_num⟩,
    ⟨by norm_num, Int.prime_iff_natAbs_prime.2 (by decide), by norm_num⟩⟩

/-- **Sums of two squares congruent to −3 modulo 8.** Let $a$ and $b$ be integers with
$a^2 + b^2 \equiv -3 \pmod 8$. Then there are integers $k$ and $l$ such that $8l - 3$ lies in
the set $P$ of positive primes congruent to $5$ modulo $8$, and $a^2 + b^2 = (8k + 1)(8l - 3)$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Corollary 3 (`integers-2024-A30-cor-3`). -/
public theorem sq_add_sq_eq_mul_of_mod_eight (a b : ℤ) (h : a ^ 2 + b ^ 2 ≡ -3 [ZMOD 8]) :
    ∃ k l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ a ^ 2 + b ^ 2 = (8 * k + 1) * (8 * l - 3) := by
  let n := a.natAbs ^ 2 + b.natAbs ^ 2
  have hn : (n : ℤ) = a ^ 2 + b ^ 2 := by
    simp only [n, Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hn₅ : (n : ZMod 8) = 5 := by
    have h := (ZMod.intCast_eq_intCast_iff (n : ℤ) (-3) 8).mpr (hn ▸ h)
    exact (Int.cast_natCast n).symm.trans (h.trans (by decide))
  obtain ⟨g, d, hnFac, hd⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp
    (show ∃ x y : ℕ, n = x ^ 2 + y ^ 2 from ⟨_, _, rfl⟩)
  have hn₅' := (ZMod.natCast_eq_natCast_iff' n 5 8).mp (by simpa using hn₅)
  have hnot : ¬ 2 ∣ g ^ 2 * d := by rw [← hnFac]; omega
  have hg : g % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ g := by omega
    exact hnot (dvd_mul_of_dvd_left (dvd_pow hd (by decide : 2 ≠ 0)) _)
  have hbodd : ¬ 2 ∣ d := fun h => hnot (dvd_mul_of_dvd_right h _)
  have hb₀ : d ≠ 0 := by rintro rfl; exact hbodd (dvd_zero 2)
  have hgSq : (g : ZMod 8) ^ 2 = 1 := by
    have oddSq : ∀ x : ZMod 8, x.val % 2 = 1 → x ^ 2 = 1 := by decide
    exact oddSq _ (by rw [ZMod.val_natCast]; omega)
  have hb₅ : (d : ZMod 8) = 5 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, hgSq, one_mul] using
      (show ((g ^ 2 * d : ℕ) : ZMod 8) = 5 from hnFac ▸ hn₅)
  have hex : ∃ p ∈ d.primeFactors, p % 8 = 5 := by
    by_contra! hnone
    have hall : ∀ p ∈ d.primeFactors, (p : ZMod 8) ^ d.factorization p = 1 := by
      intro p hp
      have hpOdd : ¬ 2 ∣ p := fun h => hbodd (h.trans (Nat.dvd_of_mem_primeFactors hp))
      have hpFour := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hp hd
      have hpOne : p % 8 = 1 := by have := hnone p hp; omega
      rw [show (p : ZMod 8) = 1 by exact (ZMod.natCast_eq_natCast_iff' p 1 8).mpr hpOne,
        one_pow]
    have hb₁ : (d : ZMod 8) = 1 := by
      rw [Nat.prod_primeFactors_pow_factorization hb₀, Nat.cast_prod]
      simp only [Nat.cast_pow]
      exact Finset.prod_eq_one hall
    exact (by decide : (5 : ZMod 8) ≠ 1) (hb₅.symm.trans hb₁)
  obtain ⟨p, hp, hp₅⟩ := hex
  obtain ⟨r, hr⟩ := (Nat.dvd_of_mem_primeFactors hp).trans (show d ∣ n from by
    rw [hnFac]; exact dvd_mul_left _ _)
  have hpCast := (ZMod.natCast_eq_natCast_iff' p 5 8).mpr hp₅
  have hrCast : (r : ZMod 8) = 1 := by
    have h : (5 : ZMod 8) * (r : ZMod 8) = 5 := by
      simpa only [hr, Nat.cast_mul, hpCast, Nat.cast_ofNat] using hn₅
    calc
      (r : ZMod 8) = 5 * (5 * (r : ZMod 8)) := by
        rw [← mul_assoc, show (5 : ZMod 8) * 5 = 1 by decide, one_mul]
      _ = 5 * 5 := congrArg (fun x : ZMod 8 => 5 * x) h
      _ = 1 := by decide
  have hr₁ := (ZMod.natCast_eq_natCast_iff' r 1 8).mp (by simpa using hrCast)
  have hpEq : (p : ℤ) = 8 * ((p : ℤ) / 8 + 1) - 3 := by omega
  have hrEq : (r : ℤ) = 8 * ((r : ℤ) / 8) + 1 := by omega
  have hpMem : (p : ℤ) ∈ primesFiveModEight :=
    ⟨by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos,
      Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_of_mem_primeFactors hp),
      by omega⟩
  refine ⟨(r : ℤ) / 8, (p : ℤ) / 8 + 1, by rwa [← hpEq], ?_⟩
  rw [← hn, ← hpEq, ← hrEq, hr, Nat.cast_mul, mul_comm]

private theorem gaussian_norm_eq_mul_of_modEq_neg_three (z : GaussianInt)
    (hz : z.norm ≡ -3 [ZMOD 8]) :
    ∃ k l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ z.norm = (8 * k + 1) * (8 * l - 3) := by
  have hnorm : z.norm = z.re ^ 2 + z.im ^ 2 := by
    simp only [Zsqrtd.norm_def]
    ring
  rw [hnorm] at hz ⊢
  exact sq_add_sq_eq_mul_of_mod_eight _ _ hz

/-- **Two prime factors ≡ −3 mod 8 of ββ̄γγ̄ (C₄²).** Let $a$ be an integer-valued function on
$C_4^2 = \mathbb{Z}/4 \times \mathbb{Z}/4$, with associated integers $b_i$, $c_i$ $(0 \le i \le 3)$
and Gaussian integers $\beta$, $\gamma$, write $\beta\bar\beta$, $\gamma\bar\gamma$ for the norms of
$\beta$ and $\gamma$, let $P$ be the set of primes $p \equiv -3 \pmod 8$, and put
$Q = b_0b_2 + b_1b_3 + c_0c_2 + c_1c_3$. Suppose that $b_0 + b_2 \not\equiv b_1 + b_3 \pmod 2$ and
$\beta\bar\beta \equiv -3 \pmod 8$. If $Q \equiv 0 \pmod 4$, there are integers $j$, $m$, $n$ with
$8m - 3 \in P$, $8n - 3 \in P$, $j \equiv m + n \pmod 2$ and
$\beta\bar\beta\gamma\bar\gamma = (8j + 1)(8m - 3)(8n - 3)$. If $Q \equiv 2 \pmod 4$, the same holds
with $j \not\equiv m + n \pmod 2$ in place of $j \equiv m + n \pmod 2$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 13 (`integers-2024-A30-lem-13`). -/
public theorem c4Sq_norm_beta_gamma_prime_factors (a : Fin 4 × Fin 4 → ℤ)
    (h : ¬ c4SqB a 0 + c4SqB a 2 ≡ c4SqB a 1 + c4SqB a 3 [ZMOD 2])
    (hβ : Zsqrtd.norm (c4SqBeta a) ≡ -3 [ZMOD 8]) :
    let Q := c4SqB a 0 * c4SqB a 2 + c4SqB a 1 * c4SqB a 3 +
      c4SqC a 0 * c4SqC a 2 + c4SqC a 1 * c4SqC a 3
    let N := Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a)
    (Q ≡ 0 [ZMOD 4] → ∃ j m n : ℤ, 8 * m - 3 ∈ primesFiveModEight ∧
        8 * n - 3 ∈ primesFiveModEight ∧ j ≡ m + n [ZMOD 2] ∧
        N = (8 * j + 1) * (8 * m - 3) * (8 * n - 3)) ∧
      (Q ≡ 2 [ZMOD 4] → ∃ j m n : ℤ, 8 * m - 3 ∈ primesFiveModEight ∧
        8 * n - 3 ∈ primesFiveModEight ∧ ¬ j ≡ m + n [ZMOD 2] ∧
        N = (8 * j + 1) * (8 * m - 3) * (8 * n - 3)) := by
  intro Q N
  have hdiff : (c4SqBeta a).norm - (c4SqGamma a).norm ≡ 4 * Q [ZMOD 16] :=
    c4Sq_norm_beta_sub_norm_gamma_mod_sixteen a h
  have hQ : Q ≡ 0 [ZMOD 2] := by
    have hcross := ((c4SqD_cross_terms_mod_four a).1).of_dvd (show (2 : ℤ) ∣ 4 by decide)
    exact hcross.symm.trans (by simp [Int.ModEq])
  have hγ : (c4SqGamma a).norm ≡ -3 [ZMOD 8] := by
    have hzero : (c4SqBeta a).norm - (c4SqGamma a).norm ≡ 0 [ZMOD 8] :=
      (hdiff.of_dvd (by decide : (8 : ℤ) ∣ 16)).trans (by
        change 4 * Q ≡ 0 [ZMOD 4 * 2]
        simpa only [mul_zero] using hQ.mul_left' (c := 4))
    have hself : (c4SqBeta a).norm ≡ (c4SqBeta a).norm [ZMOD 8] := Int.ModEq.rfl
    have hcongr : (c4SqGamma a).norm ≡ (c4SqBeta a).norm [ZMOD 8] := by
      simpa only [sub_sub_cancel, sub_zero] using hself.sub hzero
    exact hcongr.trans hβ
  obtain ⟨m', m, hm, hβFac⟩ := gaussian_norm_eq_mul_of_modEq_neg_three _ hβ
  obtain ⟨n', n, hn, hγFac⟩ := gaussian_norm_eq_mul_of_modEq_neg_three _ hγ
  let j := 8 * m' * n' + m' + n'
  have hN : N = (8 * j + 1) * (8 * m - 3) * (8 * n - 3) := by
    dsimp only [N, j]
    rw [hβFac, hγFac]
    ring
  have factor_residue (k l : ℤ) : (8 * k + 1) * (8 * l - 3) ≡ 8 * (k + l) - 3 [ZMOD 16] := by
    exact Int.modEq_iff_dvd.mpr ⟨2 * k - 4 * k * l, by ring⟩
  have hpar : 2 * (j + m + n) ≡ Q [ZMOD 4] := by
    apply Int.ModEq.mul_left_cancel' (c := 4) (by decide)
    calc
      4 * (2 * (j + m + n)) ≡ (8 * (m' + m) - 3) - (8 * (n' + n) - 3) [ZMOD 16] := by
        apply Int.modEq_iff_dvd.mpr
        exact ⟨-(4 * m' * n' + n' + n), by dsimp only [j]; ring⟩
      _ ≡ (c4SqBeta a).norm - (c4SqGamma a).norm [ZMOD 16] := by
        rw [hβFac, hγFac]
        exact ((factor_residue m' m).sub (factor_residue n' n)).symm
      _ ≡ 4 * Q [ZMOD 16] := hdiff
  constructor
  · intro h₀
    refine ⟨j, m, n, hm, hn, ?_, hN⟩
    have := hpar.trans h₀
    simp only [Int.ModEq] at this ⊢
    omega
  · intro h₂
    refine ⟨j, m, n, hm, hn, ?_, hN⟩
    have := hpar.trans h₂
    simp only [Int.ModEq] at this ⊢
    omega

-- The pair with even total has two odd difference sums: if both were even, the two
-- odd squared lengths in the β factorization would be equal modulo eight.
private theorem not_both_even_of_norm_modEq {u v s t : ℤ}
    (h : ¬ u + v ≡ s + t [ZMOD 2])
    (hn : ((u + s) ^ 2 + (v + t) ^ 2) * ((u - s) ^ 2 + (v - t) ^ 2) ≡ -3 [ZMOD 8]) :
    ¬ (u ≡ 0 [ZMOD 2] ∧ v ≡ 0 [ZMOD 2]) ∧ ¬ (s ≡ 0 [ZMOD 2] ∧ t ≡ 0 [ZMOD 2]) := by
  let A := (u + s) ^ 2 + (v + t) ^ 2
  let B := (u - s) ^ 2 + (v - t) ^ 2
  have hA : A ≡ 1 [ZMOD 2] := by
    refine ((show (u + s) ^ 2 ≡ u + s [ZMOD 2] from Int.sq_emod_two _).add
      (Int.sq_emod_two (v + t))).trans ?_
    simp only [Int.ModEq] at h ⊢
    omega
  have hsq : A ^ 2 ≡ 1 [ZMOD 8] :=
    (Int.modEq_iff_dvd.mpr (Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr hA))).symm
  have hdot : ¬ 2 ∣ u * s + v * t := by
    rintro ⟨k, hk⟩
    have heq : A ≡ B [ZMOD 8] := by
      refine Int.modEq_iff_dvd.mpr ⟨-k, ?_⟩
      calc
        B - A = -4 * (u * s + v * t) := by dsimp only [A, B]; ring
        _ = _ := by rw [hk]; ring
    have hprod : A * B ≡ 1 [ZMOD 8] := (heq.symm.mul_left A).trans (by rwa [← pow_two])
    exact (by decide : ¬ (-3 : ℤ) ≡ 1 [ZMOD 8]) (hn.symm.trans hprod)
  constructor
  · rintro ⟨hu, hv⟩
    exact hdot (dvd_add (dvd_mul_of_dvd_left (Int.modEq_zero_iff_dvd.mp hu) _)
      (dvd_mul_of_dvd_left (Int.modEq_zero_iff_dvd.mp hv) _))
  · rintro ⟨hs, ht⟩
    exact hdot (dvd_add (dvd_mul_of_dvd_right (Int.modEq_zero_iff_dvd.mp hs) _)
      (dvd_mul_of_dvd_right (Int.modEq_zero_iff_dvd.mp ht) _))

private theorem diff_mod_four_or_of_even_sum {x y x' y' : ℤ}
    (hx : x ≡ x' [ZMOD 2]) (hy : y ≡ y' [ZMOD 2]) (he : x + y ≡ 0 [ZMOD 2])
    (h : x + y + (x' + y') ≡ 2 [ZMOD 4]) :
    x - y ≡ 2 [ZMOD 4] ∨ x' - y' ≡ 2 [ZMOD 4] := by
  simp only [Int.ModEq] at *
  omega

private theorem sq_add_sq_mod_eight_of_diff {x y : ℤ}
    (hx : x ≡ 1 [ZMOD 2]) (hy : y ≡ 2 [ZMOD 4]) : x ^ 2 + y ^ 2 ≡ -3 [ZMOD 8] := by
  have hxs : x ^ 2 ≡ 1 [ZMOD 8] :=
    (Int.modEq_iff_dvd.mpr (Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr hx))).symm
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp hy.symm
  have hys : (2 + 4 * k) ^ 2 ≡ 4 [ZMOD 8] :=
    Int.modEq_iff_dvd.mpr ⟨-2 * k * (k + 1), by ring⟩
  exact (hxs.add hys).trans (by decide)

private theorem exists_prime_dvd_circulantDetFour_of_sq_sum (v : Fin 4 → ℤ)
    (h : (v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2 ≡ -3 [ZMOD 8]) :
    ∃ l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ 8 * l - 3 ∣ circulantDetFour v := by
  obtain ⟨k, l, hl, hfac⟩ := sq_add_sq_eq_mul_of_mod_eight _ _ h
  have hv : ![v 0, v 1, v 2, v 3] = v := by
    funext i
    fin_cases i <;> rfl
  refine ⟨l, hl, ?_⟩
  have hd : 8 * l - 3 ∣ (v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2 :=
    ⟨8 * k + 1, by rw [hfac, mul_comm]⟩
  rw [← hv, circulantDetFour_eq]
  exact dvd_mul_of_dvd_right hd _

/-- **A prime factor $8l - 3$ of $D_4(b) D_4(c)$.** Let
$a \colon \mathbb{Z}/4 \times \mathbb{Z}/4 \to \mathbb{Z}$ have sums $b_i$, alternating sums
$c_i$ and Gaussian integer $\beta$, let $D_4$ be the $4 \times 4$ circulant determinant, and let
$P$ be the set of positive primes $p \equiv 5 \pmod 8$. Suppose
$b_0 + b_2 \not\equiv b_1 + b_3 \pmod 2$ and that the norm $\beta \bar\beta \equiv -3 \pmod 8$,
and put $Q = b_0 b_2 + b_1 b_3 + c_0 c_2 + c_1 c_3$. If $Q \equiv 0 \pmod 4$, then
$D_4(b) D_4(c) = (8k - 3)(8l - 3)$ for some integers $k \not\equiv l \pmod 2$ with
$8l - 3 \in P$. If $Q \equiv 2 \pmod 4$, then $D_4(b) D_4(c) = (8k - 3)(8l - 3)$ for some
integers $k \equiv l \pmod 2$ with $8l - 3 \in P$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 11 (`integers-2024-A30-lem-11`). -/
public theorem c4Sq_circulantDetFour_product_prime_factor (a : Fin 4 × Fin 4 → ℤ)
    (h : ¬ c4SqB a 0 + c4SqB a 2 ≡ c4SqB a 1 + c4SqB a 3 [ZMOD 2])
    (hβ : Zsqrtd.norm (c4SqBeta a) ≡ -3 [ZMOD 8]) :
    let Q := c4SqB a 0 * c4SqB a 2 + c4SqB a 1 * c4SqB a 3 +
      c4SqC a 0 * c4SqC a 2 + c4SqC a 1 * c4SqC a 3
    let D := circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a)
    (Q ≡ 0 [ZMOD 4] → ∃ k l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ ¬ k ≡ l [ZMOD 2] ∧
        D = (8 * k - 3) * (8 * l - 3)) ∧
      (Q ≡ 2 [ZMOD 4] → ∃ k l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ k ≡ l [ZMOD 2] ∧
        D = (8 * k - 3) * (8 * l - 3)) := by
  intro Q D
  let b := c4SqB a
  let c := c4SqC a
  let e := c4SqD a
  let u := e 0 + e 2
  let v := e 4 + e 6
  let s := e 1 + e 3
  let t := e 5 + e 7
  have hbc (i : Fin 4) : b i ≡ c i [ZMOD 2] := by
    simp only [b, c, c4SqB_apply, c4SqC_apply, Int.ModEq]
    omega
  have hb₀ : b 0 + b 2 ≡ u + v [ZMOD 2] := by
    simp [b, e, u, v, c4SqB_apply, c4SqD_eq, Int.ModEq]
    omega
  have hb₁ : b 1 + b 3 ≡ s + t [ZMOD 2] := by
    simp [b, e, s, t, c4SqB_apply, c4SqD_eq, Int.ModEq]
    omega
  have hn : ((u + s) ^ 2 + (v + t) ^ 2) * ((u - s) ^ 2 + (v - t) ^ 2) ≡ -3 [ZMOD 8] := by
    have hform : (c4SqBeta a).norm =
        ((u + s) ^ 2 + (v + t) ^ 2) * ((u - s) ^ 2 + (v - t) ^ 2) := by
      rw [(c4Sq_norm_beta_gamma_eq a).1]
      dsimp only [u, v, s, t, e]
      ring
    rwa [← hform]
  have hodd := not_both_even_of_norm_modEq (fun hh => h (hb₀.trans (hh.trans hb₁.symm))) hn
  have hp₀ : b 0 + b 2 + (c 0 + c 2) ≡ 2 * u [ZMOD 4] := by
    simp [b, c, e, u, c4SqB_apply, c4SqC_apply, c4SqD_eq, Int.ModEq]
    omega
  have hp₁ : b 1 + b 3 + (c 1 + c 3) ≡ 2 * s [ZMOD 4] := by
    simp [b, c, e, s, c4SqB_apply, c4SqC_apply, c4SqD_eq, Int.ModEq]
    omega
  have hcase : (b 0 + b 2 ≡ 0 [ZMOD 2] ∧ b 1 + b 3 ≡ 1 [ZMOD 2]) ∨
      (b 0 + b 2 ≡ 1 [ZMOD 2] ∧ b 1 + b 3 ≡ 0 [ZMOD 2]) := by
    change ¬ b 0 + b 2 ≡ b 1 + b 3 [ZMOD 2] at h
    simp only [Int.ModEq] at h ⊢
    omega
  have oddDiff {p q : ℤ} (h : p + q ≡ 1 [ZMOD 2]) : p - q ≡ 1 [ZMOD 2] := by
    simp only [Int.ModEq] at h ⊢
    omega
  have hnorm : ((b 0 - b 2) ^ 2 + (b 1 - b 3) ^ 2 ≡ -3 [ZMOD 8]) ∨
      ((c 0 - c 2) ^ 2 + (c 1 - c 3) ^ 2 ≡ -3 [ZMOD 8]) := by
    rcases hcase with ⟨he, ho⟩ | ⟨ho, he⟩
    · have hu : u ≡ 1 [ZMOD 2] := by
        have hzero := hb₀.symm.trans he
        have hn₀ := hodd.1
        simp only [Int.ModEq] at hzero hn₀ ⊢
        omega
      have hh := hp₀.trans (hu.mul_left' (c := 2))
      have hoc := ((hbc 1).add (hbc 3)).symm.trans ho
      rcases diff_mod_four_or_of_even_sum (hbc 0) (hbc 2) he hh with hh | hh
      · exact Or.inl (by rw [add_comm]; exact sq_add_sq_mod_eight_of_diff (oddDiff ho) hh)
      · exact Or.inr (by rw [add_comm]; exact sq_add_sq_mod_eight_of_diff (oddDiff hoc) hh)
    · have hs : s ≡ 1 [ZMOD 2] := by
        have hzero := hb₁.symm.trans he
        have hn₁ := hodd.2
        simp only [Int.ModEq] at hzero hn₁ ⊢
        omega
      have hh := hp₁.trans (hs.mul_left' (c := 2))
      have hoc := ((hbc 0).add (hbc 2)).symm.trans ho
      rcases diff_mod_four_or_of_even_sum (hbc 1) (hbc 3) he hh with hh | hh
      · exact Or.inl (sq_add_sq_mod_eight_of_diff (oddDiff ho) hh)
      · exact Or.inr (sq_add_sq_mod_eight_of_diff (oddDiff hoc) hh)
  obtain ⟨l, hl, hd⟩ : ∃ l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ 8 * l - 3 ∣ D := by
    rcases hnorm with hb | hc
    · obtain ⟨l, hl, hd⟩ := exists_prime_dvd_circulantDetFour_of_sq_sum b hb
      exact ⟨l, hl, dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨l, hl, hd⟩ := exists_prime_dvd_circulantDetFour_of_sq_sum c hc
      exact ⟨l, hl, dvd_mul_of_dvd_right hd _⟩
  obtain ⟨z, hz⟩ := hd
  have hD : D ≡ 1 - 4 * Q [ZMOD 16] := c4Sq_circulantDetFour_product_mod_sixteen a h
  have he : Q ≡ 0 [ZMOD 2] := by
    have hcross := ((c4SqD_cross_terms_mod_four a).1).of_dvd (show (2 : ℤ) ∣ 4 by decide)
    exact hcross.symm.trans (by simp [Int.ModEq])
  have hD₈ : D ≡ 1 [ZMOD 8] := (hD.of_dvd (by decide : (8 : ℤ) ∣ 16)).trans (by
    simp only [Int.ModEq] at he ⊢
    omega)
  have hp : 8 * l - 3 ≡ -3 [ZMOD 8] := by simp only [Int.ModEq]; omega
  have hzp : (-3) * z ≡ 1 [ZMOD 8] := (hp.mul_right z).symm.trans (hz ▸ hD₈)
  have hres := hzp.mul_left (-3)
  have hz₈ : z ≡ -3 [ZMOD 8] := by simp only [Int.ModEq] at hres ⊢; omega
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hz₈.symm
  have hfac : D = (8 * k - 3) * (8 * l - 3) := by rw [hz, hk]; ring
  have hkl : D ≡ 9 - 24 * (k + l) [ZMOD 16] := by
    rw [hfac]
    exact Int.modEq_iff_dvd.mpr ⟨-4 * k * l, by ring⟩
  have hpar := hD.symm.trans hkl
  constructor
  · intro h₀
    refine ⟨k, l, hl, ?_, hfac⟩
    simp only [Int.ModEq] at hpar h₀ ⊢
    omega
  · intro h₂
    refine ⟨k, l, hl, ?_, hfac⟩
    simp only [Int.ModEq] at hpar h₂ ⊢
    omega

end MetaMathlibExt
