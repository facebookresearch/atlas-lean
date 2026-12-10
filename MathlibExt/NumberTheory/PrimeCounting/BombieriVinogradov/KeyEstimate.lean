/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.TypeOne
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.BilinearMaximal
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.Vaughan
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Nat.Log

/-!
# The maximal large-sieve estimate for primes twisted by primitive characters

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 28,
display (2).

The proof applies Vaughan's identity to each primitive character $\chi$ modulo $q \ge 2$ with a
parameter $W$ independent of $q$ and $\chi$, bounds the single sums by the Pólya–Vinogradov
inequality (`TypeOne`), and averages the bilinear sums, cut into dyadic blocks whose ranges do not
depend on the character, with the maximal bilinear large sieve; the modulus $q = 1$ is bounded
by Chebyshev's estimate.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

/-- The logarithm is monotone on natural numbers, including at $0$ (where `Real.log 0 = 0`):
if $n \le x$ then $\log n \le \log x$. -/
private theorem log_natCast_le_log_natCast {n x : ℕ} (h : n ≤ x) : Real.log n ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.log_natCast_nonneg x
  · exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)

/-- **Chebyshev's bound.** For every natural number $P$,
$\psi(P) = \sum_{n \le P} \Lambda(n) \le 6P$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 7. -/
private theorem sum_vonMangoldt_le (P : ℕ) : ∑ n ∈ Ioc 0 P, Λ n ≤ 6 * P := by
  have h := Chebyshev.psi_le_const_mul_self (x := (P : ℝ)) (Nat.cast_nonneg P)
  simp only [Chebyshev.psi, Nat.floor_natCast] at h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  nlinarith


/-! ### The choice of Vaughan's parameter -/

private theorem floor_facts {a : ℝ} (ha : 1 ≤ a) :
    1 ≤ ⌊a⌋₊ ∧ (⌊a⌋₊ : ℝ) ≤ a ∧ a / 2 ≤ ⌊a⌋₊ := by
  have h1 : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa using ha)
  have h2 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le (by linarith)
  have h3 := Nat.lt_floor_add_one a
  have h4 : (1 : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast h1
  exact ⟨h1, h2, by linarith⟩

/-- **Choice of Vaughan's parameter.** For natural numbers $1 \le Q \le x$ with $x \ge 2$ there is a
natural number $W \ge 1$ with $W^2 \le x$ such that, writing
$R = x + x^{5/6} Q + x^{1/2} Q^2$,
$$Q^{5/2} W \le 2R, \qquad Q x^{1/2} W \le 2R, \qquad Q^2 x^2 \le 2 R^2 W.$$
One takes $W = \lfloor x^{1/3} \rfloor$ if $Q \le x^{1/3}$ and $W = \lfloor (x/Q)^{1/2} \rfloor$
otherwise.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28 (the choice of
$U = V$ in Vaughan's identity). -/
private theorem exists_vaughan_parameter {Q x : ℕ} (hQ : 1 ≤ Q) (hQx : Q ≤ x) (hx : 2 ≤ x) :
    ∃ W : ℕ, 1 ≤ W ∧ W * W ≤ x ∧
      (Q : ℝ) ^ 2 * Real.sqrt Q * W ≤
        2 * ((x : ℝ) + (x : ℝ) ^ ((5 : ℝ) / 6) * Q + Real.sqrt x * (Q : ℝ) ^ 2) ∧
      (Q : ℝ) * Real.sqrt x * W ≤
        2 * ((x : ℝ) + (x : ℝ) ^ ((5 : ℝ) / 6) * Q + Real.sqrt x * (Q : ℝ) ^ 2) ∧
      (Q : ℝ) ^ 2 * (x : ℝ) ^ 2 ≤
        2 * ((x : ℝ) + (x : ℝ) ^ ((5 : ℝ) / 6) * Q + Real.sqrt x * (Q : ℝ) ^ 2) ^ 2 * W := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  set s : ℝ := (x : ℝ) ^ ((1 : ℝ) / 6) with hsdef
  have hs1 : 1 ≤ s := Real.one_le_rpow hx1 (by norm_num)
  have hs6 : (x : ℝ) = s ^ 6 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hs5 : (x : ℝ) ^ ((5 : ℝ) / 6) = s ^ 5 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hs3 : Real.sqrt x = s ^ 3 := by
    rw [hs6, show s ^ 6 = (s ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set p : ℝ := Real.sqrt Q with hpdef
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hp2 : (Q : ℝ) = p ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hp1 : 1 ≤ p := Real.one_le_sqrt.mpr hQ1
  have hQx' : p ^ 2 ≤ s ^ 6 := by rw [← hp2, ← hs6]; exact_mod_cast hQx
  rw [hs5, hs3, hp2, hs6]
  have hs0 : 0 ≤ s := by linarith
  have hp0 : 0 ≤ p := by linarith
  set R := s ^ 6 + s ^ 5 * p ^ 2 + s ^ 3 * (p ^ 2) ^ 2 with hR
  have hR1 : s ^ 5 * p ^ 2 ≤ R := by have : 0 ≤ s ^ 6 := by positivity
                                     have : 0 ≤ s ^ 3 * (p ^ 2) ^ 2 := by positivity
                                     linarith
  have hR2 : s ^ 3 * p ^ 4 ≤ R := by have : 0 ≤ s ^ 6 := by positivity
                                     have : 0 ≤ s ^ 5 * p ^ 2 := by positivity
                                     nlinarith
  have hR0 : 0 ≤ R := by positivity
  by_cases hA : p ≤ s
  · -- small moduli: `W = ⌊x^{1/3}⌋`
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    obtain ⟨hW1, hWle, hWge⟩ := floor_facts hs2
    set W := ⌊s ^ 2⌋₊
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    refine ⟨W, hW1, ?_, ?_, ?_, ?_⟩
    · have h : (W : ℝ) * W ≤ x := by
        rw [hs6]
        calc (W : ℝ) * W ≤ s ^ 2 * s ^ 2 := mul_le_mul hWle hWle hW0 (by positivity)
          _ ≤ s ^ 6 := by nlinarith [pow_le_pow_right₀ hs1 (show 4 ≤ 6 by norm_num)]
      exact_mod_cast h
    · calc (p ^ 2) ^ 2 * p * W ≤ p ^ 4 * s * s ^ 2 := by
            rw [show (p ^ 2) ^ 2 = p ^ 4 by ring]; gcongr
        _ = s ^ 3 * p ^ 4 := by ring
        _ ≤ 2 * R := by linarith
    · calc p ^ 2 * s ^ 3 * W ≤ p ^ 2 * s ^ 3 * s ^ 2 := by gcongr
        _ = s ^ 5 * p ^ 2 := by ring
        _ ≤ 2 * R := by linarith
    · have h1 : (s ^ 5 * p ^ 2) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR1 2
      calc (p ^ 2) ^ 2 * (s ^ 6) ^ 2 = 2 * (s ^ 5 * p ^ 2) ^ 2 * (s ^ 2 / 2) := by ring
        _ ≤ 2 * R ^ 2 * W := by gcongr
  · -- large moduli: `W = ⌊(x / Q)^{1/2}⌋`
    rw [not_le] at hA
    have hpos : 0 < p := by linarith
    have hw1 : 1 ≤ s ^ 3 / p := by
      have hps : p ≤ s ^ 3 := (pow_le_pow_iff_left₀ hp0 (by positivity) two_ne_zero).1
        (by rw [← pow_mul]; exact hQx')
      rw [le_div_iff₀ hpos, one_mul]
      exact hps
    obtain ⟨hW1, hWle, hWge⟩ := floor_facts hw1
    set W := ⌊s ^ 3 / p⌋₊
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    have hWle' : p * W ≤ s ^ 3 := by
      have := mul_le_mul_of_nonneg_left hWle hp0
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    have hWge' : s ^ 3 ≤ 2 * p * W := by
      have := mul_le_mul_of_nonneg_left hWge (show 0 ≤ 2 * p by positivity)
      rwa [show 2 * p * (s ^ 3 / p / 2) = s ^ 3 by field_simp] at this
    refine ⟨W, hW1, ?_, ?_, ?_, ?_⟩
    · have h : (W : ℝ) * W ≤ x := by
        rw [hs6]
        have h1 : (p * W) * (p * W) ≤ s ^ 3 * s ^ 3 :=
          mul_le_mul hWle' hWle' (by positivity) (by positivity)
        have h2 : (W : ℝ) * W ≤ p ^ 2 * (W * W) := by nlinarith
        nlinarith
      exact_mod_cast h
    · calc (p ^ 2) ^ 2 * p * W = p ^ 4 * (p * W) := by ring
        _ ≤ p ^ 4 * s ^ 3 := by gcongr
        _ ≤ 2 * R := by linarith
    · calc p ^ 2 * s ^ 3 * W = p * s ^ 3 * (p * W) := by ring
        _ ≤ p * s ^ 3 * s ^ 3 := by gcongr
        _ ≤ p * s ^ 3 * s ^ 3 * (p / s) := by
            rw [le_mul_iff_one_le_right (by positivity), one_le_div (by linarith)]; exact hA.le
        _ = s ^ 5 * p ^ 2 := by field_simp
        _ ≤ 2 * R := by linarith
    · have h1 : (s ^ 3 * p ^ 4) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR2 2
      have h3 : s ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ hs0 hA.le 3
      calc (p ^ 2) ^ 2 * (s ^ 6) ^ 2 = p ^ 4 * s ^ 9 * s ^ 3 := by ring
        _ ≤ p ^ 4 * s ^ 9 * (2 * p * W) := by gcongr
        _ = 2 * (s ^ 3 * p ^ 4) ^ 2 * W * (s ^ 3 / p ^ 3) := by field_simp
        _ ≤ 2 * (s ^ 3 * p ^ 4) ^ 2 * W * 1 := by
            gcongr; rw [div_le_one (by positivity)]; exact h3
        _ ≤ 2 * R ^ 2 * W := by rw [mul_one]; gcongr

/-! ### Dyadic blocks of the bilinear sums -/

/-- **Dyadic end points.** The $k$-th end point $\min(2^k W, A)$ of the dyadic decomposition of
the interval $(W, A]$. -/
private def dyadicEnd (W A k : ℕ) : ℕ := min (2 ^ k * W) A

/-- **Dyadic block length.** The length `dyadicEnd W A (k + 1) - dyadicEnd W A k` of the $k$-th
block of the dyadic decomposition of $(W, A]$. -/
private def dyadicLen (W A k : ℕ) : ℕ := dyadicEnd W A (k + 1) - dyadicEnd W A k

/-- The dyadic end points `dyadicEnd W A k` are monotone in $k$. -/
private theorem dyadicEnd_mono (W A : ℕ) : Monotone (dyadicEnd W A) := fun k k' hk =>
  min_le_min_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk))

/-- If $W \le A$, the first dyadic end point is $W$. -/
private theorem dyadicEnd_zero {W A : ℕ} (h : W ≤ A) : dyadicEnd W A 0 = W := by
  simp [dyadicEnd, h]

/-- If $A \le 2^K W$, the $K$-th dyadic end point is $A$. -/
private theorem dyadicEnd_of_le {W A K : ℕ} (h : A ≤ 2 ^ K * W) : dyadicEnd W A K = A :=
  min_eq_right h

/-- If $W \le A$, every dyadic end point is at least $W$. -/
private theorem le_dyadicEnd {W A : ℕ} (h : W ≤ A) (k : ℕ) : W ≤ dyadicEnd W A k :=
  (dyadicEnd_zero h).symm.le.trans (dyadicEnd_mono W A (Nat.zero_le k))

/-- Every dyadic end point is at most $A$. -/
private theorem dyadicEnd_le (W A k : ℕ) : dyadicEnd W A k ≤ A := min_le_right _ _

/-- The $k$-th dyadic block ends at the $(k+1)$-th end point. -/
private theorem dyadicEnd_add_dyadicLen (W A k : ℕ) :
    dyadicEnd W A k + dyadicLen W A k = dyadicEnd W A (k + 1) :=
  Nat.add_sub_cancel' (dyadicEnd_mono W A (Nat.le_succ k))

/-- The $k$-th dyadic block is no longer than its left end point:
$\min(2^{k+1} W, A) - \min(2^k W, A) \le \min(2^k W, A)$. -/
private theorem dyadicLen_le (W A k : ℕ) : dyadicLen W A k ≤ dyadicEnd W A k := by
  have h : 2 ^ (k + 1) * W = 2 * (2 ^ k * W) := by rw [pow_succ]; ring
  simp only [dyadicLen, dyadicEnd, h]
  omega

/-- **Dyadic decomposition of a sum.** Summing over the first $K$ dyadic blocks is summing over
$(\min(W, A), \min(2^K W, A)]$. -/
private theorem sum_range_sum_dyadic {M : Type*} [AddCommMonoid M] (W A : ℕ) (H : ℕ → M) (K : ℕ) :
    ∑ k ∈ range K, ∑ m ∈ Ioc (dyadicEnd W A k) (dyadicEnd W A k + dyadicLen W A k), H m =
      ∑ m ∈ Ioc (dyadicEnd W A 0) (dyadicEnd W A K), H m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, dyadicEnd_add_dyadicLen,
      sum_Ioc_consecutive H (dyadicEnd_mono W A (Nat.zero_le K))
        (dyadicEnd_mono W A (Nat.le_succ K))]

private theorem sum_ite_congr_of_mem_iff {M : Type*} [AddCommMonoid M] (s t : Finset ℕ) (y c : ℕ)
    (f : ℕ → M) (h : ∀ n, c * n ≤ y → (n ∈ s ↔ n ∈ t)) :
    ∑ n ∈ s, (if c * n ≤ y then f n else 0) = ∑ n ∈ t, (if c * n ≤ y then f n else 0) := by
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext n
  simp only [mem_filter]
  constructor
  · rintro ⟨hn, hc⟩; exact ⟨(h n hc).1 hn, hc⟩
  · rintro ⟨hn, hc⟩; exact ⟨(h n hc).2 hn, hc⟩

private theorem sum_sum_ite_congr_of_mem_iff {M : Type*} [AddCommMonoid M] (s t s' t' : Finset ℕ)
    (y : ℕ) (f : ℕ → ℕ → M)
    (h : ∀ m n, m * n ≤ y → (m ∈ s ∧ n ∈ t ↔ m ∈ s' ∧ n ∈ t')) :
    ∑ m ∈ s, ∑ n ∈ t, (if m * n ≤ y then f m n else 0) =
      ∑ m ∈ s', ∑ n ∈ t', (if m * n ≤ y then f m n else 0) := by
  rw [← sum_product' (f := fun m n => if m * n ≤ y then f m n else 0),
    ← sum_product' (f := fun m n => if m * n ≤ y then f m n else 0), ← sum_filter,
    ← sum_filter]
  congr 1
  ext ⟨m, n⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨hn, hc⟩; exact ⟨(h m n hc).1 hn, hc⟩
  · rintro ⟨hn, hc⟩; exact ⟨(h m n hc).2 hn, hc⟩

/-- **Type I dyadic block.** For a character $\chi$ and natural numbers $W, x, y, k$, the bilinear
form $\sum_{t \in (T_k, T_{k+1}]} \sum_{0 < r \le x/T_k,\ tr \le y} a_W(t) \chi(tr)$ with
$T_k = \min(2^k W, W^2)$ (`dyadicEnd W (W * W) k`) and $a_W$ the coefficient
`vaughanTypeICoeff`. -/
private noncomputable def typeOneBlock {q : ℕ} (χ : DirichletCharacter ℂ q) (W x y k : ℕ) : ℂ :=
  ∑ t ∈ Ioc (dyadicEnd W (W * W) k) (dyadicEnd W (W * W) k + dyadicLen W (W * W) k),
    ∑ r ∈ Ioc 0 (0 + x / dyadicEnd W (W * W) k),
      if t * r ≤ y then (vaughanTypeICoeff W t : ℂ) * 1 * χ (t * r) else 0

/-- **Type II dyadic block.** For a character $\chi$ and natural numbers $W, x, y, k$, the bilinear
form $\sum_{m \in (M_k, M_{k+1}]} \sum_{W < n \le x/M_k,\ mn \le y} c_W(m) \Lambda(n) \chi(mn)$
with $M_k = \min(2^k W, x/W)$ (`dyadicEnd W (x / W) k`) and $c_W$ the coefficient
`vaughanTypeIICoeff`. -/
private noncomputable def typeTwoBlock {q : ℕ} (χ : DirichletCharacter ℂ q) (W x y k : ℕ) : ℂ :=
  ∑ m ∈ Ioc (dyadicEnd W (x / W) k) (dyadicEnd W (x / W) k + dyadicLen W (x / W) k),
    ∑ n ∈ Ioc W (W + (x / dyadicEnd W (x / W) k - W)),
      if m * n ≤ y then (vaughanTypeIICoeff W m : ℂ) * (Λ n : ℂ) * χ (m * n) else 0

/-- **Dyadic decomposition of the large Type I range.** If $y \le x$, $W \ge 1$ and
$W^2 \le 2^K W$, the part $W < t \le W^2$ of the third sum in Vaughan's identity is the sum of
the Type I dyadic blocks `typeOneBlock χ W x y k` over $k < K$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28 (the sum $S_3$). -/
private theorem vaughan_third_large_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {x y W K : ℕ}
    (hy : y ≤ x) (hW : 1 ≤ W) (hK : W * W ≤ 2 ^ K * W) :
    ∑ t ∈ Ioc W (W * W), ∑ r ∈ Ioc 0 y,
        (if t * r ≤ y then (vaughanTypeICoeff W t : ℂ) * χ t * χ r else 0) =
      ∑ k ∈ range K, typeOneBlock χ W x y k := by
  simp only [typeOneBlock]
  have hWW : W ≤ W * W := Nat.le_mul_of_pos_left W hW
  have hinner : ∀ k, ∀ t ∈ Ioc (dyadicEnd W (W * W) k)
      (dyadicEnd W (W * W) k + dyadicLen W (W * W) k),
      ∑ r ∈ Ioc 0 (0 + x / dyadicEnd W (W * W) k),
          (if t * r ≤ y then (vaughanTypeICoeff W t : ℂ) * 1 * χ (t * r) else 0) =
        ∑ r ∈ Ioc 0 y, (if t * r ≤ y then (vaughanTypeICoeff W t : ℂ) * χ t * χ r else 0) := by
    intro k t ht
    have hg : W ≤ dyadicEnd W (W * W) k := le_dyadicEnd hWW k
    have htg : dyadicEnd W (W * W) k < t := (mem_Ioc.mp ht).1
    rw [sum_ite_congr_of_mem_iff _ (Ioc 0 y) y t]
    · refine sum_congr rfl fun r _ => ?_
      split_ifs <;> simp [map_mul, mul_assoc]
    · intro r hr
      simp only [mem_Ioc, zero_add, Nat.le_div_iff_mul_le (by omega : 0 < dyadicEnd W (W * W) k)]
      constructor
      · rintro ⟨h0, -⟩; exact ⟨h0, by nlinarith⟩
      · rintro ⟨h0, -⟩; exact ⟨h0, by nlinarith⟩
  rw [sum_congr rfl fun k _ => sum_congr rfl (hinner k), sum_range_sum_dyadic,
    dyadicEnd_zero hWW, dyadicEnd_of_le hK]

/-- **Dyadic decomposition of the Type II sum.** If $y \le x$, $W \ge 1$, $W^2 \le x$ and
$x/W \le 2^K W$, the fourth sum in Vaughan's identity is the sum of the Type II dyadic blocks
`typeTwoBlock χ W x y k` over $k < K$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28 (the sum $S_4$). -/
private theorem vaughan_fourth_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {x y W K : ℕ} (hy : y ≤ x)
    (hW : 1 ≤ W) (hWx : W * W ≤ x) (hK : x / W ≤ 2 ^ K * W) :
    ∑ m ∈ Ioc W y, ∑ n ∈ Ioc W y,
        (if m * n ≤ y then (vaughanTypeIICoeff W m : ℂ) * (Λ n : ℂ) * χ m * χ n else 0) =
      ∑ k ∈ range K, typeTwoBlock χ W x y k := by
  simp only [typeTwoBlock]
  have hWxW : W ≤ x / W := (Nat.le_div_iff_mul_le (by omega)).2 hWx
  have hinner : ∀ k, ∀ m ∈ Ioc (dyadicEnd W (x / W) k)
      (dyadicEnd W (x / W) k + dyadicLen W (x / W) k),
      ∑ n ∈ Ioc W (W + (x / dyadicEnd W (x / W) k - W)),
          (if m * n ≤ y then (vaughanTypeIICoeff W m : ℂ) * (Λ n : ℂ) * χ (m * n) else 0) =
        ∑ n ∈ Ioc W x,
          (if m * n ≤ y then (vaughanTypeIICoeff W m : ℂ) * (Λ n : ℂ) * χ m * χ n else 0) := by
    intro k m hm
    have hg : W ≤ dyadicEnd W (x / W) k := le_dyadicEnd hWxW k
    have hmg : dyadicEnd W (x / W) k < m := (mem_Ioc.mp hm).1
    rw [sum_ite_congr_of_mem_iff _ (Ioc W x) y m]
    · refine sum_congr rfl fun r _ => ?_
      split_ifs <;> simp [map_mul, mul_assoc]
    · intro n hn
      have h1 : n ≤ x := by nlinarith
      have h2 : n ≤ x / dyadicEnd W (x / W) k :=
        (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
      simp only [mem_Ioc]
      omega
  rw [sum_congr rfl fun k _ => sum_congr rfl (hinner k), sum_range_sum_dyadic,
    dyadicEnd_zero hWxW, dyadicEnd_of_le hK]
  refine sum_sum_ite_congr_of_mem_iff _ _ _ _ y _ fun m n hmn => ?_
  simp only [mem_Ioc]
  constructor
  · rintro ⟨⟨h1, -⟩, h3, -⟩
    exact ⟨⟨h1, (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)⟩, h3, by nlinarith⟩
  · rintro ⟨⟨h1, -⟩, h3, -⟩
    exact ⟨⟨h1, by nlinarith⟩, h3, by nlinarith⟩


private theorem block_aux {M N g x Q S A B α β : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hg : 0 < g)
    (hMg : M ≤ g) (hNg : N ≤ x / g) (hMN : M + N ≤ S) (hA : 0 ≤ A) (hAα : A ≤ α * g)
    (hB : 0 ≤ B) (hBβ : B ≤ β * (x / g)) (hα : 0 ≤ α) :
    (M + 2 * Q ^ 2) * (N + 2 * Q ^ 2) * A * B ≤
      α * β * (x * (x + 2 * Q ^ 2 * S + 4 * Q ^ 4)) := by
  have hxg : 0 ≤ x / g := hN.trans hNg
  have hx : 0 ≤ x := by
    have := mul_nonneg hxg hg.le
    rwa [div_mul_cancel₀ x hg.ne'] at this
  have h1 : M * N ≤ x := by
    calc M * N ≤ g * (x / g) := mul_le_mul hMg hNg hN hg.le
      _ = x := by field_simp
  have hQ : 0 ≤ Q ^ 2 := sq_nonneg Q
  have h2 : (M + 2 * Q ^ 2) * (N + 2 * Q ^ 2) ≤ x + 2 * Q ^ 2 * S + 4 * Q ^ 4 := by
    nlinarith
  have h3 : A * B ≤ α * β * x := by
    calc A * B ≤ (α * g) * (β * (x / g)) := mul_le_mul hAα hBβ hB (by positivity)
      _ = α * β * x := by field_simp
  calc (M + 2 * Q ^ 2) * (N + 2 * Q ^ 2) * A * B
      = ((M + 2 * Q ^ 2) * (N + 2 * Q ^ 2)) * (A * B) := by ring
    _ ≤ (x + 2 * Q ^ 2 * S + 4 * Q ^ 4) * (α * β * x) :=
        mul_le_mul h2 h3 (mul_nonneg hA hB) (by nlinarith)
    _ = _ := by ring

open Classical in
/-- **Type I dyadic blocks.** Under the maximal bilinear large-sieve bound with constant $C$, for
$1 \le Q \le x$, $x \ge 2$, $W \ge 1$ with $W^2 \le x$ and cut-offs $Y(q, \chi) \le x$,
$$\sum_{q \le Q} \frac{q}{\varphi(q)} \sideset{}{^*}\sum_{\chi \bmod q}
|B^{I}_k(q, \chi)| \le C (\log x)^2 \sqrt{x \bigl(x + 2Q^2 (W^2 + 2x/W) + 4Q^4\bigr)}
+ x \log x$$
for the $k$-th Type I block $B^I_k$ (`typeOneBlock`).

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28 (the sum $S_3$). -/
private theorem sum_norm_typeOne_block_le {C : ℝ} (hC : 0 < C) (hbil : BilinearMaximalBound C)
    {Q x W : ℕ} (hQ : 1 ≤ Q) (hQx : Q ≤ x) (hx : 2 ≤ x) (hW : 1 ≤ W) (hWx : W * W ≤ x)
    (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ) (hY : ∀ q χ, Y q χ ≤ x) (k : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖typeOneBlock χ W x (Y q χ) k‖ ≤
      C * Real.log x * (Real.log x * Real.sqrt ((x : ℝ) *
        (x + 2 * (Q : ℝ) ^ 2 * ((W : ℝ) ^ 2 + 2 * x / W) + 4 * (Q : ℝ) ^ 4))) +
        x * Real.log x := by
  simp only [typeOneBlock]
  set g := dyadicEnd W (W * W) k with hgdef
  set M := dyadicLen W (W * W) k with hMdef
  set L := Real.log x with hL
  have hWW : W ≤ W * W := Nat.le_mul_of_pos_left W hW
  have hg1 : W ≤ g := le_dyadicEnd hWW k
  have hgM : g + M ≤ W * W := by
    rw [hgdef, hMdef, dyadicEnd_add_dyadicLen]; exact dyadicEnd_le _ _ _
  have hMg : M ≤ g := dyadicLen_le _ _ _
  have hx0 : (0 : ℝ) < x := by positivity
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg x
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  refine (hbil Q x g M 0 (x / g) hQ hQx hx (by omega) (by simpa using Nat.div_le_self x g)
    (fun t => (vaughanTypeICoeff W t : ℂ)) (fun _ => 1) Y hY).trans ?_
  have ha : ∀ t ∈ Ioc g (g + M), ‖(vaughanTypeICoeff W t : ℂ)‖ ≤ L := by
    intro t ht
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_vaughanTypeICoeff_le W t).trans
      (log_natCast_le_log_natCast ((mem_Ioc.mp ht).2.trans (hgM.trans hWx)))
  have hA : ∑ t ∈ Ioc g (g + M), ‖(vaughanTypeICoeff W t : ℂ)‖ ^ 2 ≤ L ^ 2 * g := by
    calc _ ≤ ∑ t ∈ Ioc g (g + M), L ^ 2 := sum_le_sum fun t ht =>
          pow_le_pow_left₀ (norm_nonneg _) (ha t ht) 2
      _ = M * L ^ 2 := by simp
      _ ≤ g * L ^ 2 := by gcongr
      _ = _ := by ring
  have hA1 : ∑ t ∈ Ioc g (g + M), ‖(vaughanTypeICoeff W t : ℂ)‖ ≤ x * L := by
    calc _ ≤ ∑ t ∈ Ioc g (g + M), L := sum_le_sum ha
      _ = M * L := by simp
      _ ≤ x * L := by gcongr; exact_mod_cast (show M ≤ x by omega)
  have hN : ((x / g : ℕ) : ℝ) ≤ x / g := Nat.cast_div_le
  have hS : (M : ℝ) + ((x / g : ℕ) : ℝ) ≤ (W : ℝ) ^ 2 + 2 * x / W := by
    have h1 : (M : ℝ) ≤ (W : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast (show M ≤ W * W by omega)
    have h2 : (x : ℝ) / g ≤ x / W := div_le_div_of_nonneg_left hx0.le hW0 (by exact_mod_cast hg1)
    have h3 : (x : ℝ) / W ≤ 2 * x / W := by
      rw [mul_div_assoc]; linarith [div_nonneg hx0.le hW0.le]
    linarith
  have hsq := block_aux (Q := (Q : ℝ)) (Nat.cast_nonneg M) (Nat.cast_nonneg (x / g)) hg0
    (by exact_mod_cast hMg) hN hS (sum_nonneg fun _ _ => by positivity) hA
    (B := ((x / g : ℕ) : ℝ)) (Nat.cast_nonneg _) (by rw [one_mul]; exact hN) (sq_nonneg L)
  simp only [norm_one, one_pow, sum_const, Nat.card_Ioc, zero_add, Nat.sub_zero, nsmul_eq_mul,
    mul_one]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · rw [← Real.sqrt_sq hL0, ← Real.sqrt_mul (sq_nonneg L)]
    refine Real.sqrt_le_sqrt (hsq.trans (le_of_eq ?_))
    ring
  · rw [div_le_iff₀ hx0]
    calc _ ≤ (x * L) * x := mul_le_mul hA1 (by exact_mod_cast Nat.div_le_self x g)
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring


open Classical in
/-- **Type II dyadic blocks.** Under the maximal bilinear large-sieve bound with constant $C$, for
$1 \le Q \le x$, $x \ge 2$, $W \ge 1$ with $W^2 \le x$ and cut-offs $Y(q, \chi) \le x$,
$$\sum_{q \le Q} \frac{q}{\varphi(q)} \sideset{}{^*}\sum_{\chi \bmod q}
|B^{II}_k(q, \chi)| \le C \log x \sqrt{12 (1 + \log x)^3 \log x \cdot
x \bigl(x + 2Q^2 (W^2 + 2x/W) + 4Q^4\bigr)} + 6x (1 + \log x)^3$$
for the $k$-th Type II block $B^{II}_k$ (`typeTwoBlock`).

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28 (the sum $S_4$). -/
private theorem sum_norm_typeTwo_block_le {C : ℝ} (hC : 0 < C) (hbil : BilinearMaximalBound C)
    {Q x W : ℕ} (hQ : 1 ≤ Q) (hQx : Q ≤ x) (hx : 2 ≤ x) (hW : 1 ≤ W) (hWx : W * W ≤ x)
    (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ) (hY : ∀ q χ, Y q χ ≤ x) (k : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖typeTwoBlock χ W x (Y q χ) k‖ ≤
      C * Real.log x * Real.sqrt (2 * (1 + Real.log x) ^ 3 * (6 * Real.log x) * ((x : ℝ) *
        (x + 2 * (Q : ℝ) ^ 2 * ((W : ℝ) ^ 2 + 2 * x / W) + 4 * (Q : ℝ) ^ 4))) +
        6 * x * (1 + Real.log x) ^ 3 := by
  simp only [typeTwoBlock]
  set g := dyadicEnd W (x / W) k with hgdef
  set M := dyadicLen W (x / W) k with hMdef
  set L := Real.log x with hL
  have hW0' : 0 < W := by omega
  have hWxW : W ≤ x / W := (Nat.le_div_iff_mul_le hW0').2 hWx
  have hxW : x / W ≤ x := Nat.div_le_self x W
  have hg1 : W ≤ g := le_dyadicEnd hWxW k
  have hgM : g + M ≤ x / W := by
    rw [hgdef, hMdef, dyadicEnd_add_dyadicLen]; exact dyadicEnd_le _ _ _
  have hMg : M ≤ g := dyadicLen_le _ _ _
  have hxg : x / g ≤ x := Nat.div_le_self x g
  have hx0 : (0 : ℝ) < x := by positivity
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg x
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW0'
  refine (hbil Q x g M W (x / g - W) hQ hQx hx (by omega) (by omega)
    (fun m => (vaughanTypeIICoeff W m : ℂ)) (fun n => (Λ n : ℂ)) Y hY).trans ?_
  have hc : ∀ m, ‖(vaughanTypeIICoeff W m : ℂ)‖ ≤ (m.divisors.card : ℝ) := fun m => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_vaughanTypeIICoeff_le W m
  have hΛ : ∀ n, ‖(Λ n : ℂ)‖ = Λ n := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  have hA : ∑ m ∈ Ioc g (g + M), ‖(vaughanTypeIICoeff W m : ℂ)‖ ^ 2 ≤
      (2 * (1 + L) ^ 3) * g := by
    have hlog : Real.log ((g + M : ℕ) : ℝ) ≤ L := log_natCast_le_log_natCast (by omega)
    have hlog0 : 0 ≤ Real.log ((g + M : ℕ) : ℝ) := Real.log_natCast_nonneg _
    calc _ ≤ ∑ m ∈ Ioc g (g + M), ((m.divisors.card : ℝ)) ^ 2 := sum_le_sum fun m _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hc m) 2
      _ ≤ ∑ m ∈ Ioc 0 (g + M), ((m.divisors.card : ℝ)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le g))
            fun _ _ _ => sq_nonneg _
      _ ≤ ((g + M : ℕ) : ℝ) * (1 + Real.log ((g + M : ℕ) : ℝ)) ^ 3 := sum_card_divisors_sq_le _
      _ ≤ (2 * g) * (1 + L) ^ 3 := by
          gcongr
          rw [two_mul]; exact_mod_cast Nat.add_le_add_left hMg g
      _ = _ := by ring
  have hB : ∑ n ∈ Ioc W (W + (x / g - W)), ‖(Λ n : ℂ)‖ ^ 2 ≤ 6 * L * (x / g) := by
    simp_rw [hΛ]
    calc _ ≤ ∑ n ∈ Ioc 0 (x / g), Λ n ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (fun n hn => by simp only [mem_Ioc] at hn ⊢; omega)
            fun _ _ _ => sq_nonneg _
      _ ≤ 6 * L * ((x / g : ℕ) : ℝ) := sum_vonMangoldt_sq_le hxg
      _ ≤ _ := by gcongr; exact Nat.cast_div_le
  have hN : ((x / g - W : ℕ) : ℝ) ≤ x / g :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans Nat.cast_div_le
  have hS : (M : ℝ) + ((x / g - W : ℕ) : ℝ) ≤ (W : ℝ) ^ 2 + 2 * x / W := by
    have h0 : ((x / W : ℕ) : ℝ) ≤ x / W := Nat.cast_div_le
    have h1 : (M : ℝ) ≤ x / W := (Nat.cast_le.mpr (show M ≤ x / W by omega)).trans h0
    have h2 : (x : ℝ) / g ≤ x / W :=
      div_le_div_of_nonneg_left hx0.le hW0 (by exact_mod_cast hg1)
    have h3 : 2 * (x : ℝ) / W = x / W + x / W := by ring
    nlinarith [sq_nonneg (W : ℝ)]
  have hsq := block_aux (Q := (Q : ℝ)) (Nat.cast_nonneg M) (Nat.cast_nonneg _) hg0
    (by exact_mod_cast hMg) hN hS (sum_nonneg fun _ _ => by positivity) hA
    (sum_nonneg fun _ _ => by positivity) hB (by positivity)
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (by positivity)) ?_
  have hA1 : ∑ m ∈ Ioc g (g + M), ‖(vaughanTypeIICoeff W m : ℂ)‖ ≤ x * (1 + L) ^ 3 := by
    calc _ ≤ ∑ m ∈ Ioc g (g + M), (m.divisors.card : ℝ) := sum_le_sum fun m _ => hc m
      _ ≤ ∑ m ∈ Ioc 0 x, (m.divisors.card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (fun m hm => by simp only [mem_Ioc] at hm ⊢; omega)
            fun _ _ _ => by positivity
      _ ≤ ∑ m ∈ Ioc 0 x, ((m.divisors.card : ℝ)) ^ 2 := sum_le_sum fun m _ => by
          exact_mod_cast Nat.le_self_pow (by norm_num) _
      _ ≤ _ := sum_card_divisors_sq_le x
  have hB1 : ∑ n ∈ Ioc W (W + (x / g - W)), ‖(Λ n : ℂ)‖ ≤ 6 * x := by
    simp_rw [hΛ]
    calc _ ≤ ∑ n ∈ Ioc 0 x, Λ n :=
          sum_le_sum_of_subset_of_nonneg (fun n hn => by simp only [mem_Ioc] at hn ⊢; omega)
            fun _ _ _ => vonMangoldt_nonneg
      _ ≤ _ := sum_vonMangoldt_le x
  rw [div_le_iff₀ hx0]
  calc _ ≤ (x * (1 + L) ^ 3) * (6 * x) :=
        mul_le_mul hA1 hB1 (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := by ring

/-! ### Assembly -/

private theorem sq_bound_aux {x Q W R : ℝ} (hx : 0 ≤ x) (hQ : 0 ≤ Q) (hW : 0 < W) (hxR : x ≤ R)
    (hQR : Q ^ 2 * Real.sqrt x ≤ R) (h4 : Q * Real.sqrt x * W ≤ 2 * R)
    (h5 : Q ^ 2 * x ^ 2 ≤ 2 * R ^ 2 * W) :
    x * (x + 2 * Q ^ 2 * (W ^ 2 + 2 * x / W) + 4 * Q ^ 4) ≤ 21 * R ^ 2 := by
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have a1 : x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx hxR 2
  have a2 : Q ^ 2 * x * W ^ 2 ≤ 4 * R ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h4 2
    calc Q ^ 2 * x * W ^ 2 = (Q * Real.sqrt x * W) ^ 2 := by rw [mul_pow, mul_pow, hsx]
      _ ≤ (2 * R) ^ 2 := this
      _ = 4 * R ^ 2 := by ring
  have a3 : Q ^ 2 * x ^ 2 / W ≤ 2 * R ^ 2 := by rw [div_le_iff₀ hW]; exact h5
  have a4 : Q ^ 4 * x ≤ R ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hQR 2
    calc Q ^ 4 * x = (Q ^ 2 * Real.sqrt x) ^ 2 := by rw [mul_pow, hsx]; ring
      _ ≤ R ^ 2 := this
  have heq : x * (x + 2 * Q ^ 2 * (W ^ 2 + 2 * x / W) + 4 * Q ^ 4) =
      x ^ 2 + 2 * (Q ^ 2 * x * W ^ 2) + 4 * (Q ^ 2 * x ^ 2 / W) + 4 * (Q ^ 4 * x) := by
    field_simp; ring
  rw [heq]; linarith

private theorem norm_sum_vonMangoldt_le_six {q : ℕ} (χ : DirichletCharacter ℂ q) {x y : ℕ}
    (hy : y ≤ x) : ‖∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ)‖ ≤ 6 * x := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Ioc 0 y, ‖χ n * (Λ n : ℂ)‖ ≤ ∑ n ∈ Ioc 0 y, Λ n := sum_le_sum fun n _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _)
          vonMangoldt_nonneg).trans (one_mul _).le
    _ ≤ ∑ n ∈ Ioc 0 x, Λ n := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hy)
          fun _ _ _ => vonMangoldt_nonneg
    _ ≤ 6 * x := sum_vonMangoldt_le x

private theorem norm_add_sub_add_add_le (A B C D E : ℂ) :
    ‖A + B - (C + D) + E‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ + ‖E‖ := by
  have h1 := norm_add_le (A + B - (C + D)) E
  have h2 := norm_sub_le (A + B) (C + D)
  have h3 := norm_add_le A B
  have h4 := norm_add_le C D
  linarith

private theorem norm_sum_vonMangoldt_le_blocks {q : ℕ} (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {x y W K : ℕ} (hy : y ≤ x) (hW : 1 ≤ W) (hWx : W * W ≤ x)
    (hK : x < 2 ^ K) :
    ‖∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ)‖ ≤
      W * Real.log x + 2 * (W * (Real.log x * (Real.sqrt q * (1 + Real.log q)))) +
        ∑ k ∈ range K, ‖typeOneBlock χ W x y k‖ + ∑ k ∈ range K, ‖typeTwoBlock χ W x y k‖ := by
  have hWW : W ≤ W * W := Nat.le_mul_of_pos_left W hW
  have hK2 : 2 ^ K ≤ 2 ^ K * W := Nat.le_mul_of_pos_right _ hW
  have hK3 : W * W ≤ 2 ^ K * W := by omega
  have hK4 : x / W ≤ 2 ^ K * W := by have := Nat.div_le_self x W; omega
  have hV := sum_mul_vonMangoldt_eq_vaughan (fun n : ℕ => χ n) (fun m n => by simp [map_mul])
    hW y
  rw [hV, ← sum_Ioc_consecutive _ (Nat.zero_le W) hWW, vaughan_third_large_eq χ hy hW hK3,
    vaughan_fourth_eq χ hy hW hWx hK4]
  refine (norm_add_sub_add_add_le _ _ _ _ _).trans ?_
  have h1 := norm_vaughan_first_le q χ (hWW.trans hWx) y
  have h2 := norm_vaughan_second_le hq χ hχ hy W
  have h3 := norm_vaughan_third_small_le hq χ hχ (hWW.trans hWx) y
  have h4 := norm_sum_le (range K) (fun k => typeOneBlock χ W x y k)
  have h5 := norm_sum_le (range K) (fun k => typeTwoBlock χ W x y k)
  linarith

private theorem sum_mul_sum_sum_comm {ι : ℕ → Type*} (s : Finset ℕ) (w : ℕ → ℝ)
    (t : (q : ℕ) → Finset (ι q)) (K : ℕ) (f : ℕ → (q : ℕ) → ι q → ℝ) :
    ∑ q ∈ s, w q * ∑ χ ∈ t q, ∑ k ∈ range K, f k q χ =
      ∑ k ∈ range K, ∑ q ∈ s, w q * ∑ χ ∈ t q, f k q χ := by
  calc _ = ∑ q ∈ s, ∑ k ∈ range K, w q * ∑ χ ∈ t q, f k q χ :=
        sum_congr rfl fun q _ => by rw [sum_comm, mul_sum]
    _ = _ := sum_comm

open Classical in
private theorem totient_weight_mul_card_le {q : ℕ} (hq : 1 ≤ q) :
    ((q : ℝ) / (q.totient : ℝ)) *
      ((univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℝ) ≤ q := by
  have : NeZero q := ⟨by omega⟩
  have h1 : (univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card ≤
      q.totient := by
    calc _ ≤ univ.card := card_filter_le _ _
      _ = q.totient := by
        rw [card_univ, ← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have h2 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  calc _ ≤ ((q : ℝ) / (q.totient : ℝ)) * q.totient := by gcongr
    _ = q := by field_simp


private theorem sqrt_le_five_mul {E R : ℝ} (hR : 0 ≤ R) (hE : E ≤ 21 * R ^ 2) :
    Real.sqrt E ≤ 5 * R := by
  rw [show (5 * R) = Real.sqrt ((5 * R) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

private theorem sqrt_typeTwo_le {E R L : ℝ} (hL : 1 / 2 ≤ L) (hR : 0 ≤ R) (hE0 : 0 ≤ E)
    (hE : E ≤ 21 * R ^ 2) :
    Real.sqrt (2 * (1 + L) ^ 3 * (6 * L) * E) ≤ 84 * L ^ 2 * R := by
  rw [show (84 * L ^ 2 * R) = Real.sqrt ((84 * L ^ 2 * R) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  have hL0 : 0 ≤ L := by linarith
  have h1 : (1 + L) ^ 3 ≤ (3 * L) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  calc 2 * (1 + L) ^ 3 * (6 * L) * E ≤ 2 * (3 * L) ^ 3 * (6 * L) * (21 * R ^ 2) := by
        gcongr
    _ = 6804 * L ^ 4 * R ^ 2 := by ring
    _ ≤ 7056 * L ^ 4 * R ^ 2 := by gcongr; norm_num
    _ = _ := by ring

private theorem final_arith {C₀ L R x K : ℝ} (hC₀ : 0 ≤ C₀) (hLh : 1 / 2 ≤ L) (hxR : x ≤ R)
    (hKL : K ≤ 3 * L) (hx0 : 0 ≤ x) :
    (6 * x + 6 * R * L * (1 + L)) + K * (C₀ * L * (L * (5 * R)) + x * L) +
        K * (C₀ * L * (84 * L ^ 2 * R) + 6 * x * (1 + L) ^ 3) ≤
      (700 + 300 * C₀) * R * L ^ 4 := by
  have hL0 : 0 ≤ L := by linarith
  have hR0 : 0 ≤ R := hx0.trans hxR
  have hL4 : 1 ≤ 16 * L ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hLh 4]
  have hL2' : L ^ 2 ≤ 4 * L ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hLh 2]
  have hL3 : L ^ 3 ≤ 2 * L ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hLh 3]
  have h1L : 1 + L ≤ 3 * L := by linarith
  have t1 : 6 * x ≤ 96 * (R * L ^ 4) := by nlinarith
  have t2 : 6 * R * L * (1 + L) ≤ 72 * (R * L ^ 4) := by
    have : 6 * R * L * (1 + L) ≤ 6 * R * L * (3 * L) := by gcongr
    nlinarith
  have t3 : K * (C₀ * L * (L * (5 * R)) + x * L) ≤ (30 * C₀ + 12) * (R * L ^ 4) := by
    have hin : 0 ≤ C₀ * L * (L * (5 * R)) + x * L := by positivity
    have h := mul_le_mul_of_nonneg_right hKL hin
    have hxL : x * L ≤ R * L := mul_le_mul_of_nonneg_right hxR hL0
    have e : 3 * L * (C₀ * L * (L * (5 * R)) + x * L) ≤
        15 * C₀ * (R * L ^ 3) + 3 * (R * L ^ 2) := by
      have : 3 * L * (C₀ * L * (L * (5 * R)) + x * L) =
          15 * C₀ * (R * L ^ 3) + 3 * L * (x * L) := by ring
      rw [this]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hL3 (show 0 ≤ 15 * C₀ * R by positivity),
      mul_le_mul_of_nonneg_left hL2' (show 0 ≤ 3 * R by positivity)]
  have t4 : K * (C₀ * L * (84 * L ^ 2 * R) + 6 * x * (1 + L) ^ 3) ≤
      (252 * C₀ + 486) * (R * L ^ 4) := by
    have hin : 0 ≤ C₀ * L * (84 * L ^ 2 * R) + 6 * x * (1 + L) ^ 3 := by positivity
    have h := mul_le_mul_of_nonneg_right hKL hin
    have e : 6 * x * (1 + L) ^ 3 ≤ 6 * R * (27 * L ^ 3) := by
      calc 6 * x * (1 + L) ^ 3 ≤ 6 * R * (3 * L) ^ 3 := by gcongr
        _ = _ := by ring
    have e2 : 3 * L * (C₀ * L * (84 * L ^ 2 * R) + 6 * x * (1 + L) ^ 3) ≤
        252 * C₀ * (R * L ^ 4) + 486 * (R * L ^ 4) := by
      have : 3 * L * (C₀ * L * (84 * L ^ 2 * R) + 6 * x * (1 + L) ^ 3) =
          252 * C₀ * (R * L ^ 4) + 3 * L * (6 * x * (1 + L) ^ 3) := by ring
      rw [this]
      have : 3 * L * (6 * x * (1 + L) ^ 3) ≤ 3 * L * (6 * R * (27 * L ^ 3)) :=
        mul_le_mul_of_nonneg_left e (by positivity)
      nlinarith
    nlinarith
  have hRL : 0 ≤ C₀ * (R * L ^ 4) := by positivity
  nlinarith

open Classical in
/-- **Maximal large-sieve estimate for $\psi(y, \chi)$.** There is an absolute constant
$C > 0$ such that for all natural numbers $1 \le Q \le x$ with $x \ge 2$, and every choice
of natural numbers $Y(q, \chi) \le x$,
$$\sum_{q \le Q} \frac{q}{\varphi(q)} \sideset{}{^*}\sum_{\chi \bmod q}
\Bigl|\sum_{n \le Y(q, \chi)} \chi(n) \Lambda(n)\Bigr| \le
C \bigl(x + x^{5/6} Q + x^{1/2} Q^2\bigr) (\log x)^4,$$
where $\sum^*$ runs over the primitive characters modulo $q$ and $\Lambda$ is the von Mangoldt
function.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28, display (2), which
takes the maximum over $y \le x$ inside the sum and has $(\log Qx)^4$. -/
theorem primitive_psi_maximal : ∃ C : ℝ, 0 < C ∧
    ∀ (Q x : ℕ), 1 ≤ Q → Q ≤ x → 2 ≤ x →
    ∀ (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ), (∀ q χ, Y q χ ≤ x) →
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Finset.Ioc 0 (Y q χ), χ n * (Λ n : ℂ)‖ ≤
        C * ((x : ℝ) + (x : ℝ) ^ ((5 : ℝ) / 6) * Q + Real.sqrt x * (Q : ℝ) ^ 2) *
          Real.log x ^ 4 := by
  obtain ⟨C₀, hC₀, hbil⟩ := bilinear_maximal_largeSieve
  refine ⟨700 + 300 * C₀, by positivity, ?_⟩
  intro Q x hQ hQx hx Y hY
  obtain ⟨W, hW1, hWx, h3, h4, h5⟩ := exists_vaughan_parameter hQ hQx hx
  set R := (x : ℝ) + (x : ℝ) ^ ((5 : ℝ) / 6) * Q + Real.sqrt x * (Q : ℝ) ^ 2 with hR
  set L := Real.log x with hL
  set K := Nat.log 2 x + 1 with hKdef
  have hKx : x < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) x
  have hx0 : (0 : ℝ) < x := by positivity
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlog2 := Real.log_two_gt_d9
  have hLh : 1 / 2 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hxR : (x : ℝ) ≤ R := by
    have : 0 ≤ (x : ℝ) ^ ((5 : ℝ) / 6) * Q := by positivity
    have : 0 ≤ Real.sqrt x * (Q : ℝ) ^ 2 := by positivity
    linarith
  have hQR : (Q : ℝ) ^ 2 * Real.sqrt x ≤ R := by
    have : 0 ≤ (x : ℝ) ^ ((5 : ℝ) / 6) * Q := by positivity
    linarith
  have hR0 : 0 ≤ R := hx0.le.trans hxR
  have hKL : (K : ℝ) ≤ 3 * L := by
    have hpow : ((2 : ℝ) ^ Nat.log 2 x) ≤ x := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
    have hlog : (Nat.log 2 x : ℝ) * Real.log 2 ≤ L := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hK' : (K : ℝ) = Nat.log 2 x + 1 := by rw [hKdef]; push_cast; ring
    rw [hK']
    nlinarith
  have hE : (x : ℝ) * (x + 2 * (Q : ℝ) ^ 2 * ((W : ℝ) ^ 2 + 2 * x / W) + 4 * (Q : ℝ) ^ 4) ≤
      21 * R ^ 2 := sq_bound_aux hx0.le hQ0 hW0 hxR hQR h4 h5
  -- the pointwise bound
  set F : ℕ → ℝ := fun q =>
    (if q = 1 then 6 * (x : ℝ) else 0) + 3 * W * L * (Real.sqrt Q * (1 + L)) with hF
  have hF0 : ∀ q, 0 ≤ F q := fun q => by
    simp only [hF]; split_ifs <;> positivity
  have hpt : ∀ q ∈ Icc 1 Q, ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ‖∑ n ∈ Ioc 0 (Y q χ), χ n * (Λ n : ℂ)‖ ≤
        F q + ∑ k ∈ range K, ‖typeOneBlock χ W x (Y q χ) k‖ +
          ∑ k ∈ range K, ‖typeTwoBlock χ W x (Y q χ) k‖ := by
    intro q hq χ hχ
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (mem_Icc.mp hq).2
    have hb1 : 0 ≤ ∑ k ∈ range K, ‖typeOneBlock χ W x (Y q χ) k‖ :=
      sum_nonneg fun _ _ => norm_nonneg _
    have hb2 : 0 ≤ ∑ k ∈ range K, ‖typeTwoBlock χ W x (Y q χ) k‖ :=
      sum_nonneg fun _ _ => norm_nonneg _
    have hc : 0 ≤ 3 * W * L * (Real.sqrt Q * (1 + L)) := by positivity
    rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · have hq1' : q = 1 := by omega
      have := norm_sum_vonMangoldt_le_six χ (hY q χ)
      simp only [hF, hq1', ite_true]
      subst hq1'
      linarith
    · refine (norm_sum_vonMangoldt_le_blocks hq2 χ hχ (hY q χ) hW1 hWx hKx).trans ?_
      have hq2' : q ≠ 1 := by omega
      simp only [hF, hq2', ite_false, zero_add]
      have hsq : Real.sqrt q ≤ Real.sqrt Q := Real.sqrt_le_sqrt (by exact_mod_cast hqQ)
      have hlq : Real.log q ≤ L := log_natCast_le_log_natCast (hqQ.trans hQx)
      have hlq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
      have hsq1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast hq1)
      have hPV : Real.sqrt q * (1 + Real.log q) ≤ Real.sqrt Q * (1 + L) :=
        mul_le_mul hsq (by linarith) (by linarith) (by positivity)
      have hPV1 : 1 ≤ Real.sqrt q * (1 + Real.log q) := by nlinarith
      have hWL : 0 ≤ (W : ℝ) * L := by positivity
      have e1 : (W : ℝ) * L ≤ W * L * (Real.sqrt Q * (1 + L)) := by
        nlinarith [mul_le_mul_of_nonneg_left (hPV1.trans hPV) hWL]
      have e2 : (W : ℝ) * (L * (Real.sqrt q * (1 + Real.log q))) ≤
          W * L * (Real.sqrt Q * (1 + L)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hPV hWL
      linarith
  -- summing the pointwise bound
  have hw : ∀ q ∈ Icc 1 Q, 0 ≤ (q : ℝ) / (q.totient : ℝ) := fun q _ => by positivity
  calc ∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc 0 (Y q χ), χ n * (Λ n : ℂ)‖
      ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          (F q + ∑ k ∈ range K, ‖typeOneBlock χ W x (Y q χ) k‖ +
            ∑ k ∈ range K, ‖typeTwoBlock χ W x (Y q χ) k‖) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (sum_le_sum fun χ hχ => hpt q hq χ (mem_filter.mp hχ).2) (hw q hq)
    _ = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, F q +
        ∑ k ∈ range K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ‖typeOneBlock χ W x (Y q χ) k‖ +
        ∑ k ∈ range K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
            ‖typeTwoBlock χ W x (Y q χ) k‖ := by
        rw [← sum_mul_sum_sum_comm, ← sum_mul_sum_sum_comm, ← sum_add_distrib,
          ← sum_add_distrib]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_add_distrib, sum_add_distrib, mul_add, mul_add]
    _ ≤ (6 * x + 6 * R * L * (1 + L)) +
        K * (C₀ * L * (L * (5 * R)) + x * L) +
        K * (C₀ * L * (84 * L ^ 2 * R) + 6 * x * (1 + L) ^ 3) := by
        gcongr ?_ + ?_ + ?_
        · -- the single sums
          calc ∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
                ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, F q
              ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) * F q := sum_le_sum fun q hq => by
                rw [sum_const, nsmul_eq_mul, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right
                  (totient_weight_mul_card_le (mem_Icc.mp hq).1) (hF0 q)
            _ = 6 * x + (∑ q ∈ Icc 1 Q, (q : ℝ)) * (3 * W * L * (Real.sqrt Q * (1 + L))) := by
                simp only [hF, mul_add, sum_add_distrib, mul_ite, mul_zero, ← sum_mul]
                rw [sum_ite_eq' (Icc 1 Q) 1]
                simp only [mem_Icc, le_refl, true_and, hQ, ite_true]
                push_cast; ring
            _ ≤ 6 * x + ((Q : ℝ) * Q) * (3 * W * L * (Real.sqrt Q * (1 + L))) := by
                gcongr
                calc ∑ q ∈ Icc 1 Q, (q : ℝ) ≤ (Icc 1 Q).card • (Q : ℝ) :=
                      sum_le_card_nsmul _ _ _ fun q hq => by
                        exact_mod_cast (mem_Icc.mp hq).2
                  _ = (Q : ℝ) * Q := by simp
            _ = 6 * x + 3 * L * (1 + L) * ((Q : ℝ) ^ 2 * Real.sqrt Q * W) := by ring
            _ ≤ 6 * x + 3 * L * (1 + L) * (2 * R) := by gcongr
            _ = 6 * x + 6 * R * L * (1 + L) := by ring
        · calc _ ≤ ∑ k ∈ range K, (C₀ * L * (L * (5 * R)) + x * L) := sum_le_sum fun k _ =>
                (sum_norm_typeOne_block_le hC₀ hbil hQ hQx hx hW1 hWx Y hY k).trans
                  (by gcongr; exact sqrt_le_five_mul hR0 hE)
            _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
        · calc _ ≤ ∑ k ∈ range K, (C₀ * L * (84 * L ^ 2 * R) + 6 * x * (1 + L) ^ 3) :=
                sum_le_sum fun k _ =>
                (sum_norm_typeTwo_block_le hC₀ hbil hQ hQx hx hW1 hWx Y hY k).trans
                  (by gcongr; exact sqrt_typeTwo_le hLh hR0 (by positivity) hE)
            _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (700 + 300 * C₀) * R * L ^ 4 :=
        final_arith hC₀.le hLh hxR hKL hx0.le

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
