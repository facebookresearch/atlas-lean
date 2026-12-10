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
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.KeyEstimateParameters
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.TypeOne
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.TypeTwo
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
inequality (`TypeOne`), and averages the bilinear sums, cut into dyadic blocks, with the maximal
bilinear large sieve (`TypeTwo`); the modulus $q = 1$ is bounded by Chebyshev's estimate.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open ArithmeticFunction Finset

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
  have hV := vaughan_identity (fun n : ℕ => χ n) (fun m n => by simp [map_mul]) hW y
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
  obtain ⟨C₀, hC₀, hbil⟩ := exists_bilinearMaximalBound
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
