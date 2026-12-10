/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.Vaughan
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.BilinearMaximal
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.TypeOne

/-!
# Bilinear sums in the key estimate of the Bombieri–Vinogradov theorem

The large range $W < t \le W^2$ of the Type I sum and the Type II sum of Vaughan's identity are
cut into dyadic blocks whose ranges do not depend on the character, and each block is bounded on
average over primitive characters by the maximal bilinear large sieve.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 28.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

/-- **Dyadic end points.** The $k$-th end point $\min(2^k W, A)$ of the dyadic decomposition of
the interval $(W, A]$. -/
def dyadicEnd (W A k : ℕ) : ℕ := min (2 ^ k * W) A

/-- **Dyadic block length.** The length `dyadicEnd W A (k + 1) - dyadicEnd W A k` of the $k$-th
block of the dyadic decomposition of $(W, A]$. -/
def dyadicLen (W A k : ℕ) : ℕ := dyadicEnd W A (k + 1) - dyadicEnd W A k

/-- The dyadic end points `dyadicEnd W A k` are monotone in $k$. -/
theorem dyadicEnd_mono (W A : ℕ) : Monotone (dyadicEnd W A) := fun k k' hk =>
  min_le_min_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk))

/-- If $W \le A$, the first dyadic end point is $W$. -/
theorem dyadicEnd_zero {W A : ℕ} (h : W ≤ A) : dyadicEnd W A 0 = W := by
  simp [dyadicEnd, h]

/-- If $A \le 2^K W$, the $K$-th dyadic end point is $A$. -/
theorem dyadicEnd_of_le {W A K : ℕ} (h : A ≤ 2 ^ K * W) : dyadicEnd W A K = A :=
  min_eq_right h

/-- If $W \le A$, every dyadic end point is at least $W$. -/
theorem le_dyadicEnd {W A : ℕ} (h : W ≤ A) (k : ℕ) : W ≤ dyadicEnd W A k :=
  (dyadicEnd_zero h).symm.le.trans (dyadicEnd_mono W A (Nat.zero_le k))

/-- Every dyadic end point is at most $A$. -/
theorem dyadicEnd_le (W A k : ℕ) : dyadicEnd W A k ≤ A := min_le_right _ _

/-- The $k$-th dyadic block ends at the $(k+1)$-th end point. -/
theorem dyadicEnd_add_dyadicLen (W A k : ℕ) :
    dyadicEnd W A k + dyadicLen W A k = dyadicEnd W A (k + 1) :=
  Nat.add_sub_cancel' (dyadicEnd_mono W A (Nat.le_succ k))

/-- The $k$-th dyadic block is no longer than its left end point:
$\min(2^{k+1} W, A) - \min(2^k W, A) \le \min(2^k W, A)$. -/
theorem dyadicLen_le (W A k : ℕ) : dyadicLen W A k ≤ dyadicEnd W A k := by
  have h : 2 ^ (k + 1) * W = 2 * (2 ^ k * W) := by rw [pow_succ]; ring
  simp only [dyadicLen, dyadicEnd, h]
  omega

/-- **Dyadic decomposition of a sum.** Summing over the first $K$ dyadic blocks is summing over
$(\min(W, A), \min(2^K W, A)]$. -/
theorem sum_range_sum_dyadic {M : Type*} [AddCommMonoid M] (W A : ℕ) (H : ℕ → M) (K : ℕ) :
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
noncomputable def typeOneBlock {q : ℕ} (χ : DirichletCharacter ℂ q) (W x y k : ℕ) : ℂ :=
  ∑ t ∈ Ioc (dyadicEnd W (W * W) k) (dyadicEnd W (W * W) k + dyadicLen W (W * W) k),
    ∑ r ∈ Ioc 0 (0 + x / dyadicEnd W (W * W) k),
      if t * r ≤ y then (vaughanTypeICoeff W t : ℂ) * 1 * χ (t * r) else 0

/-- **Type II dyadic block.** For a character $\chi$ and natural numbers $W, x, y, k$, the bilinear
form $\sum_{m \in (M_k, M_{k+1}]} \sum_{W < n \le x/M_k,\ mn \le y} c_W(m) \Lambda(n) \chi(mn)$
with $M_k = \min(2^k W, x/W)$ (`dyadicEnd W (x / W) k`) and $c_W$ the coefficient
`vaughanTypeIICoeff`. -/
noncomputable def typeTwoBlock {q : ℕ} (χ : DirichletCharacter ℂ q) (W x y k : ℕ) : ℂ :=
  ∑ m ∈ Ioc (dyadicEnd W (x / W) k) (dyadicEnd W (x / W) k + dyadicLen W (x / W) k),
    ∑ n ∈ Ioc W (W + (x / dyadicEnd W (x / W) k - W)),
      if m * n ≤ y then (vaughanTypeIICoeff W m : ℂ) * (Λ n : ℂ) * χ (m * n) else 0

/-- **Dyadic decomposition of the large Type I range.** If $y \le x$, $W \ge 1$ and
$W^2 \le 2^K W$, the part $W < t \le W^2$ of the third sum in Vaughan's identity is the sum of
the Type I dyadic blocks `typeOneBlock χ W x y k` over $k < K$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28 (the sum $S_3$). -/
theorem vaughan_third_large_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {x y W K : ℕ} (hy : y ≤ x)
    (hW : 1 ≤ W) (hK : W * W ≤ 2 ^ K * W) :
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
theorem vaughan_fourth_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {x y W K : ℕ} (hy : y ≤ x)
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


open Classical in
/-- **The maximal bilinear large-sieve bound with constant $C$.** The conclusion of
`bilinear_maximal_largeSieve` for a fixed constant $C$. -/
def BilinearMaximalBound (C : ℝ) : Prop :=
    ∀ (Q x M₁ M N₁ N : ℕ), 1 ≤ Q → Q ≤ x → 2 ≤ x → M₁ + M ≤ x → N₁ + N ≤ x →
    ∀ (a b : ℕ → ℂ) (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ), (∀ q χ, Y q χ ≤ x) →
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + M), ∑ n ∈ Finset.Ioc N₁ (N₁ + N),
            if m * n ≤ Y q χ then a m * b n * χ (m * n) else 0‖ ≤
        C * Real.log x * Real.sqrt (((M : ℝ) + 2 * (Q : ℝ) ^ 2) * ((N : ℝ) + 2 * (Q : ℝ) ^ 2) *
          (∑ m ∈ Finset.Ioc M₁ (M₁ + M), ‖a m‖ ^ 2) *
          (∑ n ∈ Finset.Ioc N₁ (N₁ + N), ‖b n‖ ^ 2)) +
        (∑ m ∈ Finset.Ioc M₁ (M₁ + M), ‖a m‖) * (∑ n ∈ Finset.Ioc N₁ (N₁ + N), ‖b n‖) / x

/-- There is a positive constant for which the maximal bilinear large-sieve bound holds. -/
theorem exists_bilinearMaximalBound : ∃ C : ℝ, 0 < C ∧ BilinearMaximalBound C :=
  bilinear_maximal_largeSieve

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
theorem sum_norm_typeOne_block_le {C : ℝ} (hC : 0 < C) (hbil : BilinearMaximalBound C)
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
theorem sum_norm_typeTwo_block_le {C : ℝ} (hC : 0 < C) (hbil : BilinearMaximalBound C)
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

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
