/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients
import Mathlib.Algebra.Polynomial.Div

/-!
# Multiplicativity of squares of Kassel–Reutenauer polynomials

We evaluate the odd-divisor expansion at five integers. For a factorization `a * b = n`,
its odd-divisor summand is a signed Chebyshev partial sum of index `b - (a+1)/2` when `a`
is odd, and zero otherwise. Pairing each factorization with its reverse turns the coprime
product calculation into identities of small periodic functions (linear functions at 2).

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.4, Corollary 4 (p. 7) and Theorem 16 (p. 14).
-/

open Polynomial Finset

namespace MetaMathlibExt

private inductive Point where | negTwo | negOne | zero | one | two
  deriving DecidableEq

private def Point.val : Point → ℤ
  | .negTwo => -2 | .negOne => -1 | .zero => 0 | .one => 1 | .two => 2

-- Extend the partial sums to all integer indices by F(-r - 1) = -F(r).
private def Point.partial : Point → ℤ → ℤ
  | .negTwo, r => if r % 2 = 0 then 1 else -1
  | .negOne, r => if r % 3 = 0 then 1 else if r % 3 = 1 then 0 else -1
  | .zero, r => if r % 4 < 2 then 1 else -1
  | .one, r => if r % 6 = 0 ∨ r % 6 = 2 then 1 else if r % 6 = 1 then 2
      else if r % 6 = 4 then -2 else -1
  | .two, r => 2 * r + 1

private theorem Point.reflect (x : Point) (r : ℤ) : x.partial (-r - 1) = -x.partial r := by
  cases x <;> simp only [Point.partial] <;> (try split_ifs) <;> omega

private theorem Point.recurrence (x : Point) (r : ℤ) :
    x.partial (r + 2) = x.val * x.partial (r + 1) - x.partial r := by
  cases x <;> simp only [Point.partial, Point.val] <;> (try split_ifs) <;> omega

private theorem Point.eval_partial (x : Point) (i : ℕ) :
    (chebyshevCPartialSum i).eval x.val = x.partial i := by
  induction i using Nat.twoStepInduction with
  | zero => rw [chebyshevCPartialSum_zero, eval_one]; cases x <;> decide
  | one => rw [chebyshevCPartialSum_one_two.1, eval_add, eval_X, eval_one]; cases x <;> decide
  | more i hi hj =>
    rw [chebyshevCPartialSum_recurrence (i + 1) (by omega), Nat.add_sub_cancel,
      eval_sub, eval_mul, eval_X, hj, hi]
    push_cast
    exact (x.recurrence i).symm

private def Point.weight (x : Point) (a b : ℕ) : ℤ :=
  if Odd a then x.partial ((b : ℤ) - ((a + 1) / 2 : ℕ)) else 0

private theorem Point.eval_eq_sum (x : Point) (n : ℕ) (hn : 1 ≤ n) :
    (kasselReutenauerPoly n).eval x.val =
      ∑ p ∈ n.divisorsAntidiagonal, x.weight p.1 p.2 := by
  rw [Nat.sum_divisorsAntidiagonal, kasselReutenauerPoly_eq_oddDivisor_sum n hn]
  simp only [eval_sub, eval_finsetSum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  let r : ℤ := (n / a : ℕ) - ((a + 1) / 2 : ℕ)
  change (eval x.val (if Odd a ∧ 0 ≤ r then chebyshevCPartialSum r.toNat else 0) -
    eval x.val (if Odd a ∧ r < 0 then chebyshevCPartialSum (-r - 1).toNat else 0)) = _
  by_cases ha : Odd a
  · by_cases hr : 0 ≤ r
    · simp only [Point.weight, ha, true_and, hr, not_lt.mpr hr, ↓reduceIte,
        eval_zero, sub_zero, x.eval_partial, Int.toNat_of_nonneg hr]
      rfl
    · have hneg : r < 0 := lt_of_not_ge hr
      simp only [ha, true_and, hr, ↓reduceIte, hneg, eval_zero, zero_sub, Point.weight,
        x.eval_partial]
      change -x.partial ((-r - 1).toNat : ℤ) = x.partial r
      rw [Int.toNat_of_nonneg (by omega), x.reflect, neg_neg]
  · simp [Point.weight, ha]

private def Point.period : Point → ℕ
  | .negTwo => 4 | .negOne => 6 | .zero => 8 | .one => 12 | .two => 1

private def Point.symWeight (x : Point) (a b : ℕ) : ℤ := x.weight a b + x.weight b a

private theorem Point.weight_mod (x : Point) (hx : x ≠ .two) (a b : ℕ) :
    x.weight a b = x.weight (a % x.period) (b % x.period) := by
  cases x <;> simp_all only [Point.period, Point.weight, Nat.odd_iff, Point.partial,
    ne_self_iff_false]
  all_goals split_ifs <;> omega

-- At 0, the sign of the product changes only for an even factor paired with 3 modulo 4.
private def Point.sgn (x : Point) (m n : ℕ) : ℤ :=
  if x = .zero ∧ (m % 2 = 0 ∧ n % 4 = 3 ∨ n % 2 = 0 ∧ m % 4 = 3) then -1 else 1

private def admissible (m n : ℕ) : Prop :=
  m % 3 = 0 ∧ n % 3 = 1 ∨ m % 3 = 1 ∧ n % 3 = 1 ∨ m % 3 = 1 ∧ n % 3 = 2

private def Point.allowed (x : Point) (m n : ℕ) : Prop :=
  ¬ (m % 2 = 0 ∧ n % 2 = 0) ∧ (x = .negOne → ¬ (m % 3 = 0 ∧ n % 3 = 0)) ∧
    (x = .one → admissible m n)

private instance (x : Point) (m n : ℕ) : Decidable (x.allowed m n) := by
  unfold Point.allowed admissible
  infer_instance

-- For coprime ab and cd, the two pairings (ac, bd) and (ad, bc) give this signed product.
-- Each finite check covers a full period of every input, not a bound on m or n.
private theorem Point.table (x : Point) (hx : x ≠ .two) :
    ∀ a b c d : Fin x.period,
      let m := (a * b).val
      let n := (c * d).val
      x.allowed m n →
      x.symWeight (a * c).val (b * d).val + x.symWeight (a * d).val (b * c).val =
        x.sgn m n * x.symWeight a.val b.val * x.symWeight c.val d.val := by
  cases x <;> first | contradiction | decide +kernel

private theorem Point.allowed_mod (x : Point) (hx : x ≠ .two) (m n : ℕ) :
    x.allowed (m % x.period) (n % x.period) ↔ x.allowed m n := by
  cases x <;> simp_all [Point.allowed, Point.period, admissible]

private theorem Point.sgn_mod (x : Point) (m n : ℕ) :
    x.sgn (m % x.period) (n % x.period) = x.sgn m n := by
  cases x <;> simp [Point.sgn, Point.period]

private theorem Point.symWeight_mod (x : Point) (hx : x ≠ .two) (a b : ℕ) :
    x.symWeight (a % x.period) (b % x.period) = x.symWeight a b := by
  unfold Point.symWeight
  rw [← x.weight_mod hx a b, ← x.weight_mod hx b a]

private theorem two_weight (a b : ℕ) :
    Point.two.weight a b = if Odd a then (2 * (b : ℤ) - a) else 0 := by
  simp only [Point.weight, Point.partial, Nat.odd_iff]
  split_ifs <;> omega

private theorem Point.local_product (x : Point) (a b c d : ℕ) (h : x.allowed (a * b) (c * d)) :
    x.symWeight (a * c) (b * d) + x.symWeight (a * d) (b * c) =
      x.sgn (a * b) (c * d) * x.symWeight a b * x.symWeight c d := by
  by_cases hx : x = .two
  · subst x
    have ho : (Odd a ∧ Odd b) ∨ (Odd c ∧ Odd d) := by
      have ht := h.1
      have hz : (a * b) % 2 = 1 ∨ (c * d) % 2 = 1 := by omega
      simpa only [← Nat.odd_iff, Nat.odd_mul] using hz
    rcases ho with ⟨ha, hb⟩ | ⟨hc, hd⟩
    · by_cases hc : Odd c <;> by_cases hd : Odd d <;>
        simp [Point.symWeight, two_weight, Point.sgn, Nat.odd_mul, *] <;> ring
    · by_cases ha : Odd a <;> by_cases hb : Odd b <;>
        simp [Point.symWeight, two_weight, Point.sgn, Nat.odd_mul, *] <;> ring
  · have hp : 0 < x.period := by cases x <;> decide
    let red (k : ℕ) : Fin x.period := ⟨k % x.period, Nat.mod_lt _ hp⟩
    have mulred (i j : ℕ) : ((red i * red j).val) = (i * j) % x.period :=
      (Nat.mul_mod i j x.period).symm
    have t := x.table hx (red a) (red b) (red c) (red d)
    dsimp only at t
    simp only [mulred] at t
    specialize t ((x.allowed_mod hx _ _).mpr h)
    simpa only [red, x.symWeight_mod hx, x.sgn_mod] using t

-- A coprime product has independent divisor pairs. The inverse splits each component by gcd.
private theorem sum_pairs_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n)
    (f : ℕ → ℕ → ℤ) :
    (∑ p ∈ (m * n).divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ m.divisorsAntidiagonal, ∑ q ∈ n.divisorsAntidiagonal, f (p.1 * q.1) (p.2 * q.2) := by
  symm
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun z _ => (z.1.1 * z.2.1, z.1.2 * z.2.2))
    (fun z _ => ((z.1.gcd m, z.2.gcd m), (z.1.gcd n, z.2.gcd n))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, c, d⟩ hz
    obtain ⟨hab, hcd⟩ := Finset.mem_product.mp hz
    simp only [Nat.mem_divisorsAntidiagonal] at hab hcd ⊢
    exact ⟨by rw [← hab.1, ← hcd.1]; exact mul_mul_mul_comm a c b d, mul_ne_zero hm hn⟩
  · rintro ⟨a, b⟩ hz
    have h := (Nat.mem_divisorsAntidiagonal.mp hz).1
    exact Finset.mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hc h, hm⟩, Nat.mem_divisorsAntidiagonal.mpr
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hc.symm (h.trans (mul_comm m n)), hn⟩⟩
  · rintro ⟨⟨a, b⟩, c, d⟩ hz
    obtain ⟨hab, hcd⟩ := Finset.mem_product.mp hz
    obtain ⟨rfl, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    obtain ⟨rfl, _⟩ := Nat.mem_divisorsAntidiagonal.mp hcd
    have had := hc.coprime_mul_right.coprime_mul_left_right
    have hbc := hc.coprime_mul_left.coprime_mul_right_right
    apply Prod.ext <;> apply Prod.ext
    · simp [Nat.gcd_mul_left, hbc.symm.gcd_eq_one]
    · simp [mul_comm a b, Nat.gcd_mul_left, had.symm.gcd_eq_one]
    · simp [mul_comm c d, Nat.gcd_mul_right, had.gcd_eq_one]
    · simp [Nat.gcd_mul_right, hbc.gcd_eq_one]
  · rintro ⟨a, b⟩ hz
    have h := (Nat.mem_divisorsAntidiagonal.mp hz).1
    apply Prod.ext <;> simp [← hc.gcd_mul, ← h]
  · intros; rfl

private theorem sum_pairs_swap (n : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ p ∈ n.divisorsAntidiagonal, f p.2 p.1) = ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2 := by
  conv_rhs => rw [← Nat.map_swap_divisorsAntidiagonal, Finset.sum_map]
  rfl

private theorem Point.sum_sym (x : Point) (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ n.divisorsAntidiagonal, x.symWeight p.1 p.2) =
      2 * (kasselReutenauerPoly n).eval x.val := by
  simp only [Point.symWeight, Finset.sum_add_distrib, sum_pairs_swap, x.eval_eq_sum n hn, two_mul]

private theorem Point.eval_product (x : Point) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hc : m.Coprime n) (hx : x = .one → admissible m n) :
    (kasselReutenauerPoly (m * n)).eval x.val =
      x.sgn m n * (kasselReutenauerPoly m).eval x.val * (kasselReutenauerPoly n).eval x.val := by
  have hal : x.allowed m n := by
    refine ⟨?_, fun _ => ?_, hx⟩ <;> rintro ⟨h₁, h₂⟩
    · have := Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_of_mod_eq_zero h₁) (Nat.dvd_of_mod_eq_zero h₂)
      contradiction
    · have := Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_of_mod_eq_zero h₁) (Nat.dvd_of_mod_eq_zero h₂)
      contradiction
  let S (f : ℕ → ℕ → ℤ) (p q : ℕ × ℕ) := f (p.1 * q.1) (p.2 * q.2)
  -- Summing the local identity counts each product pair twice on the left, by the swap.
  have hsum : (∑ p ∈ m.divisorsAntidiagonal, ∑ q ∈ n.divisorsAntidiagonal,
        (S x.symWeight p q + S x.symWeight p q.swap)) =
      ∑ p ∈ m.divisorsAntidiagonal, ∑ q ∈ n.divisorsAntidiagonal,
        x.sgn m n * x.symWeight p.1 p.2 * x.symWeight q.1 q.2 := by
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    have h₁ := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have h₂ := (Nat.mem_divisorsAntidiagonal.mp hq).1
    rw [← h₁, ← h₂] at hal ⊢
    exact x.local_product _ _ _ _ hal
  have swap (p : ℕ × ℕ) : (∑ q ∈ n.divisorsAntidiagonal, S x.symWeight p q.swap) =
      ∑ q ∈ n.divisorsAntidiagonal, S x.symWeight p q :=
    sum_pairs_swap n (fun a b => x.symWeight (p.1 * a) (p.2 * b))
  simp only [Finset.sum_add_distrib, swap] at hsum
  simp only [S, ← sum_pairs_mul (by omega : m ≠ 0) (by omega : n ≠ 0) hc,
    ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [x.sum_sym _ (Nat.mul_pos hm hn), x.sum_sym _ hm, x.sum_sym _ hn] at hsum
  linarith only [hsum]

private theorem Point.isRoot_diff (x : Point) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hc : m.Coprime n) (hx : x = .one → admissible m n) :
    (kasselReutenauerPoly (m * n) ^ 2 -
      kasselReutenauerPoly m ^ 2 * kasselReutenauerPoly n ^ 2).IsRoot x.val := by
  simp only [IsRoot.def, eval_sub, eval_pow, eval_mul, x.eval_product m n hm hn hc hx]
  unfold Point.sgn
  split_ifs <;> ring

private theorem append_root {f g : ℤ[X]} {z : ℤ} (hg : g ∣ f) (hf : f.IsRoot z)
    (hn : g.eval z ≠ 0) : g * (X - C z) ∣ f := by
  obtain ⟨q, rfl⟩ := hg
  have hq : q.IsRoot z := by
    change eval z (g * q) = 0 at hf
    exact (mul_eq_zero.mp ((eval_mul ..).symm.trans hf)).resolve_left hn
  obtain ⟨t, rfl⟩ := dvd_iff_isRoot.mpr hq
  exact ⟨t, (mul_assoc ..).symm⟩

/-- **Multiplicativity of $\bar P_n^2$ modulo $X (X + 1) (X^2 - 4)$.** Let $\bar P_n$ be the
Kassel–Reutenauer polynomials. For coprime integers $m, n \ge 1$, the polynomial
$\bar P_{mn}(X)^2 - \bar P_m(X)^2 \bar P_n(X)^2$ is divisible in $\mathbb{Z}[X]$ by
$X (X + 1) (X^2 - 4)$; if moreover $(m \bmod 3, n \bmod 3)$ is $(0, 1)$, $(1, 1)$ or $(1, 2)$,
it is divisible by $X (X + 1) (X^2 - 4) (X - 1)$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Corollary 4 (p. 7)
(`jis-2026-26.4.4-cor-4`). -/
public theorem kasselReutenauerPoly_sq_sub_dvd (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m.Coprime n) :
    X * (X + 1) * (X ^ 2 - 4) ∣
        kasselReutenauerPoly (m * n) ^ 2 - kasselReutenauerPoly m ^ 2 * kasselReutenauerPoly n ^ 2 ∧
      ((m % 3 = 0 ∧ n % 3 = 1 ∨ m % 3 = 1 ∧ n % 3 = 1 ∨ m % 3 = 1 ∧ n % 3 = 2) →
        X * (X + 1) * (X ^ 2 - 4) * (X - 1) ∣
          kasselReutenauerPoly (m * n) ^ 2 -
            kasselReutenauerPoly m ^ 2 * kasselReutenauerPoly n ^ 2) := by
  let D := kasselReutenauerPoly (m * n) ^ 2 -
    kasselReutenauerPoly m ^ 2 * kasselReutenauerPoly n ^ 2
  have root (x : Point) (hx : x = .one → admissible m n) : D.IsRoot x.val :=
    x.isRoot_diff m n hm hn hmn hx
  have h₀ : X ∣ D := by
    simpa [Point.val] using dvd_iff_isRoot.mpr (root .zero (fun h => nomatch h))
  have h₁ : X * (X + 1) ∣ D := by
    simpa [Point.val] using
      append_root h₀ (root .negOne (fun h => nomatch h)) (by norm_num [Point.val])
  have h₂ : X * (X + 1) * (X - C (2 : ℤ)) ∣ D :=
    append_root h₁ (root .two (fun h => nomatch h)) (by norm_num [Point.val])
  have h₃ := append_root h₂ (root .negTwo (fun h => nomatch h)) (by norm_num [Point.val])
  have hbase : X * (X + 1) * (X ^ 2 - 4) ∣ D := by
    convert h₃ using 1
    norm_num [Point.val]
    ring
  refine ⟨hbase, fun h => ?_⟩
  simpa [Point.val] using append_root hbase (root .one (fun _ => h)) (by norm_num [Point.val])

end MetaMathlibExt
