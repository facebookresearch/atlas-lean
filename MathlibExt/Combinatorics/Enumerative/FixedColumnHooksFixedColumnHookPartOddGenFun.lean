/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookPartGenFun

/-!
# Odd partitions with a fixed hook in a prescribed column

The count is the step `e = 2` of `card_fixedColumnHook_part_progression`, which separates the
rows above the hook, the rows below it in the same column, and the odd parts shorter than the
column index.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 8 (`integers-2025-A28-thm-8`), corrected per its proof.
-/

namespace MetaMathlibExt

namespace fixedColumnHook_part_odd_genFun

open Finset PowerSeries MathlibExt

private noncomputable def oddPoch (j : ℕ) : ℚ⟦X⟧ := ∏ i ∈ range j, (1 - X ^ (2 * i + 1))

private theorem gauss_symm (r w : ℕ) :
    gaussBinom ((X : ℚ⟦X⟧) ^ 2) (r + w) w = gaussBinom (X ^ 2) (r + w) r := by
  have h1 := gaussBinom_mul_qPochFin_mul_qPochFin ((X : ℚ⟦X⟧) ^ 2) (r + w) w (by omega)
  have h2 := gaussBinom_mul_qPochFin_mul_qPochFin ((X : ℚ⟦X⟧) ^ 2) (r + w) r (by omega)
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at h1 h2
  have hu : IsUnit (qPochFin ((X : ℚ⟦X⟧) ^ 2) w * qPochFin (X ^ 2) r) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [qPochFin, map_prod]
  apply hu.mul_right_cancel
  simpa only [← mul_assoc, mul_right_comm] using h1.trans h2.symm

private def qualifying (n m k : ℕ) (h : ℤ) : Finset n.Partition :=
  (Nat.Partition.odds n).filter (fun p => ((Icc 1 n).filter (fun s =>
    IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty)

private theorem count_series (n m k a d D j : ℕ) (h : ℤ)
    (hm : 1 ≤ m) (hmj : 2 * j ≤ m) (hma : m ≤ a) (ha : a = 2 * j + 1)
    (hk : k = a + 2 * D) (hd : (d : ℤ) = k - h - m) :
    ((qualifying n m k h).card : ℚ) =
      coeff n (∑ t ∈ range (n + 1), X ^ ((d + t + 1) * k + t * a) *
        (qPochFin (X ^ 2) (d + t) * oddPoch j)⁻¹ * gaussBinom (X ^ 2) (t + D) t) := by
  have hq : qualifying n m k h = (Finset.univ : Finset n.Partition).filter (fun p =>
      (∀ x ∈ p.parts, x % 2 = 1 % 2) ∧ ((Icc 1 n).filter (fun s =>
        IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty) := by
    ext p
    simp [qualifying, Nat.Partition.odds, Nat.Partition.restricted, Nat.odd_iff]
  subst ha
  rw [hq, card_fixedColumnHook_part_progression n 2 m k j D d h (by norm_num) hm (by omega)
    hma (by omega) hd]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [gauss_symm t D]
  rfl

end fixedColumnHook_part_odd_genFun

@[expose] public section

open PowerSeries MathlibExt fixedColumnHook_part_odd_genFun

/-- **Odd partitions with a fixed hook in a given column arising from an odd part.** Let $n$, $m$
and $k$ be natural numbers with $1 \le m \le k$ and $k$ odd, and let $h$ be an integer with
$h \le k - m$. Count the partitions $\lambda$ of $n$ into odd parts that have an $h$-fixed hook in
column $m$ at some row $s$ with $\lambda_s = k$. Write $(q^2;q^2)_j = \prod_{i<j} (1 - q^{2i+2})$
and $(q;q^2)_j = \prod_{i<j} (1 - q^{2i+1})$, write $\binom{a}{b}_{q^2}$ for the Gaussian binomial
coefficient in $q^2$, and put $s_t = k - h - m + 1 + t$ for $t \ge 0$. If $m$ is odd, the count is
the coefficient of $q^n$ in
$$\sum_{t=0}^{n} \frac{q^{s_t(k+m)+m(m+h-k-1)}}{(q^2;q^2)_{s_t-1}\,(q;q^2)_{(m-1)/2}}
\binom{t+(k-m)/2}{t}_{q^2},$$
and if $m$ is even, it is the coefficient of $q^n$ in
$$\sum_{t=0}^{n} \frac{q^{s_t(k+m+1)+(m+1)(h-k)+m^2-1}}{(q^2;q^2)_{s_t-1}\,(q;q^2)_{m/2}}
\binom{t+(k-m-1)/2}{t}_{q^2}.$$

Here $s_t \ge 1$ and the exponents are positive. The half used in each branch is a nonnegative
integer: $(k-m)/2$ when $m$ is odd and $(k-m-1)/2$ when $m$ is even, since $k$ is odd. The $t$-th
term has no monomial below $q^t$, so the count is also the coefficient of $q^n$ in the full series
over all $s = s_t \ge k - h - m + 1$; that consequence is not stated here. In the paper's notation
the bottom index of the Gaussian binomial is $j = s + h - k + m - 1 = t$.

Corrected reading: as printed, the Gaussian binomials are $\binom{s+h-k+(k-m)/2}{s+h-k}_{q^2}$ and
the even-$m$ exponent is $s(k+m+1)+m(h-k+m)+h-k+1$, which is larger by $2$. Both are slips in
reindexing $k + m - 1 \mapsto k$ the $m = 1$ formula in the paper's proof (its binomial index
$s + h - k$ becomes $s + h - k + m - 1$, and its displayed even-$m$ exponent simplifies to the
one stated here). As printed the statement is false: for $m = k = 3$, $h = 0$, the partition
$(3)$ of $3$ has the $0$-fixed hook $h_{1,3} = 1$, but the printed series has no $q^3$ term (its
first term is $q^{15}$); for $m = 2$, $k = 3$, $h = 0$ the count for $n = 6$ is $1$ and the
printed series has no $q^6$ term.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 8 (`integers-2025-A28-thm-8`), corrected per its proof. -/
public theorem fixedColumnHook_part_odd_genFun (n m k : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hmk : m ≤ k) (hk : Odd k) (hh : h + m ≤ k) :
    let oddPoch : ℕ → ℚ⟦X⟧ := fun j => ∏ i ∈ Finset.range j, (1 - X ^ (2 * i + 1))
    (((Nat.Partition.odds n).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty)).card : ℚ) =
      coeff n (∑ t ∈ Finset.range (n + 1),
        let s : ℤ := k - h - m + 1 + t
        if Odd m then
          X ^ (s * (k + m) + m * (m + h - k - 1)).toNat *
            (qPochFin ((X : ℚ⟦X⟧) ^ 2) (s - 1).toNat * oddPoch ((m - 1) / 2))⁻¹ *
            gaussBinom (X ^ 2) (t + (k - m) / 2) t
        else
          X ^ (s * (k + m + 1) + (m + 1) * (h - k) + m ^ 2 - 1).toNat *
            (qPochFin ((X : ℚ⟦X⟧) ^ 2) (s - 1).toNat * oddPoch (m / 2))⁻¹ *
            gaussBinom (X ^ 2) (t + (k - m - 1) / 2) t)
    := by
  let d := ((k : ℤ) - h - m).toNat
  have hd : (d : ℤ) = k - h - m := Int.toNat_of_nonneg (by omega)
  by_cases ho : Odd m
  · let j := (m - 1) / 2
    let D := (k - m) / 2
    have ha : m = 2 * j + 1 := by obtain ⟨q, hq⟩ := ho; dsimp [j]; omega
    have hk' : k = m + 2 * D := by obtain ⟨q, hq⟩ := hk; dsimp [D]; omega
    have hc := count_series n m k m d D j h hm (by omega) le_rfl ha hk' hd
    dsimp only
    change ((qualifying n m k h).card : ℚ) = _
    rw [hc, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [ho, ite_eq_left]
    have hden : (k : ℤ) - h - m + 1 + t - 1 = ((d + t : ℕ) : ℤ) := by omega
    have hexp : ((k : ℤ) - h - m + 1 + t) * (k + m) + m * (m + h - k - 1) =
        (((d + t + 1) * k + t * m : ℕ) : ℤ) := by
      push_cast
      rw [hd]
      ring
    rw [hexp, hden, Int.toNat_natCast, Int.toNat_natCast]
    rfl
  · let j := m / 2
    let a := m + 1
    let D := (k - m - 1) / 2
    have ha : a = 2 * j + 1 := by
      have hmEven : Even m := (Nat.not_odd_iff_even).mp ho
      obtain ⟨q, hq⟩ := hmEven
      dsimp [a, j]
      omega
    have hk' : k = a + 2 * D := by obtain ⟨q, hq⟩ := hk; dsimp [D, a]; omega
    have hc := count_series n m k a d D j h hm (by omega) (by dsimp [a]; omega) ha hk' hd
    dsimp only
    change ((qualifying n m k h).card : ℚ) = _
    rw [hc, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [ho]
    have hden : (k : ℤ) - h - m + 1 + t - 1 = ((d + t : ℕ) : ℤ) := by omega
    have hexp : ((k : ℤ) - h - m + 1 + t) * (k + m + 1) + (m + 1) * (h - k) + m ^ 2 - 1 =
        (((d + t + 1) * k + t * a : ℕ) : ℤ) := by
      dsimp [a]
      rw [hd]
      ring
    rw [hexp, hden, Int.toNat_natCast, Int.toNat_natCast]
    rfl

end

end MetaMathlibExt
