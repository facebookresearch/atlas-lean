/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import MathlibExt.Combinatorics.Enumerative.MotzkinHumpsYoungTableaux
import MathlibExt.Combinatorics.Enumerative.AdjustedSytHookCount
import MathlibExt.Combinatorics.Enumerative.MotzkinNumber

/-!
# Closed formula for hook tableau counts

The Catalan and geometric series supply ballot and binomial coefficients via Pascal's identity.
The binomial transform expresses the Motzkin series as a Catalan substitution. Applying it to
Chen's adjusted hook tableau generating function and collecting the two parities gives the
finite sum for `MetaMathlibExt.sytHookCount_closedForm`.

## Reference

* Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
  of Integer Sequences 28 (2025), Article 25.8.1, Theorem 2.
-/

namespace MetaMathlibExt
namespace sytHookClosedFormProof

open PowerSeries

private abbrev Series := PowerSeries ℚ

private def cat : Series := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

private theorem cat_eq : cat = 1 + X * cat ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  calc
    cat = cat ^ 2 * X + 1 := h.symm
    _ = 1 + X * cat ^ 2 := by ring

private theorem cat_pow_succ (r : ℕ) :
    cat ^ (r + 1) = cat ^ r + X * cat ^ (r + 2) := by
  calc
    cat ^ (r + 1) = cat ^ r * cat := pow_succ _ _
    _ = cat ^ r * (1 + X * cat ^ 2) := congrArg (cat ^ r * ·) cat_eq
    _ = cat ^ r + X * cat ^ (r + 2) := by
      rw [pow_add cat r 2]
      ring

private def ballot (r : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ((2 * n + r + 1).choose (n + 1) : ℚ) - ((2 * n + r + 1).choose n : ℚ)

private theorem ballot_zero (n : ℕ) : ballot 0 (n + 1) = 0 := by
  simp only [ballot, Nat.add_zero, Nat.choose_symm_half, sub_self]

private theorem ballot_step (r n : ℕ) :
    ballot (r + 1) (n + 1) = ballot r (n + 1) + ballot (r + 2) n := by
  cases n with
  | zero =>
      simp only [ballot, Nat.mul_zero, Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right,
        Nat.cast_add, Nat.cast_one]
      ring
  | succ n =>
      simp only [ballot]
      rw [show 2 * (n + 1) + (r + 1) + 1 = (2 * (n + 1) + r + 1) + 1 by omega,
        show 2 * n + (r + 2) + 1 = 2 * (n + 1) + r + 1 by omega,
        Nat.choose_succ_succ' (2 * (n + 1) + r + 1) (n + 1),
        Nat.choose_succ_succ' (2 * (n + 1) + r + 1) n]
      push_cast
      ring

-- The Catalan equation and Pascal's identity give the same two-index recurrence.
private theorem coeff_cat_pow (n r : ℕ) : coeff n (cat ^ r) = ballot r n := by
  induction n generalizing r with
  | zero =>
      have hconst : constantCoeff cat = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, cat, coeff_map, catalanSeries_coeff,
          catalan_zero, map_one]
      simp [ballot, coeff_zero_eq_constantCoeff_apply, hconst]
  | succ n ih =>
      induction r with
      | zero => simp [ballot_zero]
      | succ r ihr =>
          rw [cat_pow_succ, map_add, coeff_succ_X_mul, ihr, ih, ballot_step]

private def geom : Series := PowerSeries.mk (fun _ => (1 : ℚ))

private theorem one_sub_X_mul_geom : (1 - X) * geom = 1 := by
  ext n
  cases n with
  | zero => simp [geom, coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [sub_mul, geom, coeff_succ_X_mul]

private theorem geom_pow_sub (r : ℕ) :
    geom ^ (r + 1) - X * geom ^ (r + 1) = geom ^ r := by
  calc
    geom ^ (r + 1) - X * geom ^ (r + 1) = ((1 - X) * geom) * geom ^ r := by
      rw [pow_succ]
      ring
    _ = geom ^ r := by rw [one_sub_X_mul_geom, one_mul]

-- This includes the exponent-zero case, with truncated Nat subtraction.
private theorem coeff_geom_pow (n r : ℕ) :
    coeff n (geom ^ r) = ((n + r - 1).choose n : ℚ) := by
  induction n generalizing r with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, geom]
  | succ n ih =>
      induction r with
      | zero => simp
      | succ r ihr =>
          have h := congrArg (coeff (n + 1)) (geom_pow_sub r)
          rw [map_sub, coeff_succ_X_mul, ihr, ih] at h
          rw [show n + 1 + (r + 1) - 1 = n + r + 1 by omega,
            Nat.choose_succ_succ' (n + r) n]
          rw [show n + (r + 1) - 1 = n + r by omega,
            show n + 1 + r - 1 = n + r by omega] at h
          push_cast
          linarith only [h]

private noncomputable def subArg : Series := X ^ 2 * geom ^ 2

private theorem subArg_hasSubst : HasSubst subArg :=
  HasSubst.of_constantCoeff_zero' (by simp [subArg])

private theorem subArg_pow (i : ℕ) : subArg ^ i = X ^ (2 * i) * geom ^ (2 * i) := by
  rw [subArg, mul_pow, ← pow_mul, ← pow_mul]

private noncomputable def substTrunc (f : Series) (n : ℕ) : Series :=
  ∑ i ∈ Finset.range (n / 2 + 1), C (coeff i f) * subArg ^ i

-- The substituted monomial of degree i has order at least 2*i, so the same cutoff
-- works for every coefficient up to n.
private theorem coeff_substTrunc (f : Series) {d n : ℕ} (hd : d ≤ n) :
    coeff d (f.subst subArg) = coeff d (substTrunc f n) := by
  have hs : Function.support (fun i : ℕ => coeff i f • coeff d (subArg ^ i)) ⊆
      (Finset.range (n / 2 + 1) : Set ℕ) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    apply hi
    change coeff i f • coeff d (subArg ^ i) = 0
    rw [subArg_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]
  rw [coeff_subst' subArg_hasSubst, finsum_eq_sum_of_support_subset _ hs]
  simp only [substTrunc, map_sum, coeff_C_mul, smul_eq_mul]

private theorem coeff_geom_mul_subst (a n : ℕ) (f : Series) :
    coeff n (geom ^ a * f.subst subArg) =
      ∑ i ∈ Finset.range (n / 2 + 1),
        coeff i f * (((n - 2 * i) + (a + 2 * i) - 1).choose (n - 2 * i) : ℚ) := by
  have ht : coeff n (geom ^ a * f.subst subArg) = coeff n (geom ^ a * substTrunc f n) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ⟨d, e⟩ hde => ?_
    have hm := Finset.mem_antidiagonal.mp hde
    rw [coeff_substTrunc f (by omega : e ≤ n)]
  rw [ht]
  simp only [substTrunc, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : 2 * i ≤ n := by
    have := Finset.mem_range.mp hi
    omega
  rw [subArg_pow]
  have he : geom ^ a * (C (coeff i f) * (X ^ (2 * i) * geom ^ (2 * i))) =
      C (coeff i f) * (X ^ (2 * i) * geom ^ (a + 2 * i)) := by
    rw [pow_add geom a (2 * i)]
    ring
  rw [he, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hle, coeff_geom_pow]

private noncomputable def evenGeom : Series := expand 2 two_ne_zero geom

private theorem one_sub_X_sq_mul_evenGeom : (1 - X ^ 2) * evenGeom = 1 := by
  have h := congrArg (expand 2 two_ne_zero (R := ℚ)) one_sub_X_mul_geom
  simpa only [evenGeom, map_mul, map_sub, map_one, expand_X] using h

private theorem one_add_X_mul_evenGeom : (1 + X) * evenGeom = geom := by
  calc
    (1 + X) * evenGeom = ((1 + X) * evenGeom) * ((1 - X) * geom) := by
      rw [one_sub_X_mul_geom, mul_one]
    _ = ((1 - X ^ 2) * evenGeom) * geom := by ring
    _ = geom := by rw [one_sub_X_sq_mul_evenGeom, one_mul]

private theorem coeff_evenGeom_mul (f : Series) (n : ℕ) :
    coeff n (evenGeom * f) = ∑ i ∈ Finset.range (n / 2 + 1), coeff (n - 2 * i) f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ d ∈ (Finset.range (n + 1)).filter (fun d => 2 ∣ d), coeff (n - d) f := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [evenGeom, coeff_expand, geom, coeff_mk]
      split_ifs <;> simp
    _ = _ := by
      symm
      refine Finset.sum_nbij' (fun i : ℕ => 2 * i) (fun d : ℕ => d / 2) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, rfl⟩⟩
      · intro d hd
        have hd' := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
        exact Finset.mem_range.mpr (by omega)
      · intro i _
        omega
      · intro d hd
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hd).2
        omega
      · intro i _
        rfl

private def ratMotzkin : Series := PowerSeries.map (Int.castRingHom ℚ) motzkinSeries

-- The binomial transform of the even-indexed Catalan series is the Motzkin series.
private theorem ratMotzkin_eq : ratMotzkin = geom * cat.subst subArg := by
  ext n
  have h := coeff_geom_mul_subst 1 n cat
  rw [pow_one] at h
  rw [h]
  simp only [ratMotzkin, coeff_map, motzkinSeries, coeff_mk, cat, catalanSeries_coeff]
  change (↑(↑(motzkinNumber n) : ℤ) : ℚ) =
    ∑ i ∈ Finset.range (n / 2 + 1),
      (catalan i : ℚ) * ((n - 2 * i + (1 + 2 * i) - 1).choose (n - 2 * i) : ℚ)
  rw [Int.cast_natCast, motzkinNumber_eq_sum_range_half, Nat.cast_sum]
  simp only [Nat.cast_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : 2 * i ≤ n := by
    have := Finset.mem_range.mp hi
    omega
  rw [show n - 2 * i + (1 + 2 * i) - 1 = n by omega, Nat.choose_symm hle, mul_comm]

private noncomputable def adjusted (k : ℕ) : Series :=
  PowerSeries.map (Int.castRingHom ℚ) <|
    PowerSeries.mk fun n => if k ≤ n then (sytHookCount n k : ℤ) + (-1 : ℤ) ^ (n + k + 1) else 0

private theorem coeff_adjusted (n k : ℕ) (hk : k ≤ n) :
    coeff n (adjusted k) = (sytHookCount n k : ℚ) + (-1 : ℚ) ^ (n + k + 1) := by
  simp [adjusted, coeff_map, hk]

private theorem adjusted_eq (k : ℕ) :
    adjusted k = X ^ (k + 1) * (evenGeom * (geom ^ k * (cat ^ (k + 1)).subst subArg)) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ))
    (adjustedSytHookCount_generatingFunction k)
  simp only [map_mul, map_add, map_pow, map_one, PowerSeries.map_X] at h
  change (1 + X) * adjusted k = (X * ratMotzkin) ^ (k + 1) at h
  have hz : (1 + (X : Series)) ≠ 0 := by
    intro he
    have hh := congrArg constantCoeff he
    simp at hh
  apply mul_left_cancel₀ hz
  calc
    _ = (X * ratMotzkin) ^ (k + 1) := h
    _ = X ^ (k + 1) * (geom ^ (k + 1) * (cat ^ (k + 1)).subst subArg) := by
      rw [ratMotzkin_eq, mul_pow, mul_pow, subst_pow subArg_hasSubst]
    _ = X ^ (k + 1) * (((1 + X) * evenGeom) * geom ^ k * (cat ^ (k + 1)).subst subArg) := by
      rw [one_add_X_mul_evenGeom, pow_succ geom k]
      ring
    _ = _ := by ring

private theorem adjusted_sum (n k : ℕ) (hk : k + 1 ≤ n) :
    (sytHookCount n k : ℚ) + (-1 : ℚ) ^ (n + k + 1) =
      ∑ i ∈ Finset.range ((n - k - 1) / 2 + 1),
        ∑ l ∈ Finset.range ((n - k - 1 - 2 * i) / 2 + 1),
          ballot (k + 1) l * ((n - 2 * i - 2).choose (n - k - 1 - 2 * i - 2 * l) : ℚ) := by
  rw [← coeff_adjusted n k (by omega), adjusted_eq, coeff_X_pow_mul', ite_eq_left hk,
    show n - (k + 1) = n - k - 1 by omega, coeff_evenGeom_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [coeff_geom_mul_subst]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  rw [coeff_cat_pow, show (n - k - 1 - 2 * i - 2 * l) + (k + 2 * l) - 1 =
    n - 2 * i - 2 by omega]

-- Use Pascal's difference form of the ballot coefficient before introducing division.
private theorem ballot_ratio (k l : ℕ) :
    ballot (k + 1) l = ((k + 1 : ℕ) : ℚ) / ((l + k + 1 : ℕ) : ℚ) *
      ((2 * l + k).choose (l + k) : ℚ) := by
  cases l with
  | zero =>
      have hn : (k : ℚ) + 1 ≠ 0 := by positivity
      simp [ballot, hn]
  | succ l =>
      let m := 2 * (l + 1) + k
      have hm : 2 * l + (k + 1) + 1 = m := by dsimp [m]; omega
      have hsymm : m.choose (l + 1 + k) = m.choose (l + 1) :=
        Nat.choose_symm_of_eq_add (by dsimp [m]; omega)
      have hn : ((l + 1 + k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hmul := Nat.choose_succ_right_eq m l
      rw [show m - l = l + 1 + k + 1 by dsimp [m]; omega] at hmul
      have hq : (m.choose (l + 1) : ℚ) * ((l + 1 : ℕ) : ℚ) =
          (m.choose l : ℚ) * ((l + 1 + k + 1 : ℕ) : ℚ) := by
        exact_mod_cast hmul
      change ((2 * l + (k + 1) + 1).choose (l + 1) : ℚ) -
          ((2 * l + (k + 1) + 1).choose l : ℚ) =
        ((k + 1 : ℕ) : ℚ) / ((l + 1 + k + 1 : ℕ) : ℚ) * (m.choose (l + 1 + k) : ℚ)
      rw [hm, hsymm, div_mul_eq_mul_div]
      apply (eq_div_iff hn).2
      push_cast at hq ⊢
      linear_combination hq

-- Pair the index of a Catalan coefficient with the complement of twice that index.
private theorem sum_evenComplement (N : ℕ) (F : ℕ → ℕ → ℚ) :
    ∑ l ∈ Finset.range (N / 2 + 1), F (N - 2 * l) l =
      ∑ j ∈ (Finset.range (N + 1)).filter (fun j => j % 2 = N % 2), F j ((N - j) / 2) := by
  refine Finset.sum_nbij' (fun l : ℕ => N - 2 * l) (fun j : ℕ => (N - j) / 2) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    have h := Finset.mem_range.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    exact Finset.mem_range.mpr (by omega)
  · intro l hl
    have h := Finset.mem_range.mp hl
    omega
  · intro j hj
    obtain ⟨hj', hp⟩ := Finset.mem_filter.mp hj
    have h := Finset.mem_range.mp hj'
    omega
  · intro l hl
    have h := Finset.mem_range.mp hl
    rw [show (N - (N - 2 * l)) / 2 = l by omega]

private theorem inner_formula (n k i : ℕ) (hi : 2 * i + k + 1 ≤ n) :
    ∑ l ∈ Finset.range ((n - k - 1 - 2 * i) / 2 + 1),
        ballot (k + 1) l * ((n - 2 * i - 2).choose (n - k - 1 - 2 * i - 2 * l) : ℚ) =
    ∑ j ∈ Finset.range (n - k - 1 - 2 * i + 1),
      (if j % 2 = (n + k - 1) % 2 then (1 : ℚ) else 0) *
        ((2 * k + 2 : ℕ) : ℚ) / ((n + k + 1 - 2 * i - j : ℕ) : ℚ) *
        ((n - 2 * i - 2).choose j : ℚ) *
        ((n - 2 * i - j - 1).choose ((n + k - j - 1) / 2 - i) : ℚ) := by
  let N := n - k - 1 - 2 * i
  have hpar : N % 2 = (n + k - 1) % 2 := by dsimp [N]; omega
  have h := sum_evenComplement N
    (fun j l => ballot (k + 1) l * ((n - 2 * i - 2).choose j : ℚ))
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [hpar]
  by_cases hp : j % 2 = (n + k - 1) % 2
  · simp only [ite_eq_left hp, one_mul]
    let l := (N - j) / 2
    have he : n = 2 * i + 2 * l + j + k + 1 := by dsimp [l, N] at *; omega
    change ballot (k + 1) l * _ = _
    rw [ballot_ratio, show n + k + 1 - 2 * i - j = 2 * (l + k + 1) by omega,
      show n - 2 * i - j - 1 = 2 * l + k by omega,
      show (n + k - j - 1) / 2 - i = l + k by omega]
    push_cast
    have hz : (l : ℚ) + k + 1 ≠ 0 := by positivity
    field_simp [hz]
  · simp [hp]

end sytHookClosedFormProof

open sytHookClosedFormProof in
/-- **Closed formula for hook tableau counts.** For natural numbers $n$ and $k$ with
$k + 2 \le n$, let $\mathrm{SYT}_k(2,1;n)$ be the number of standard Young tableaux of order $n$
in the $(2,1)$-hook whose first row is longer than its second row by exactly $k$. Then, as an
identity of rational numbers,
$$
\mathrm{SYT}_k(2,1;n) = (-1)^{n+k} + \sum_{i=0}^{\lfloor (n-k-1)/2 \rfloor}
\sum_{\substack{0 \le j \le n-k-1-2i \\ j \equiv n+k-1 \pmod 2}}
\frac{2k+2}{n+k+1-2i-j} \binom{n-2i-2}{j} \binom{n-2i-j-1}{\frac{n+k-j-1}{2} - i}.
$$

When $k = 0$ and $2i = n - 1$, the upper argument $n - 2i - 2$ would be $-1$; it is read as $0$,
so the only term of that inner sum, $j = 0$, has binomial factor $\binom{0}{0} = 1$.

Source: Xiaomei Chen, *Humps in Motzkin Paths and Standard Young Tableaux in a (2,1)-Hook*, Journal
        of Integer Sequences 28 (2025), Article 25.8.1, Theorem 2 (`jis-2025-25.8.1-thm-2`).
-/
public theorem sytHookCount_closedForm (n k : ℕ) (hk : k + 2 ≤ n) :
    (sytHookCount n k : ℚ) =
      (-1 : ℚ) ^ (n + k) +
        ∑ i ∈ Finset.range ((n - k - 1) / 2 + 1),
          ∑ j ∈ Finset.range (n - k - 1 - 2 * i + 1),
            (if j % 2 = (n + k - 1) % 2 then (1 : ℚ) else 0) *
              ((2 * k + 2 : ℕ) : ℚ) / ((n + k + 1 - 2 * i - j : ℕ) : ℚ) *
              (Nat.choose (n - 2 * i - 2) j : ℚ) *
              (Nat.choose (n - 2 * i - j - 1) ((n + k - j - 1) / 2 - i) : ℚ) := by
  have h := adjusted_sum n k (by omega)
  rw [Finset.sum_congr rfl fun i hi => inner_formula n k i (by
    have h := Finset.mem_range.mp hi
    omega), pow_succ, mul_neg, mul_one] at h
  linarith only [h]

end MetaMathlibExt
