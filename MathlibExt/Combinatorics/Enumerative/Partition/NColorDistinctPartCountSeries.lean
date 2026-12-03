/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

/-!
# Counting parts of a fixed size in distinct n-color partitions

For every natural number `j`, we relate the series counting parts of size `j` across distinct
n-color partitions to the series counting the partitions themselves. For each color of size `j`,
inserting that part bijects partitions omitting it with partitions containing it at weight `j`
higher. The resulting coefficient recurrence also handles the absence of parts below weight `j`.
At `j = 0` both sides are zero.

For positive weight `m`, summing by size gives the total number of parts across distinct
`n`-color partitions with an odd or an even number of parts. At each coefficient, rewriting the
positive-denominator Lambert sum as the difference between the full and even-size Lambert sums
leaves the odd-divisor convolution.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  [INTEGERS **25** (2025), Article A94](https://math.colgate.edu/~integers/z94/z94.pdf),
  pp. 1–11, Equation (4) (p. 4), Theorem 8 and Corollary 7 (pp. 7–8), and Theorem 11 (p. 9).
* Equation (4) in that paper cites N. J. A. Sloane (founder), *The On-Line Encyclopedia
  of Integer Sequences*, [A000593](https://oeis.org/A000593), sum of odd divisors.
* The count by marked color parallels `nColor_partsMultiplicityGe_eq_sum` in
  `MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts`, which counts colored parts
  of unrestricted partitions by a multiplicity threshold.
-/

open Finset PowerSeries

namespace MetaMathlibExt

private def distinctPartitions (m : ℕ) : Finset (Multiset (ℕ × ℕ)) :=
  (nColorPartitions m).filter Multiset.Nodup

private def countParts (m j : ℕ) : ℕ :=
  ∑ s ∈ distinctPartitions m, (s.filter fun p => p.1 = j).card

-- Count occurrences by their colors instead of by their partitions.
private theorem countParts_eq_sum_colors (m j : ℕ) :
    countParts m j = ∑ c ∈ Icc 1 j, ((distinctPartitions m).filter fun s => (j, c) ∈ s).card := by
  unfold countParts
  calc
    _ = ∑ s ∈ distinctPartitions m, ((Icc 1 j).filter fun c => (j, c) ∈ s).card := by
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨hs, hnd⟩ := mem_filter.mp hs
      have hvalid := ((mem_nColorPartitions m s).mp hs).1
      rw [← Multiset.toFinset_card_of_nodup (hnd.filter _)]
      apply card_bij (fun p _ => p.2)
      · rintro ⟨k, c⟩ hp
        obtain ⟨hp, hsize⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)
        change k = j at hsize
        subst k
        exact mem_filter.mpr ⟨mem_Icc.mpr (hvalid (j, c) hp), hp⟩
      · intro p hp q hq heq
        have hpj := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)).2
        have hqj := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hq)).2
        exact Prod.ext (hpj.trans hqj.symm) heq
      · intro c hc
        exact ⟨(j, c), Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
          ⟨(mem_filter.mp hc).2, rfl⟩), rfl⟩
    _ = _ := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm

-- Insertion of a marked part preserves distinctness exactly when the part was absent.
private theorem card_with_color {m j c : ℕ} (hc : c ∈ Icc 1 j) :
    ((distinctPartitions (m + j)).filter fun s => (j, c) ∈ s).card =
      ((distinctPartitions m).filter fun s => (j, c) ∉ s).card := by
  let insertPart : Multiset (ℕ × ℕ) ↪ Multiset (ℕ × ℕ) :=
    ⟨Multiset.cons (j, c), fun _ _ => (Multiset.cons_inj_right (j, c)).mp⟩
  have h : (distinctPartitions (m + j)).filter (fun s => (j, c) ∈ s) =
      ((distinctPartitions m).filter fun s => (j, c) ∉ s).map insertPart := by
    ext s
    simp only [mem_filter, distinctPartitions, mem_nColorPartitions, mem_map, insertPart]
    constructor
    · rintro ⟨⟨⟨hvalid, hsum⟩, hnd⟩, hmem⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
      simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.nodup_cons] at hvalid hsum hnd
      exact ⟨t, ⟨⟨⟨hvalid.2, by omega⟩, hnd.2⟩, hnd.1⟩, rfl⟩
    · rintro ⟨t, ⟨⟨⟨hvalid, hsum⟩, hnd⟩, habsent⟩, he⟩
      change (j, c) ::ₘ t = s at he
      subst s
      simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.nodup_cons, Multiset.mem_cons_self, and_true, hsum, add_comm j m]
      exact ⟨⟨mem_Icc.mp hc, hvalid⟩, habsent, hnd⟩
  rw [h, card_map]

private theorem countParts_add (m j : ℕ) :
    countParts (m + j) j + countParts m j = j * (distinctPartitions m).card := by
  rw [countParts_eq_sum_colors, countParts_eq_sum_colors, ← sum_add_distrib]
  calc
    _ = ∑ _c ∈ Icc 1 j, (distinctPartitions m).card := by
      refine sum_congr rfl fun c hc => ?_
      rw [card_with_color hc, add_comm]
      exact card_filter_add_card_filter_not (s := distinctPartitions m) (fun s => (j, c) ∈ s)
    _ = _ := by simp [Nat.card_Icc]

private theorem countParts_eq_zero_of_lt {m j : ℕ} (h : m < j) : countParts m j = 0 := by
  apply sum_eq_zero
  intro s hs
  apply Multiset.card_eq_zero.mpr
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hsize⟩ := Multiset.mem_filter.mp hp
  have hsum := ((mem_nColorPartitions m s).mp (mem_filter.mp hs).1).2
  have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)
  omega

/-- **Generating function for parts of a given size in distinct $n$-color partitions.** Call an
$n$-color partition distinct when no colored part occurs more than once. For a natural number
$j$, let $Q(D, j, m)$ be the total number of parts of size $j$ (of any color) over the distinct
$n$-color partitions of $m$, and let $C(D, m)$ be the number of distinct $n$-color partitions of
$m$. Then, as formal power series in $q$ over $\mathbb{Q}$,
$$\sum_{m \ge 0} Q(D, j, m) \, q^m = \frac{j q^j}{1 + q^j} \sum_{m \ge 0} C(D, m) \, q^m.$$

The paper assumes $j \ge 1$; for $j = 0$ both sides vanish.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 11 (`integers-2025-A94-thm-11`). -/
public theorem nColor_distinctPartsCountOf_generatingFunction (j : ℕ) :
    (PowerSeries.mk fun n =>
        ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup), (s.filter fun p => p.1 = j).card :
          ℕ) : ℚ)) =
      (j : ℚ⟦X⟧) * X ^ j * (1 + X ^ j)⁻¹ *
        PowerSeries.mk fun n => (((nColorPartitions n).filter fun s => s.Nodup).card : ℚ) := by
  let A : ℚ⟦X⟧ := PowerSeries.mk fun n => (countParts n j : ℚ)
  let D : ℚ⟦X⟧ := PowerSeries.mk fun n => ((distinctPartitions n).card : ℚ)
  change A = (j : ℚ⟦X⟧) * X ^ j * (1 + X ^ j)⁻¹ * D
  by_cases hj : j = 0
  · subst j
    ext n
    simp [A, countParts_eq_sum_colors]
  have h : (1 + X ^ j) * A = X ^ j * ((j : ℚ⟦X⟧) * D) := by
    ext n
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul', coeff_X_pow_mul']
    simp only [A, D, coeff_mk, coeff_natCast_mul]
    split_ifs with hn
    · have hc := countParts_add (n - j) j
      rw [Nat.sub_add_cancel hn] at hc
      exact_mod_cast hc
    · simp [countParts_eq_zero_of_lt (Nat.lt_of_not_ge hn)]
  have hinv : ((1 + X ^ j : ℚ⟦X⟧)⁻¹) * (1 + X ^ j) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [hj])
  calc
    A = (1 + X ^ j)⁻¹ * ((1 + X ^ j) * A) := by rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [h]; ac_rfl

private noncomputable def plusLambert (j : ℕ) : ℚ⟦X⟧ :=
  (j : ℚ⟦X⟧) * X ^ j * (1 + X ^ j)⁻¹

private noncomputable def minusLambert (j : ℕ) : ℚ⟦X⟧ :=
  (j : ℚ⟦X⟧) * X ^ j * (1 - X ^ j)⁻¹

private theorem plusLambert_eq_sub {j : ℕ} (hj : j ≠ 0) :
    plusLambert j = minusLambert j - minusLambert (2 * j) := by
  have hj' : 2 * j ≠ 0 := Nat.mul_ne_zero (by decide) hj
  let a : ℚ⟦X⟧ := 1 - X ^ j
  let b : ℚ⟦X⟧ := 1 + X ^ j
  let c : ℚ⟦X⟧ := 1 - X ^ (2 * j)
  have ha : constantCoeff a = 1 := by simp [a, hj]
  have hb : constantCoeff b = 1 := by simp [b, hj]
  have hc : constantCoeff c = 1 := by simp [c, hj']
  have hab : a * b = c := by
    dsimp [a, b, c]
    rw [mul_comm 2 j, pow_mul]
    ring
  have hunit : IsUnit (a * b) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (ha ▸ isUnit_one)).mul
      (PowerSeries.isUnit_iff_constantCoeff.mpr (hb ▸ isUnit_one))
  apply hunit.mul_left_cancel
  rw [hab]
  have hA := PowerSeries.mul_inv_cancel a (ha ▸ one_ne_zero)
  have hB := PowerSeries.mul_inv_cancel b (hb ▸ one_ne_zero)
  have hC := PowerSeries.mul_inv_cancel c (hc ▸ one_ne_zero)
  change c * ((j : ℚ⟦X⟧) * X ^ j * b⁻¹) =
    c * ((j : ℚ⟦X⟧) * X ^ j * a⁻¹ - ((2 * j : ℕ) : ℚ⟦X⟧) * X ^ (2 * j) * c⁻¹)
  rw [mul_sub]
  calc
    _ = (j : ℚ⟦X⟧) * X ^ j * a := by
      rw [← hab]
      linear_combination ((j : ℚ⟦X⟧) * X ^ j * a) * hB
    _ = _ := by
      conv_rhs =>
        arg 1
        rw [← hab]
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm 2 j, pow_mul]
      dsimp [a, b] at hA hB ⊢
      linear_combination (-(j : ℚ⟦X⟧) * X ^ j * (1 + X ^ j)) * hA +
        (2 * (j : ℚ⟦X⟧) * (X ^ j) ^ 2) * hC

private theorem coeff_minusLambert {j : ℕ} (hj : 0 < j) (t : ℕ) :
    coeff t (minusLambert j) = if 0 < t ∧ j ∣ t then (j : ℚ) else 0 := by
  let E := expand j hj.ne' (R := ℚ)
  let S : ℚ⟦X⟧ := mk 1
  have he : E S * (1 - X ^ j) = 1 := by
    simpa [E, S, map_mul, map_sub] using congrArg (expand j hj.ne' (R := ℚ))
      (mk_one_mul_one_sub_eq_one ℚ)
  have hInv : (1 - X ^ j : ℚ⟦X⟧)⁻¹ = E S := by
    have h : (1 - X ^ j : ℚ⟦X⟧) * (1 - X ^ j)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp [hj.ne'])
    calc
      _ = (E S * (1 - X ^ j)) * (1 - X ^ j)⁻¹ := by rw [he, one_mul]
      _ = _ := by rw [mul_assoc, h, mul_one]
  have hSeries : X ^ j * E S = E (X * S) := by simp [E, map_mul]
  rw [minusLambert, hInv, mul_assoc, hSeries, coeff_natCast_mul]
  change (j : ℚ) * coeff t (expand j hj.ne' (X * S)) = _
  have hcoeff (n : ℕ) : coeff n (X * S) = if 0 < n then 1 else 0 := by
    cases n <;> simp [S]
  rw [coeff_expand]
  by_cases hd : j ∣ t
  · have h : (0 < t / j) ↔ 0 < t := by
      obtain ⟨k, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ hj]
      simp [Nat.pos_iff_ne_zero, hj.ne']
    rw [ite_eq_left hd, hcoeff]
    simp [hd, h]
  · simp [hd]

private theorem sum_doubled {m t : ℕ} (ht : t ≤ m) :
    ∑ j ∈ Icc 1 m, coeff t (minusLambert (2 * j)) =
      ∑ j ∈ (Icc 1 m).filter Even, coeff t (minusLambert j) := by
  classical
  calc
    _ = ∑ j ∈ (Icc 1 m).filter (fun j => 2 * j ≤ m), coeff t (minusLambert (2 * j)) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj hb
      have hpos : 0 < 2 * j := by have := (mem_Icc.mp hj).1; omega
      have hgt : t < 2 * j := ht.trans_lt (by simpa [hj] using hb)
      rw [coeff_minusLambert hpos]
      split_ifs with h
      · exact (not_lt_of_ge (Nat.le_of_dvd h.1 h.2) hgt).elim
      · rfl
    _ = _ := by
      refine sum_nbij' (fun j => 2 * j) (fun j => j / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        simp only [mem_filter, mem_Icc] at hj ⊢
        exact ⟨⟨by omega, hj.2⟩, even_two_mul j⟩
      · intro j hj
        simp only [mem_filter, mem_Icc] at hj ⊢
        obtain ⟨k, hk⟩ := hj.2
        omega
      · intro j _
        omega
      · intro j hj
        obtain ⟨k, hk⟩ := (mem_filter.mp hj).2
        omega

private theorem coeff_sum_plusLambert (m t : ℕ) (ht : t ≤ m) :
    coeff t (∑ j ∈ Icc 1 m, plusLambert j) =
      ∑ j ∈ (Icc 1 m).filter Odd, if 0 < t ∧ j ∣ t then (j : ℚ) else 0 := by
  classical
  have hp : ∑ j ∈ Icc 1 m, plusLambert j =
      ∑ j ∈ Icc 1 m, (minusLambert j - minusLambert (2 * j)) := by
    refine sum_congr rfl fun j hj => plusLambert_eq_sub (Nat.ne_of_gt (mem_Icc.mp hj).1)
  rw [hp, sum_sub_distrib, map_sub, map_sum, map_sum, sum_doubled ht]
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 m) Even (fun j => coeff t (minusLambert j))
  simp only [Nat.not_even_iff_odd] at hsplit
  rw [← hsplit, add_sub_cancel_left]
  refine sum_congr rfl fun j hj => coeff_minusLambert (mem_Icc.mp (mem_filter.mp hj).1).1 t

private theorem card_eq_sum_size_card {s : Multiset (ℕ × ℕ)} {m : ℕ}
    (hs : s ∈ nColorPartitions m) :
    s.card = ∑ j ∈ Icc 1 m, (s.filter fun p => p.1 = j).card := by
  have hs' := (mem_nColorPartitions m s).mp hs
  have hbounded : ∀ j ∈ s.map Prod.fst, j ∈ Icc 1 m := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hj
    refine mem_Icc.mpr ⟨(hs'.1 p hp).1.trans (hs'.1 p hp).2, ?_⟩
    rw [← hs'.2]
    exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)
  simpa only [Multiset.count_map, Multiset.card_map, @eq_comm ℕ] using
    (Multiset.sum_count_eq_card hbounded).symm

-- Divisors of a positive `t ≤ m` already lie in the range of sizes `1, …, m`.
private theorem sum_odd_sizes_dvd_eq_sigmaOdd {m t : ℕ} (ht : 0 < t) (htm : t ≤ m) :
    (∑ j ∈ (Icc 1 m).filter Odd, if j ∣ t then j else 0) = sigmaOdd t := by
  classical
  rw [← sum_filter, sigmaOdd_eq_sum_odd_divisors]
  congr 1
  ext j
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, hjodd⟩, hjdvd⟩
    exact ⟨⟨hjdvd, ht.ne'⟩, hjodd⟩
  · rintro ⟨hj, hjodd⟩
    have hjmem := Nat.mem_divisors.mpr hj
    exact ⟨⟨⟨Nat.pos_of_mem_divisors hjmem, (Nat.divisor_le hjmem).trans htm⟩, hjodd⟩, hj.1⟩

-- Sum the fixed-size count identity coefficientwise. A coefficient of degree `m` only
-- needs sizes up to `m`, and the constant coefficient of the Lambert sum is zero.
private theorem total_distinct_parts (m : ℕ) :
    (∑ s ∈ distinctPartitions m, s.card) =
      ∑ k ∈ Icc 1 m, sigmaOdd k * (distinctPartitions (m - k)).card := by
  classical
  let D : ℚ⟦X⟧ := mk fun n => ((distinctPartitions n).card : ℚ)
  let L : ℚ⟦X⟧ := ∑ j ∈ Icc 1 m, plusLambert j
  have hsize : (∑ s ∈ distinctPartitions m, s.card) = ∑ j ∈ Icc 1 m, countParts m j := by
    unfold countParts
    rw [sum_comm]
    exact sum_congr rfl fun s hs => card_eq_sum_size_card (mem_filter.mp hs).1
  have hgen (j : ℕ) : (countParts m j : ℚ) = coeff m (plusLambert j * D) := by
    simpa only [coeff_mk, countParts, distinctPartitions, plusLambert, D] using
      congrArg (coeff m) (nColor_distinctPartsCountOf_generatingFunction j)
  have hcoeff (t : ℕ) (htm : t ≤ m) : coeff t L = if 0 < t then (sigmaOdd t : ℚ) else 0 := by
    rw [show L = ∑ j ∈ Icc 1 m, plusLambert j from rfl, coeff_sum_plusLambert m t htm]
    by_cases ht : 0 < t
    · simp only [ht, true_and, ite_true]
      exact_mod_cast sum_odd_sizes_dvd_eq_sigmaOdd ht htm
    · simp [ht]
  have hL : coeff m (L * D) = (∑ k ∈ Icc 1 m,
      (sigmaOdd k : ℚ) * (distinctPartitions (m - k)).card) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a L * coeff b D), Nat.range_succ_eq_Icc_zero]
    rw [← Finset.insert_Icc_succ_left_eq_Icc (Nat.zero_le m)]
    change (∑ k ∈ insert 0 (Icc 1 m), coeff k L * coeff (m - k) D) = _
    rw [sum_insert (by simp), hcoeff 0 (Nat.zero_le _)]
    simp only [Nat.lt_irrefl, ite_false, zero_mul, zero_add]
    refine sum_congr rfl fun k hk => ?_
    have hkpos : 0 < k := (mem_Icc.mp hk).1
    rw [hcoeff k (mem_Icc.mp hk).2, ite_eq_left hkpos]
    simp only [D, coeff_mk]
  have hrat : ((∑ s ∈ distinctPartitions m, s.card : ℕ) : ℚ) =
      ∑ k ∈ Icc 1 m, (sigmaOdd k : ℚ) * (distinctPartitions (m - k)).card := by
    rw [hsize, Nat.cast_sum, ← hL]
    simp_rw [hgen, ← map_sum]
    rw [← sum_mul]
  exact_mod_cast hrat

/-- **Odd divisor sums count the parts of distinct $n$-color partitions.** Call an $n$-color
partition distinct when no colored part occurs more than once. For $m \ge 1$, let $C_o(D, m)$
(resp. $C_e(D, m)$) be the total number of parts over the distinct $n$-color partitions of $m$
with an odd (resp. even) number of parts, and for $r \ge 0$ let $C(D, r)$ be the number of
distinct $n$-color partitions of $r$. Then
$$C_o(D, m) + C_e(D, m) = \sum_{k=1}^{m} \sigma_{\mathrm{odd}}(k) \, C(D, m - k),$$
where $\sigma_{\mathrm{odd}}(k)$ is the sum of the odd divisors of $k$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 7 (`integers-2025-A94-cor-7`). -/
public theorem nColor_distinctTotalParts_eq_sum_sigmaOdd (m : ℕ) (hm : 1 ≤ m) :
    (∑ s ∈ (nColorPartitions m).filter (fun s => s.Nodup ∧ Odd s.card), s.card) +
        ∑ s ∈ (nColorPartitions m).filter (fun s => s.Nodup ∧ Even s.card), s.card =
      ∑ k ∈ Finset.Icc 1 m, sigmaOdd k * ((nColorPartitions (m - k)).filter fun s => s.Nodup).card
    := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  classical
  have hsplit := sum_filter_add_sum_filter_not ((nColorPartitions (m + 1)).filter Multiset.Nodup)
    (fun s => Odd s.card) Multiset.card
  simp only [filter_filter, Nat.not_odd_iff_even] at hsplit
  exact hsplit.trans (total_distinct_parts (m + 1))

end MetaMathlibExt
