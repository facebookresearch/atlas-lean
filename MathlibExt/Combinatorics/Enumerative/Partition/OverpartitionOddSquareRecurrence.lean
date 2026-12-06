/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.Partition.Overpartition
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import MathlibExt.Combinatorics.Enumerative.Partition.OddDistinctsPentagonalRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand
import MathlibExt.Combinatorics.Enumerative.PentagonalNumber

/-!
# Square and pentagonal identities for overpartitions into odd parts

The odd-part overpartition generating function times the square theta series at `-X²`
is the square theta series at `X`. Comparing coefficients gives
`MetaMathlibExt.overpartitionOdd_square_recurrence`.

Multiplying the odd-part overpartition series by Euler's pentagonal series cancels
its odd Euler denominators. The remaining factors are the distinct odd-part series
and Euler's pentagonal series at `X²`. At every degree `n : ℕ`, this gives
`MetaMathlibExt.overpartitionOdd_pentagonal_sum_eq_oddDistincts`. Multiplying by the ordinary
partition generating function and comparing coefficients gives
`MetaMathlibExt.overpartitionOdd_eq_sum_partition_pentagonal` for every natural number `n`.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, pp. 1–13: Theorem 5 (p. 4), equation (2.5) (p. 5),
  Theorem 7 (p. 7), equation (3.2) (p. 8), and Theorem 13 and Corollary 4 (p. 11).
  https://math.colgate.edu/~integers/aa60/aa60.pdf
* Leonhard Euler, *Evolutio producti infiniti $(1-x)(1-x^2)(1-x^3)(1-x^4)(1-x^5)(1-x^6)$
  etc. in seriem simplicem*, Acta Academiae Scientiarum Imperialis Petropolitanae,
  vol. 1780, part I (1783), pp. 47–55 (the pentagonal number theorem).
  https://scholarlycommons.pacific.edu/euler-works/541/
-/

namespace MetaMathlibExt

/-- **Overpartitions into odd parts.** For a natural number $n$, $\mathrm{po}(n)$ is the
number of overpartitions of $n$ all of whose parts are odd.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, title and Section 1 (values `po(0), …, po(10)`
listed after Theorem 5). -/
@[expose] public noncomputable def overpartitionOddPartsCount (n : ℕ) : ℕ :=
  Nat.card {O : Nat.Overpartition n // ∀ a ∈ O.toPartition.parts, Odd a}

/-- **Overpartitions of zero into odd parts.** The number $\mathrm{po}(0)$ of overpartitions
of $0$ into odd parts equals $1$: the empty overpartition is the only one.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, value `po(0) = 1` listed after Theorem 5. -/
public theorem overpartitionOddPartsCount_zero : overpartitionOddPartsCount 0 = 1 := by
  unfold overpartitionOddPartsCount
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨Nat.Overpartition.ofPartition default, fun a ha => ?_⟩, fun y => ?_⟩
  · simp [Nat.Overpartition.ofPartition_toPartition, Nat.Partition.partition_zero_parts] at ha
  · exact Subtype.ext (Nat.Overpartition.eq_of_zero _ _)

namespace overpartitionOdd_square_recurrence

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-- **Generating function of overpartitions into odd parts.** Each positive
multiplicity of an odd part size is weighted by two, for its two overlining choices,
and partitions with an even part contribute nothing. -/
public noncomputable abbrev _root_.MetaMathlibExt.overpartitionOddPartsSeries :=
  Nat.Partition.genFun (fun i _ => if Odd i then (2 : ℤ) else 0)

private noncomputable abbrev allSeries := Nat.Partition.genFun (fun _ _ => (2 : ℤ))

/-- **Coefficients of the odd-part overpartition series.** The coefficient at `X^n`
counts the overpartitions of `n` into odd parts, since each distinct size in an odd
partition may be overlined independently. -/
public theorem _root_.MetaMathlibExt.coeff_overpartitionOddPartsSeries (n : ℕ) :
    overpartitionOddPartsSeries.coeff n = overpartitionOddPartsCount n := by
  classical
  let eligible (p : n.Partition) := ∀ a ∈ p.parts, Odd a
  let e : {O : Nat.Overpartition n // eligible O.toPartition} ≃
      Σ p : n.Partition, {s : ↥p.parts.toFinset.powerset // eligible p} :=
    { toFun := fun ⟨O, h⟩ => ⟨O.toPartition, ⟨⟨O.overlines,
        Finset.mem_powerset.mpr O.overlines_subset⟩, h⟩⟩
      invFun := fun ⟨p, s, h⟩ => ⟨⟨p, s, Finset.mem_powerset.mp s.property⟩, h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [overpartitionOddPartsCount, Nat.card_congr e, Nat.card_sigma, Nat.cast_sum,
    Nat.Partition.coeff_genFun]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finsupp.prod, Multiset.toFinsupp_support]
  by_cases h : eligible p
  · rw [Finset.prod_congr rfl (g := fun _ => (2 : ℤ))
        (fun a ha => ite_eq_left (h a (Multiset.mem_toFinset.mp ha)))]
    simp [h, Nat.card_eq_fintype_card]
  · obtain ⟨a, ha, ho⟩ : ∃ a ∈ p.parts, ¬ Odd a := by simpa [eligible] using h
    rw [Finset.prod_eq_zero (Multiset.mem_toFinset.mpr ha) (ite_eq_right ho)]
    simp [h, Nat.card_eq_fintype_card]

/-- Local factor for any positive part size `i`. -/
private noncomputable def factor (i : ℕ) : ℤ⟦X⟧ :=
  1 + ∑' j : ℕ, (2 : ℤ) • X ^ (i * (j + 1))

private lemma factor_mul_sub (i : ℕ) (hi : i ≠ 0) :
    factor i * (1 - X ^ i) = 1 + X ^ i := by
  let y := (X : ℤ⟦X⟧) ^ i
  have hy : constantCoeff y = 0 := by simp [y, hi]
  have hsum := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy
  have hgeom := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy
  have h : factor i = 1 + (2 * y) * ∑' j : ℕ, y ^ j := by
    unfold factor
    rw [← hsum.tsum_mul_left]
    congr 1
    apply tsum_congr
    intro j
    simp [y, pow_mul, pow_succ', two_mul, add_mul]
  change factor i * (1 - y) = 1 + y
  rw [h]
  linear_combination 2 * y * hgeom

private lemma sub_ne (i : ℕ) (hi : i ≠ 0) : (1 : ℤ⟦X⟧) - X ^ i ≠ 0 := by
  intro h
  simpa [hi] using congrArg constantCoeff h

private lemma rescale_factor (i : ℕ) (hi : i ≠ 0) :
    (if Odd i then factor i else 1) * rescale (-1 : ℤ) (factor i) =
      if Odd i then 1 else factor i := by
  have h := congrArg (rescale (-1 : ℤ)) (factor_mul_sub i hi)
  simp only [map_mul, map_sub, map_add, map_one, map_pow, rescale_X, map_neg, neg_one_mul] at h
  by_cases ho : Odd i
  · simp only [ho, ite_true]
    rw [ho.neg_pow, sub_neg_eq_add, ← sub_eq_add_neg] at h
    apply mul_right_cancel₀ (b := 1 + X ^ i)
    · intro he
      simpa [hi] using congrArg constantCoeff he
    · rw [mul_assoc, h, factor_mul_sub i hi, one_mul]
  · have he := Nat.not_odd_iff_even.mp ho
    simp only [ho, ite_false, one_mul]
    rw [he.neg_pow] at h
    exact mul_right_cancel₀ (sub_ne i hi) (h.trans (factor_mul_sub i hi).symm)

private lemma expand_factor (i : ℕ) (hi : i ≠ 0) :
    expand 2 two_ne_zero (factor i) = factor (2 * i) := by
  have h := congrArg (expand 2 two_ne_zero (R := ℤ)) (factor_mul_sub i hi)
  simp only [map_mul, map_sub, map_pow, map_add, map_one, expand_X, ← pow_mul] at h
  have hn := mul_ne_zero two_ne_zero hi
  exact mul_right_cancel₀ (sub_ne _ hn) (h.trans (factor_mul_sub _ hn).symm)

private lemma hasProd_oddSeries :
    HasProd (fun j : ℕ => if Odd (j + 1) then factor (j + 1) else 1)
      overpartitionOddPartsSeries := by
  apply (Nat.Partition.hasProd_genFun (fun i _ => if Odd i then (2 : ℤ) else 0)).congr_fun
  intro j
  by_cases h : Odd (j + 1) <;> simp [h, factor, PowerSeries.smul_eq_C_mul]

private lemma continuous_expand_two : Continuous (expand 2 two_ne_zero (R := ℤ)) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  by_cases hd : 2 ∣ n
  · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / 2)).tendsto F
  · simp [coeff_expand, hd]

/-- Multiplication by the twisted unrestricted series cancels each odd-part factor.
The remaining even-part factors give the unrestricted series at `X²`. -/
private lemma odd_mul_rescale_all :
    overpartitionOddPartsSeries * rescale (-1 : ℤ) allSeries = expand 2 two_ne_zero allSeries := by
  have hAll : HasProd (fun j => factor (j + 1)) allSeries :=
    Nat.Partition.hasProd_genFun _
  have hR : Continuous (rescale (-1 : ℤ)) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    simp only [coeff_rescale]
    exact ((WithPiTopology.continuous_coeff ℤ n).const_mul _).tendsto F
  let f (j : ℕ) : ℤ⟦X⟧ := if Odd (j + 1) then 1 else factor (j + 1)
  have hP : HasProd f (overpartitionOddPartsSeries * rescale (-1 : ℤ) allSeries) :=
    (hasProd_oddSeries.mul (hAll.map _ hR)).congr_fun fun j =>
      (rescale_factor _ j.succ_ne_zero).symm
  have hEven : HasProd (fun j => f (2 * j)) 1 := by
    apply hasProd_one.congr_fun
    simp [f, parity_simps]
  have hOddIdx : HasProd (fun j => f (2 * j + 1)) (expand 2 two_ne_zero allSeries) := by
    apply (hAll.map _ continuous_expand_two).congr_fun
    intro j
    have he : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
    simp only [f, Nat.not_odd_iff_even.mpr he, ite_false, Function.comp_apply,
      expand_factor _ j.succ_ne_zero]
    congr 1
  simpa using hP.unique (hEven.even_mul_odd hOddIdx)

private noncomputable abbrev shiftedTheta :=
  expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)

/-- If `G` counts all overpartitions, then `θ(X) G(-X) = θ(-X²) G(X²) = 1`. -/
private lemma series_identity : shiftedTheta * overpartitionOddPartsSeries = squareThetaSeries := by
  have h : squareThetaSeries * rescale (-1 : ℤ) allSeries = 1 := theta_mul_rescale_genFun
  have hr := congrArg (rescale (-1 : ℤ)) h
  simp only [map_mul, rescale_rescale, neg_mul_neg, one_mul, rescale_one, RingHom.id_apply,
    map_one] at hr
  have he := congrArg (expand 2 two_ne_zero (R := ℤ)) hr
  rw [map_mul, map_one] at he
  calc
    shiftedTheta * overpartitionOddPartsSeries =
        shiftedTheta * (overpartitionOddPartsSeries * rescale (-1 : ℤ) allSeries) *
          squareThetaSeries := by
          linear_combination -(shiftedTheta * overpartitionOddPartsSeries) * h
    _ = squareThetaSeries := by rw [odd_mul_rescale_all, he, one_mul]

private lemma shifted_at_square (k : ℕ) (hk : k ≠ 0) :
    shiftedTheta.coeff (2 * k ^ 2) = 2 * (-1 : ℤ) ^ k := by
  have hm : k ^ 2 ∈ (Finset.Icc 1 (k ^ 2)).image (fun m => m ^ 2) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, Nat.le_self_pow (by decide) _⟩, rfl⟩
  rw [coeff_expand_mul, coeff_rescale, coeff_squareThetaSeries, ite_eq_right (pow_ne_zero _ hk),
    ite_eq_left hm, mul_comm]
  congr 1
  apply neg_one_pow_congr
  simp [sq, parity_simps]

private lemma shifted_off_square (i : ℕ) (hi : i ≠ 0) (h : ∀ k : ℕ, 2 * k ^ 2 ≠ i) :
    shiftedTheta.coeff i = 0 := by
  by_cases hd : 2 ∣ i
  · obtain ⟨j, rfl⟩ := hd
    have hj : j ≠ 0 := by omega
    have hs : j ∉ (Finset.Icc 1 j).image (fun m => m ^ 2) := by
      rintro hm
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hm
      exact h m rfl
    rw [coeff_expand_mul, coeff_rescale, coeff_squareThetaSeries, ite_eq_right hj,
      ite_eq_right hs, mul_zero]
  · exact coeff_expand_of_not_dvd _ _ _ hd

/-- **Euler cancellation for the odd-part overpartition series.** If `D` is the
coefficientwise product of `1 + X^(2*j+1)` over natural numbers `j`, then Euler's
pentagonal series times the odd-part overpartition series equals `D` times Euler's
pentagonal series at `X²`. -/
public lemma _root_.MetaMathlibExt.pentagonal_mul_overpartitionOddPartsSeries {D : ℤ⟦X⟧}
    (hD : HasProd (fun j : ℕ => (1 : ℤ⟦X⟧) + X ^ (2 * j + 1)) D) :
    pentagonalSeries ℤ * overpartitionOddPartsSeries =
      expand 2 two_ne_zero (pentagonalSeries ℤ) * D := by
  let f (j : ℕ) : ℤ⟦X⟧ := if Odd (j + 1) then 1 + X ^ (j + 1) else 1 - X ^ (j + 1)
  have hEuler := WithPiTopology.hasProd_one_sub_X_pow ℤ
  have hcancel : HasProd f (overpartitionOddPartsSeries * pentagonalSeries ℤ) := by
    refine (hasProd_oddSeries.mul hEuler).congr_fun fun j => ?_
    by_cases hj : Odd (j + 1) <;> simp [f, hj, factor_mul_sub]
  have hsplit : HasProd f (D * expand 2 two_ne_zero (pentagonalSeries ℤ)) := by
    apply HasProd.even_mul_odd (f := f)
    · exact hD.congr_fun fun j => by simp [f, parity_simps]
    · refine (hEuler.map _ continuous_expand_two).congr_fun fun j => ?_
      have he : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
      simp only [Function.comp_apply, f, Nat.not_odd_iff_even.mpr he, ite_false,
        map_sub, map_one, map_pow, expand_X, ← pow_mul]
      rw [Nat.mul_add]
  simpa only [mul_comm] using hcancel.unique hsplit

/- The convolution with a dilated Euler series, indexed with the paper's plus sign. -/
private lemma coeff_expanded_pentagonal_mul (d : ℕ) (hd : d ≠ 0) (F : ℤ⟦X⟧) (n : ℕ) :
    coeff n (expand d hd (pentagonalSeries ℤ) * F) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k => d * pentagonal (-k) ≤ n),
        (-1 : ℤ) ^ k.natAbs * coeff (n - d * pentagonal (-k)) F := by
  let s := Finset.Icc (-(n : ℤ)) n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ s,
          if d * pentagonal j = i then (j.negOnePow : ℤ) * coeff (n - i) F else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [coeff_expand_pentagonalSeries d hd (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = ∑ j ∈ s.filter (fun j => d * pentagonal j ≤ n),
          (j.negOnePow : ℤ) * coeff (n - d * pentagonal j) F := by
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : d * pentagonal j ≤ n
      · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem (d * pentagonal j)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hj ?_
        exact h ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    _ = _ := by
      symm
      refine Finset.sum_nbij' (fun k => -k) (fun j => -j) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [s, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨⟨by omega, by omega⟩, hk.2⟩
      · intro j hj
        simp only [s, Finset.mem_filter, Finset.mem_Icc, neg_neg] at hj ⊢
        exact ⟨⟨by omega, by omega⟩, hj.2⟩
      · intro k _
        exact neg_neg k
      · intro j _
        exact neg_neg j
      · intro k _
        have h : (k.negOnePow : ℤ) = (-1 : ℤ) ^ k.natAbs := by
          simpa only [Int.cast_id] using Int.coe_negOnePow ℤ k
        rw [Int.negOnePow_neg, h]

end overpartitionOdd_square_recurrence

open overpartitionOdd_square_recurrence in
/-- **Square recurrence for overpartitions into odd parts.** Write $\mathrm{po}(m)$ for the
number of overpartitions of $m$ into odd parts. For every natural number $n$, the sum
$\mathrm{po}(n) + 2 \sum_{k \ge 1,\ 2k^2 \le n} (-1)^k \, \mathrm{po}(n - 2k^2)$ equals $1$ if
$n = 0$, equals $2$ if $n = m^2$ for some integer $m \ge 1$, and equals $0$ otherwise.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 5 (`integers-2026-A60-thm-5`). -/
public theorem overpartitionOdd_square_recurrence (n : ℕ) :
    (overpartitionOddPartsCount n : ℤ)
        + 2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 2 * k ^ 2 ≤ n),
          (-1 : ℤ) ^ k * (overpartitionOddPartsCount (n - 2 * k ^ 2) : ℤ)
      = if n = 0 then 1 else if n ∈ (Finset.Icc 1 n).image (fun m => m ^ 2) then 2 else 0 := by
  rw [← coeff_squareThetaSeries, ← series_identity, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- Only degree zero and twice the positive squares contribute to the convolution.
  let S := (Finset.Icc 1 n).filter fun k => 2 * k ^ 2 ≤ n
  let degrees := S.image (fun k => 2 * k ^ 2)
  have hsub : insert 0 degrees ⊆ Finset.range (n + 1) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  have hzero : 0 ∉ degrees := by
    intro h
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    simp_all
  have hinj : Set.InjOn (fun k : ℕ => 2 * k ^ 2) S := by
    intro a _ b _ hab
    change 2 * a ^ 2 = 2 * b ^ 2 at hab
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.eq_of_mul_eq_mul_left (by decide) hab)
  rw [← Finset.sum_subset hsub fun i hi hiS => by
    have hi₀ : i ≠ 0 := fun h => hiS (h ▸ Finset.mem_insert_self ..)
    have hmiss (k : ℕ) (hk : 2 * k ^ 2 = i) : False := by
      have hk₀ : k ≠ 0 := by rintro rfl; simp_all
      have hki := Nat.le_self_pow (by decide : 2 ≠ 0) k
      have hin := Finset.mem_range.mp hi
      apply hiS (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, ?_, hk⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [shifted_off_square i hi₀ hmiss, zero_mul]]
  have h₀ : shiftedTheta.coeff 0 = 1 := by
    simpa [shiftedTheta, PowerSeries.coeff_expand, PowerSeries.coeff_rescale] using
      coeff_squareThetaSeries_small.1
  rw [Finset.sum_insert hzero, h₀, one_mul, Nat.sub_zero, coeff_overpartitionOddPartsSeries,
    Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  rw [shifted_at_square k (by omega), coeff_overpartitionOddPartsSeries, mul_assoc]

open PowerSeries overpartitionOdd_square_recurrence in
/-- **Overpartitions into odd parts and partitions into distinct odd parts.** Let
$\mathrm{po}(m)$ be the number of overpartitions of $m$ into odd parts and $\mathrm{pdo}(m)$
the number of partitions of $m$ into distinct odd parts. For every natural number $n$, the
sum $\sum_k (-1)^k \, \mathrm{po}(n - k(3k+1)/2)$ over the integers $k$ with
$k(3k+1)/2 \le n$ equals the sum $\sum_k (-1)^k \, \mathrm{pdo}(n - k(3k+1))$ over the
integers $k$ with $k(3k+1) \le n$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 13 (`integers-2026-A60-thm-13`). -/
public theorem overpartitionOdd_pentagonal_sum_eq_oddDistincts (n : ℕ) :
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs
          * (overpartitionOddPartsCount (n - (k * (3 * k + 1) / 2).toNat) : ℤ)
      = ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) ≤ (n : ℤ)),
          (-1 : ℤ) ^ k.natAbs
            * ((Nat.Partition.oddDistincts (n - (k * (3 * k + 1)).toNat)).card : ℤ) := by
  obtain ⟨D, hD, hcoeff⟩ := Nat.Partition.exists_hasProd_oddDistincts
  have h₁ (k : ℤ) : k * (3 * k + 1) / 2 ≤ (n : ℤ) ↔ pentagonal (-k) ≤ n := by
    have h := two_mul_natCast_pentagonal_neg k
    omega
  have h₂ (k : ℤ) : k * (3 * k + 1) = ((2 * pentagonal (-k) : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, two_mul_natCast_pentagonal_neg]
  have h₂le (k : ℤ) : k * (3 * k + 1) ≤ (n : ℤ) ↔ 2 * pentagonal (-k) ≤ n := by
    rw [h₂, Int.ofNat_le]
  have h₂nat (k : ℤ) : (k * (3 * k + 1)).toNat = 2 * pentagonal (-k) := by
    rw [h₂, Int.toNat_natCast]
  simp only [h₁, ← pentagonal_neg, h₂le]
  have hl := coeff_expanded_pentagonal_mul 1 one_ne_zero overpartitionOddPartsSeries n
  have hr := coeff_expanded_pentagonal_mul 2 two_ne_zero D n
  simp only [expand_one_apply, one_mul, coeff_overpartitionOddPartsSeries] at hl
  simp only [hcoeff] at hr
  have hprod := congrArg (coeff n) (pentagonal_mul_overpartitionOddPartsSeries hD)
  refine hl.symm.trans (hprod.trans (hr.trans ?_))
  exact Finset.sum_congr rfl fun k _ => by rw [h₂nat k]

open PowerSeries overpartitionOdd_square_recurrence in
/-- **Overpartitions into odd parts from partitions and pentagonal numbers.** Let
$\mathrm{po}(m)$ be the number of overpartitions of $m$ into odd parts and $p(m)$ the number
of partitions of $m$. For every natural number $n$,
$\mathrm{po}(n) = \sum_k (-1)^{\lceil k/2 \rceil} p(n - k(3k+1)/2)$, the sum running over
the integers $k$ with $k(3k+1)/2 \le n$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 7 (`integers-2026-A60-thm-7`). -/
public theorem overpartitionOdd_eq_sum_partition_pentagonal (n : ℕ) :
    (overpartitionOddPartsCount n : ℤ)
      = ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ)),
          (-1 : ℤ) ^ ((k + 1) / 2).natAbs
            * (Fintype.card (Nat.Partition (n - (k * (3 * k + 1) / 2).toNat)) : ℤ) := by
  let s (i : ℕ) := Finset.Icc (-(i : ℤ)) i
  let e (k : ℤ) := pentagonal (-k)
  let w (k : ℤ) := (-1 : ℤ) ^ ((k + 1) / 2).natAbs
  have cast_pentagonal_neg (k : ℤ) : (pentagonal (-k) : ℤ) = k * (3 * k + 1) / 2 := by
    have h := two_mul_natCast_pentagonal_neg k
    omega
  let P := PowerSeries.mk fun i => (partitionFunction i : ℤ)
  have hP (i : ℕ) : coeff i P = (Fintype.card (Nat.Partition i) : ℤ) := by
    change coeff i (PowerSeries.mk fun m => (partitionFunction m : ℤ)) = _
    rw [mk_partitionFunction_eq_genFun, Nat.Partition.coeff_genFun]
    simp [Finsupp.prod_fun_one]
  have hseries :
      (pentagonalSeries ℤ * overpartitionOddPartsSeries) * P = overpartitionOddPartsSeries := by
    rw [mul_comm _ P, ← mul_assoc, mk_partitionFunction_mul_pentagonalSeries, one_mul]
  -- Equation (2.5) follows coefficientwise from the two proved pentagonal identities.
  have hcoeff (i : ℕ) : coeff i (pentagonalSeries ℤ * overpartitionOddPartsSeries) =
      ∑ k ∈ s i, if e k = i then w k else 0 := by
    have h := coeff_expanded_pentagonal_mul 1 one_ne_zero overpartitionOddPartsSeries i
    simp only [expand_one_apply, one_mul, coeff_overpartitionOddPartsSeries] at h
    rw [h]
    simpa only [← cast_pentagonal_neg, Int.toNat_natCast, Int.ofNat_le, Int.ofNat_inj, s, e, w]
      using (overpartitionOdd_pentagonal_sum_eq_oddDistincts i).trans
        (oddDistincts_pentagonal_recurrence i)
  -- All contributing indices at degree i ≤ n already lie in [-i, i].
  have hcoeff' (i : ℕ) (hi : i ≤ n) : coeff i (pentagonalSeries ℤ * overpartitionOddPartsSeries) =
      ∑ k ∈ s n, if e k = i then w k else 0 := by
    rw [hcoeff]
    apply Finset.sum_subset
    · intro k hk
      simp only [s, Finset.mem_Icc] at hk ⊢
      omega
    · intro k _ hk
      refine ite_eq_right fun he => hk ?_
      have h := PowerSeries.mem_Icc_of_pentagonal_le (show pentagonal (-k) ≤ i from he.le)
      simp only [s, Finset.mem_Icc] at h ⊢
      omega
  simp only [← cast_pentagonal_neg, Int.toNat_natCast, Int.ofNat_le]
  change _ = ∑ k ∈ (s n).filter (fun k => e k ≤ n),
    w k * (Fintype.card (Nat.Partition (n - e k)) : ℤ)
  rw [← coeff_overpartitionOddPartsSeries, ← hseries, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ s n,
        if e k = i then w k * (Fintype.card (Nat.Partition (n - i)) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hcoeff' i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), hP, Finset.sum_mul]
      simp only [ite_mul, zero_mul]
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : e k ≤ n
      · rw [ite_eq_left hk, Finset.sum_eq_single_of_mem (e k)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hk ?_
        exact h ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hi)

/-- **Pentagonal recurrence for overpartitions into odd parts.** Let $\mathrm{po}(j)$ be the
number of overpartitions of $j$ into odd parts. For every natural number $n$, the sum
$\sum_k (-1)^k \, \mathrm{po}(n - k(3k+1)/2)$ over the integers $k$ with $k(3k+1)/2 \le n$
equals $(-1)^{\lceil m/2 \rceil}$ if $n = m(3m+1)/2$ for some integer $m$, and $0$ otherwise.

Such an $m$ is unique, since the numbers $m(3m+1)/2$ with $m$ an integer are distinct.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 3 (`integers-2026-A60-thm-3`). -/
public theorem overpartitionOdd_pentagonal_recurrence (n : ℕ) :
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs
          * (overpartitionOddPartsCount (n - (k * (3 * k + 1) / 2).toNat) : ℤ)
      = ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          if m * (3 * m + 1) / 2 = n then (-1 : ℤ) ^ ((m + 1) / 2).natAbs else 0 :=
  (overpartitionOdd_pentagonal_sum_eq_oddDistincts n).trans (oddDistincts_pentagonal_recurrence n)

end MetaMathlibExt
