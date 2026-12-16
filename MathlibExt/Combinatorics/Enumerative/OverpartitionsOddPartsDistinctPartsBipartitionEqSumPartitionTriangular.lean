/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.PentagonalNumber
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

/-!
# Bipartitions into distinct parts from the partition function

The square recurrence for partitions with distinct even parts and Gauss's square theta
product identify the triangular generating function. Euler products then identify its product
with the partition generating function as the square of the distinct-part generating function.
Coefficient extraction gives the finite triangular sum, including degree zero.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 12 (`integers-2026-A60-thm-12`).
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

/-- **Bipartitions into distinct parts.** Let $\operatorname{pd}(m)$ be the number of partitions
of $m$ into distinct parts. For a natural number $n$, $q(n)$ is the number of ordered pairs of
partitions into distinct parts whose sizes add up to $n$, that is,
$q(n) = \sum_{k=0}^{n} \operatorname{pd}(k) \operatorname{pd}(n-k)$.

Its generating function is $\sum_{n \ge 0} q(n) x^n = (-x; x)_\infty^2$, where
$(a; x)_\infty = \prod_{i \ge 0} (1 - a x^i)$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Section 3 (definition of `q(n)` before Theorem 12). -/
public def distinctPartsBipartitionCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.Partition.distincts k).card * (Nat.Partition.distincts (n - k)).card

namespace distinctPartsBipartitionAux

open PowerSeries
open scoped PowerSeries.WithPiTopology

private noncomputable abbrev distinctSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => ((Nat.Partition.distincts n).card : ℤ)

private noncomputable abbrev partitions : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (partitionFunction n : ℤ)

private noncomputable abbrev pedSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (distinctEvenPartsCount n : ℤ)

private theorem expanded_euler_hasProd (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun j : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (j + 1)))
      (expand k hk (pentagonalSeries ℤ)) := by
  have hc : Continuous (expand k hk (R := ℤ)) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    by_cases hd : k ∣ n
    · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto F
    · simp [coeff_expand, hd]
  simpa only [Function.comp_def, map_sub, map_one, map_pow, expand_X, ← pow_mul] using
    (WithPiTopology.hasProd_one_sub_X_pow ℤ).map (expand k hk) hc

private noncomputable abbrev shiftedTheta : ℤ⟦X⟧ :=
  expand 2 two_ne_zero (rescale (-1 : ℤ) (PowerSeries.mk fun n =>
    (Nat.card {j : ℤ // j.natAbs ^ 2 = n} : ℤ)))

private noncomputable def triangularSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n =>
    if n ∈ (Finset.range (n + 1)).image (fun k => k * (k + 1) / 2) then 1 else 0

private theorem triangular_eq_shifted_mul : triangularSeries = shiftedTheta * pedSeries := by
  ext n
  rw [triangularSeries, coeff_mk]
  have hfiber (i : ℕ) (hi : i ≤ n) :
      shiftedTheta.coeff i = ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        if 2 * j.natAbs ^ 2 = i then (-1 : ℤ) ^ j.natAbs else 0 := by
    by_cases hd : 2 ∣ i
    · obtain ⟨m, rfl⟩ := hd
      rw [coeff_expand_mul, coeff_rescale, coeff_mk, ← Finset.sum_filter]
      let F := (Finset.Icc (-(n : ℤ)) n).filter (fun j => 2 * j.natAbs ^ 2 = 2 * m)
      have hcard : Nat.card {j : ℤ // j.natAbs ^ 2 = m} = F.card := by
        rw [← Nat.card_eq_finsetCard]
        refine Nat.card_congr (α := {j : ℤ // j.natAbs ^ 2 = m})
          { toFun := fun j => ⟨j, ?_⟩
            invFun := fun j => ⟨j, ?_⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        · have hle := (Nat.le_self_pow (by decide : 2 ≠ 0) j.val.natAbs).trans_eq j.property
          have hle' : j.val.natAbs ≤ n := by omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by rw [j.property]⟩
        · have hj := (Finset.mem_filter.mp j.property).2
          omega
      change _ = ∑ j ∈ F, (-1 : ℤ) ^ j.natAbs
      rw [hcard]
      calc
        (-1 : ℤ) ^ m * (F.card : ℤ) = ∑ _j ∈ F, (-1 : ℤ) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = _ := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have h := (Finset.mem_filter.mp hj).2
          have hm : j.natAbs ^ 2 = m := by omega
          rw [← hm]
          apply neg_one_pow_congr
          simp [sq, parity_simps]
    · rw [coeff_expand_of_not_dvd _ _ _ hd]
      symm
      refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
      intro hj
      exact hd ⟨j.natAbs ^ 2, hj.symm⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hcoeff :
      (∑ i ∈ Finset.range (n + 1), shiftedTheta.coeff i * pedSeries.coeff (n - i)) =
        ∑ j ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun j => 2 * j.natAbs ^ 2 ≤ n),
          (-1 : ℤ) ^ j.natAbs * (distinctEvenPartsCount (n - 2 * j.natAbs ^ 2) : ℤ) := by
    calc
      _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
          if 2 * j.natAbs ^ 2 = i then
            (-1 : ℤ) ^ j.natAbs * (distinctEvenPartsCount (n - i) : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hfiber i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          split_ifs <;> simp [pedSeries]
      _ = _ := by
        simp_rw [← Finset.sum_filter]
        calc
          _ = ∑ i ∈ Finset.range (n + 1),
              ∑ j ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun j => 2 * j.natAbs ^ 2 = i),
                (-1 : ℤ) ^ j.natAbs *
                  (distinctEvenPartsCount (n - 2 * j.natAbs ^ 2) : ℤ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
            rw [(Finset.mem_filter.mp hj).2]
          _ = _ := by
            simpa only [Finset.mem_range, Nat.lt_succ_iff] using
              Finset.sum_fiberwise_eq_sum_filter (Finset.Icc (-(n : ℤ)) n)
                (Finset.range (n + 1)) (fun j : ℤ => 2 * j.natAbs ^ 2)
                (fun j => (-1 : ℤ) ^ j.natAbs *
                  (distinctEvenPartsCount (n - 2 * j.natAbs ^ 2) : ℤ))
  rw [hcoeff]
  have hbound (j : ℤ) : 2 * j.natAbs ^ 2 ≤ n ↔ 2 * j ^ 2 ≤ (n : ℤ) := by
    rw [← Int.natAbs_sq]
    norm_cast
  have hdegree (j : ℤ) : (2 * j ^ 2).toNat = 2 * j.natAbs ^ 2 := by
    have h : ((2 * j.natAbs ^ 2 : ℕ) : ℤ) = 2 * j ^ 2 := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.natAbs_sq]
    rw [← h, Int.toNat_natCast]
  simpa only [hbound, hdegree] using (distinctEvenParts_square_recurrence n).symm

private theorem shifted_mul_euler_four :
    shiftedTheta * expand 4 (by decide) (pentagonalSeries ℤ) =
      expand 2 two_ne_zero (pentagonalSeries ℤ) ^ 2 := by
  have h := phiFiveCoreAnalog_five_pow_mul.theta_euler_product
    (PowerSeries.mk fun n => (Nat.card {j : ℤ // j.natAbs ^ 2 = n} : ℤ))
    (fun _ => coeff_mk _ _)
  have h := congrArg (expand 2 two_ne_zero (R := ℤ)) h
  simpa only [map_mul, map_pow, ← expand_mul] using h

private theorem triangular_mul_euler :
    triangularSeries * pentagonalSeries ℤ =
      expand 2 two_ne_zero (pentagonalSeries ℤ) ^ 2 := by
  have hparts : pedSeries * pentagonalSeries ℤ =
      expand 4 (by decide) (pentagonalSeries ℤ) := by
    classical
    let w (i c : ℕ) : ℤ := if Even i → c = 1 then 1 else 0
    have hw : Nat.Partition.genFun w = pedSeries := by
      ext n
      simp only [Nat.Partition.coeff_genFun, Finsupp.prod, w]
      simp_rw [Finset.prod_boole]
      rw [Finset.sum_boole, pedSeries, coeff_mk, distinctEvenPartsCount]
      congr 2
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.toFinsupp_support,
        Multiset.toFinsupp_apply, Multiset.mem_toFinset]
    let pf (i : ℕ) : ℤ⟦X⟧ := 1 + ∑' j : ℕ, w i (j + 1) • X ^ (i * (j + 1))
    have hf (i : ℕ) (hi : i ≠ 0) :
        pf i * (1 - X ^ i) = if Even i then 1 - X ^ (2 * i) else 1 := by
      by_cases he : Even i
      · have hpf : pf i = 1 + X ^ i := by
          dsimp only [pf]
          rw [tsum_eq_single 0]
          · simp [w]
          · intro j hj
            simp [w, he, hj]
        rw [hpf, ite_eq_left he, pow_mul]
        ring
      · have hzero : constantCoeff ((X : ℤ⟦X⟧) ^ i) = 0 := by simp [hi]
        have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hzero
        have hpf : pf i = ∑' j : ℕ, ((X : ℤ⟦X⟧) ^ i) ^ j := by
          simpa [pf, w, he, pow_mul] using hs.sum_add_tsum_nat_add 1
        rw [hpf, ite_eq_right he]
        exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hzero
    let f (j : ℕ) : ℤ⟦X⟧ := if Even (j + 1) then 1 - X ^ (2 * (j + 1)) else 1
    have hp : HasProd f (pedSeries * pentagonalSeries ℤ) := by
      have h := (Nat.Partition.hasProd_genFun w).mul (WithPiTopology.hasProd_one_sub_X_pow ℤ)
      rw [hw] at h
      exact h.congr_fun fun j => (hf (j + 1) j.succ_ne_zero).symm
    have hEven : HasProd (fun j => f (2 * j)) 1 := by
      apply hasProd_one.congr_fun
      simp [f, parity_simps]
    have hOdd : HasProd (fun j => f (2 * j + 1))
        (expand 4 (by decide) (pentagonalSeries ℤ)) := by
      refine (expanded_euler_hasProd 4 (by decide)).congr_fun fun j => ?_
      have he : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
      simp only [f, ite_eq_left he]
      congr 2
      omega
    exact hp.unique (by simpa only [one_mul] using hEven.even_mul_odd hOdd)
  rw [triangular_eq_shifted_mul, mul_assoc, hparts]
  exact shifted_mul_euler_four

private theorem distinct_mul_euler :
    distinctSeries * pentagonalSeries ℤ = expand 2 two_ne_zero (pentagonalSeries ℤ) := by
  have hd : HasProd (fun i => (1 : ℤ⟦X⟧) + X ^ (i + 1)) distinctSeries := by
    simpa only [Nat.Partition.countRestricted_two, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.mul_zero, Nat.mul_one, pow_zero] using
      (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide))
  have he := WithPiTopology.hasProd_one_sub_X_pow ℤ
  have hp : HasProd (fun i => (1 : ℤ⟦X⟧) - X ^ (2 * (i + 1)))
      (distinctSeries * pentagonalSeries ℤ) :=
    (hd.mul he).congr_fun fun i => by rw [mul_comm 2, pow_mul]; ring
  have htwo' := expanded_euler_hasProd 2 two_ne_zero
  exact hp.unique htwo'

private theorem series_identity : distinctSeries ^ 2 = partitions * triangularSeries := by
  have he : pentagonalSeries ℤ ≠ 0 := by
    intro h
    have hc := congrArg (coeff (pentagonal 0)) h
    simp at hc
  apply mul_right_cancel₀ (pow_ne_zero 2 he)
  calc
    distinctSeries ^ 2 * pentagonalSeries ℤ ^ 2 =
        (distinctSeries * pentagonalSeries ℤ) ^ 2 := (mul_pow _ _ _).symm
    _ = expand 2 two_ne_zero (pentagonalSeries ℤ) ^ 2 := by rw [distinct_mul_euler]
    _ = (partitions * pentagonalSeries ℤ) * (triangularSeries * pentagonalSeries ℤ) := by
      rw [triangular_mul_euler, mk_partitionFunction_mul_pentagonalSeries, one_mul]
    _ = partitions * triangularSeries * pentagonalSeries ℤ ^ 2 := by ring

private theorem triangle_le (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  by_cases hk : k = 0
  · simp [hk]
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have hkpos : 1 ≤ k := by omega
    nlinarith

private theorem triangle_injective : Function.Injective (fun k : ℕ => k * (k + 1) / 2) := by
  intro a b h
  have ha : 2 * (a * (a + 1) / 2) = a * (a + 1) := by
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
  have hb : 2 * (b * (b + 1) / 2) = b * (b + 1) := by
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self b).two_dvd
  have he := congrArg (2 * ·) h
  rw [ha, hb] at he
  nlinarith

private theorem coeff_partition_triangular (n : ℕ) :
    (partitions * triangularSeries).coeff n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        (Fintype.card (Nat.Partition (n - k * (k + 1) / 2)) : ℤ) := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let s := (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n)
  let degrees := s.image (fun k => k * (k + 1) / 2)
  have hsub : degrees ⊆ Finset.range (n + 1) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  have hvan : ∀ i ∈ Finset.range (n + 1), i ∉ degrees →
      triangularSeries.coeff i * partitions.coeff (n - i) = 0 := by
    intro i hi hmiss
    have hnot : i ∉ (Finset.range (i + 1)).image (fun k => k * (k + 1) / 2) := by
      intro hm
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hm
      apply hmiss
      apply Finset.mem_image.mpr
      refine ⟨k, Finset.mem_filter.mpr ⟨?_, ?_⟩, he⟩
      · have hk := Finset.mem_range.mp hk
        have hi := Finset.mem_range.mp hi
        exact Finset.mem_range.mpr (by omega)
      · have hi := Finset.mem_range.mp hi
        omega
    rw [triangularSeries, coeff_mk, ite_eq_right hnot, zero_mul]
  rw [← Finset.sum_subset hsub hvan, Finset.sum_image
    (fun _ _ _ _ h => triangle_injective h)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hmem : k * (k + 1) / 2 ∈
      (Finset.range (k * (k + 1) / 2 + 1)).image (fun j => j * (j + 1) / 2) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (triangle_le k)), rfl⟩
  rw [triangularSeries, coeff_mk, ite_eq_left hmem, one_mul, partitions, coeff_mk]
  rfl

end distinctPartsBipartitionAux

open distinctPartsBipartitionAux in
/-- **Bipartitions into distinct parts from the partition function.** Let $q(n)$ be the number of
ordered pairs of partitions into distinct parts whose sizes add up to $n$, and let $p(m)$ be the
number of partitions of $m$. For every $n \ge 0$, $q(n) = \sum_{k \ge 0} p(n - k(k+1)/2)$, where
the sum runs over the $k$ with $k(k+1)/2 \le n$.

The source states this for $n > 0$; it also holds at $n = 0$, where both sides equal $1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 12 (`integers-2026-A60-thm-12`). -/
public theorem distinctPartsBipartition_eq_sum_partition_triangular (n : ℕ) :
    distinctPartsBipartitionCount n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        Fintype.card (Nat.Partition (n - k * (k + 1) / 2))
    := by
  apply Nat.cast_injective (R := ℤ)
  have h := congrArg (coeff n) series_identity
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_partition_triangular] at h
  simpa only [distinctSeries, coeff_mk, distinctPartsBipartitionCount,
    Nat.cast_sum, Nat.cast_mul] using h

end

end MetaMathlibExt
