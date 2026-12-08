/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.SpecialFunctions.QPochhammer
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientSixNineIdentity
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductFourthTwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.NumberTheory.ArithmeticFunction.FourTriangularNumbers
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import MathlibExt.NumberTheory.ModularForms.QParamProduct

/-!
# Congruences for `[j, k]`-overpartition pairs with even parts distinct

Complete proofs of Theorems 1–6 from Adam Paksok and Nipen Saikia, *New Congruences for
`[j, k]`-Overpartition Pairs with Even Parts Distinct*, INTEGERS 26 (2026), Article A118.
-/

open PowerSeries UpperHalfPlane
open scoped PowerSeries.WithPiTopology Topology UpperHalfPlane

namespace MetaMathlibExt

@[expose] public section

/-- **Generating function of $[j, k]$-overpartition pairs with even parts distinct.** For natural
numbers $j$ and $k$, let $f_a = \prod_{m \ge 1} (1 - q^{am})$ be the Euler products. This
generating function is the integer power series
$f_4^2 \bigl(\prod_{i \ge 0} (1 + q^{j+ki})\bigr)^2 \, g$, where $g$ is the inverse of $f_1^2$
(whose constant coefficient is $1$) and the infinite products are taken in the coefficientwise
topology. In $q$-Pochhammer notation it is
$(q^4; q^4)_\infty^2 (-q^j; q^k)_\infty^2 / (q; q)_\infty^2$. It is used for $k \ge j \ge 1$.

Source: Adam Paksok and Nipen Saikia, *New Congruences for `[j, k]`-Overpartition Pairs with Even
Parts Distinct*, INTEGERS 26 (2026), Article A118, Section 1, Equation (2). -/
public noncomputable def overpartitionPairEvenDistinctGF (j k : ℕ) : ℤ⟦X⟧ :=
  qEulerProduct 4 ^ 2 * (∏' i : ℕ, (1 + X ^ (j + k * i))) ^ 2 *
    PowerSeries.invOfUnit (qEulerProduct 1 ^ 2) 1

/-- **The number of $[j, k]$-overpartition pairs with even parts distinct.** For natural numbers
$j$, $k$ and $n$, $\mathrm{bped}_{j,k}(n)$ is the integer coefficient of $q^n$ in the generating
function of $[j, k]$-overpartition pairs with even parts distinct.

Combinatorially, for $1 \le j \le k$, $\mathrm{bped}_{j,k}(n)$ is the number of
$[j, k]$-overpartition pairs of $n$ with even parts distinct, in which the first occurrence of
each distinct part congruent to $j$ modulo $k$ may be overlined.

Source: Adam Paksok and Nipen Saikia, *New Congruences for `[j, k]`-Overpartition Pairs with Even
Parts Distinct*, INTEGERS 26 (2026), Article A118, Section 1, Equation (2). -/
public noncomputable def overpartitionPairEvenDistinct (j k n : ℕ) : ℤ :=
  coeff n (overpartitionPairEvenDistinctGF j k)

/-- **Cleared form of the generating function of $[j, k]$-overpartition pairs with even parts
distinct.** For natural numbers $j$ and $k$, let $f_a = \prod_{m \ge 1} (1 - q^{am})$ be the
Euler products and let $G_{j,k}$ be the generating function of $[j, k]$-overpartition pairs with
even parts distinct. Then, as integer power series in $q$,
$G_{j,k} \, f_1^2 = f_4^2 \bigl(\prod_{i \ge 0} (1 + q^{j+ki})\bigr)^2$, where the infinite
product is taken in the coefficientwise topology. In $q$-Pochhammer notation this reads
$G_{j,k} \cdot (q; q)_\infty^2 = (q^4; q^4)_\infty^2 (-q^j; q^k)_\infty^2$.

Source: Adam Paksok and Nipen Saikia, *New Congruences for `[j, k]`-Overpartition Pairs with Even
Parts Distinct*, INTEGERS 26 (2026), Article A118, Section 1, Equation (2). -/
public theorem overpartitionPairEvenDistinctGF_mul_qEulerProduct_sq (j k : ℕ) :
    overpartitionPairEvenDistinctGF j k * qEulerProduct 1 ^ 2 =
      qEulerProduct 4 ^ 2 * (∏' i : ℕ, (1 + X ^ (j + k * i))) ^ 2 := by
  have h : constantCoeff (qEulerProduct 1 ^ 2) = ((1 : ℤˣ) : ℤ) := by
    rw [map_pow, constantCoeff_qEulerProduct le_rfl]
    simp
  rw [overpartitionPairEvenDistinctGF, mul_assoc, PowerSeries.invOfUnit_mul _ _ h, mul_one]

/-- **The count of overpartition pairs of $0$ with even parts distinct.** For natural numbers
$j \ge 1$ and $k \ge 1$, the number $\mathrm{bped}_{j,k}(0)$ of $[j, k]$-overpartition pairs of $0$
with even parts distinct equals $1$ (the pair of empty overpartitions).

Source: Adam Paksok and Nipen Saikia, *New Congruences for `[j, k]`-Overpartition Pairs with Even
Parts Distinct*, INTEGERS 26 (2026), Article A118, Section 1, Equation (2). -/
public theorem overpartitionPairEvenDistinct_zero (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    overpartitionPairEvenDistinct j k 0 = 1 := by
  have hmul : Multipliable fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (j + k * i) := by
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n, ?_⟩
    intro m hm
    rw [order_X_pow]
    norm_cast
    nlinarith
  have hD : constantCoeff (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (j + k * i))) = 1 := by
    rw [hmul.map_tprod _ (WithPiTopology.continuous_constantCoeff ℤ)]
    have h1 : ∀ i : ℕ, constantCoeff ((1 : ℤ⟦X⟧) + X ^ (j + k * i)) = 1 := fun i => by
      have : j + k * i ≠ 0 := by omega
      simp [zero_pow this]
    simp [h1]
  have hinv : constantCoeff (PowerSeries.invOfUnit (qEulerProduct 1 ^ 2) (1 : ℤˣ)) = 1 := by
    simp
  rw [overpartitionPairEvenDistinct, coeff_zero_eq_constantCoeff_apply,
    overpartitionPairEvenDistinctGF, map_mul, map_mul, map_pow, map_pow, hD,
    constantCoeff_qEulerProduct (by norm_num), hinv]
  simp

end

namespace OverpartitionPairsEvenPartsDistinct

local notation "𝔣" => qEulerProduct
local notation "σ" => rescale (-1 : ℤ)
local notation "𝕢" => Function.Periodic.qParam 1

/-! ### Section 2: Basic power-series & Euler-product helpers -/

private lemma qEulerProduct_ne_zero {k : ℕ} (hk : 1 ≤ k) : 𝔣 k ≠ 0 := by
  intro h
  have h0 := congrArg constantCoeff h
  rw [constantCoeff_qEulerProduct hk, map_zero] at h0
  exact one_ne_zero h0

private lemma isUnit_qEulerProduct {k : ℕ} (hk : 1 ≤ k) : IsUnit (𝔣 k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct hk]
  exact isUnit_one

private lemma multipliable_factors (e : ℕ → ℕ) (he : ∀ i, i < e i) :
    Multipliable (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ e i) := by
  simp_rw [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [Filter.eventually_ge_atTop n] with i hi
  rw [order_neg, order_X_pow, Nat.cast_lt]
  exact hi.trans_lt (he i)

private lemma multipliable_plus_factors (e : ℕ → ℕ) (he : ∀ i, i < e i) :
    Multipliable (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ e i) := by
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [Filter.eventually_ge_atTop n] with i hi
  rw [order_X_pow, Nat.cast_lt]
  exact hi.trans_lt (he i)

private lemma hasProd_qEulerProduct {k : ℕ} (hk : k ≠ 0) :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (i + 1))) (𝔣 k) :=
  (multipliable_factors _ fun i =>
    (Nat.lt_succ_self i).trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk))).hasProd

private lemma tprod_one_add_three_three :
    (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 3 * i))) * 𝔣 3 = 𝔣 6 := by
  have hp : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (3 + 3 * i))
      (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 3 * i))) :=
    (multipliable_plus_factors (fun i => 3 + 3 * i) (fun i => by omega)).hasProd
  have h3 := hasProd_qEulerProduct (show (3 : ℕ) ≠ 0 by decide)
  have h6 := hasProd_qEulerProduct (show (6 : ℕ) ≠ 0 by decide)
  apply HasProd.unique (hp.mul h3)
  refine h6.congr_fun fun i => ?_
  have h1 : 3 + 3 * i = 3 * (i + 1) := by ring
  have h2 : 6 * (i + 1) = 3 * (i + 1) + 3 * (i + 1) := by ring
  rw [h1, h2, pow_add]
  ring

private lemma tprod_one_add_three_six :
    (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 6 * i))) * (𝔣 3 * 𝔣 12) = 𝔣 6 ^ 2 := by
  have h36 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (3 + 6 * i))
      (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 6 * i))) :=
    (multipliable_plus_factors (fun i => 3 + 6 * i) (fun i => by omega)).hasProd
  have h66 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (6 + 6 * i))
      (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (6 + 6 * i))) :=
    (multipliable_plus_factors (fun i => 6 + 6 * i) (fun i => by omega)).hasProd
  have h33 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (3 + 3 * i))
      (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 3 * i))) :=
    (multipliable_plus_factors (fun i => 3 + 3 * i) (fun i => by omega)).hasProd
  have hsplit : (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 6 * i))) *
      (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (6 + 6 * i))) =
      ∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 3 * i)) := by
    apply HasProd.unique _ h33
    apply HasProd.even_mul_odd
    · exact h36.congr_fun fun i => by congr 2; ring
    · exact h66.congr_fun fun i => by congr 2; ring
  have h612 : (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (6 + 6 * i))) * 𝔣 6 = 𝔣 12 := by
    have h6 := hasProd_qEulerProduct (show (6 : ℕ) ≠ 0 by decide)
    have h12 := hasProd_qEulerProduct (show (12 : ℕ) ≠ 0 by decide)
    apply HasProd.unique (h66.mul h6)
    refine h12.congr_fun fun i => ?_
    have ha : 6 + 6 * i = 6 * (i + 1) := by ring
    have hb : 12 * (i + 1) = 6 * (i + 1) + 6 * (i + 1) := by ring
    rw [ha, hb, pow_add]
    ring
  have h33f := tprod_one_add_three_three
  have hmul : ((∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 6 * i))) * (𝔣 3 * 𝔣 12)) *
      (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (6 + 6 * i))) =
      𝔣 6 ^ 2 * (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (6 + 6 * i))) := by
    calc
      ((∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 6 * i))) * (𝔣 3 * 𝔣 12)) *
          (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (6 + 6 * i)))
        = ((∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 6 * i))) *
            (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (6 + 6 * i)))) * 𝔣 3 * 𝔣 12 := by ring
      _ = ((∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 3 * i))) * 𝔣 3) * 𝔣 12 := by rw [hsplit]
      _ = 𝔣 6 * 𝔣 12 := by rw [h33f]
      _ = 𝔣 6 * ((∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (6 + 6 * i))) * 𝔣 6) := by rw [h612]
      _ = 𝔣 6 ^ 2 * (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (6 + 6 * i))) := by ring
  have hne : (∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (6 + 6 * i))) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h612
    exact qEulerProduct_ne_zero (by decide : 1 ≤ 12) h612.symm
  exact mul_right_cancel₀ hne hmul

private lemma G33_cleared :
    overpartitionPairEvenDistinctGF 3 3 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2) = 𝔣 4 ^ 2 * 𝔣 6 ^ 2 := by
  calc
    overpartitionPairEvenDistinctGF 3 3 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2)
      = (overpartitionPairEvenDistinctGF 3 3 * 𝔣 1 ^ 2) * 𝔣 3 ^ 2 := by ring
    _ = 𝔣 4 ^ 2 * ((∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 3 * i))) * 𝔣 3) ^ 2 := by
        rw [overpartitionPairEvenDistinctGF_mul_qEulerProduct_sq]; ring
    _ = 𝔣 4 ^ 2 * 𝔣 6 ^ 2 := by rw [tprod_one_add_three_three]

private lemma G36_cleared :
    overpartitionPairEvenDistinctGF 3 6 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2 * 𝔣 12 ^ 2) =
      𝔣 4 ^ 2 * 𝔣 6 ^ 4 := by
  calc
    overpartitionPairEvenDistinctGF 3 6 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2 * 𝔣 12 ^ 2)
      = (overpartitionPairEvenDistinctGF 3 6 * 𝔣 1 ^ 2) * (𝔣 3 * 𝔣 12) ^ 2 := by ring
    _ = 𝔣 4 ^ 2 * ((∏' i : ℕ, ((1 : ℤ⟦X⟧) + X ^ (3 + 6 * i))) * (𝔣 3 * 𝔣 12)) ^ 2 := by
        rw [overpartitionPairEvenDistinctGF_mul_qEulerProduct_sq]; ring
    _ = 𝔣 4 ^ 2 * (𝔣 6 ^ 2) ^ 2 := by rw [tprod_one_add_three_six]
    _ = 𝔣 4 ^ 2 * 𝔣 6 ^ 4 := by ring

private lemma rescale_even {k : ℕ} (hk : k ≠ 0) (he : Even k) : σ (𝔣 k) = 𝔣 k := by
  rw [qEulerProduct_eq_expand k hk]
  ext n
  rw [coeff_rescale, coeff_expand]
  split_ifs with h
  · rw [(he.trans_dvd h).neg_one_pow, one_mul]
  · simp

private lemma reflected_product : 𝔣 1 * σ (𝔣 1) * 𝔣 4 = 𝔣 2 ^ 3 := by
  have cont : Continuous (σ : ℤ⟦X⟧ → ℤ⟦X⟧) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    simpa using ((WithPiTopology.continuous_coeff ℤ n).const_mul ((-1 : ℤ) ^ n)).tendsto F
  have h := hasProd_qEulerProduct one_ne_zero
  simp only [one_mul] at h
  have hg := h.map σ cont
  simp only [Function.comp_def, map_sub, map_one, map_pow, rescale_neg_one_X] at hg
  let H : ℤ⟦X⟧ := ∏' i : ℕ, ((1 : ℤ⟦X⟧) - X ^ (2 * (2 * i + 1)))
  have hH : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (2 * i + 1))) H :=
    (multipliable_factors (fun i => 2 * (2 * i + 1)) (fun i => by omega)).hasProd
  have he := hasProd_qEulerProduct two_ne_zero
  have hf := hasProd_qEulerProduct (show (4 : ℕ) ≠ 0 by decide)
  have hsplit : H * 𝔣 4 = 𝔣 2 := by
    apply HasProd.unique _ he
    apply HasProd.even_mul_odd hH
    exact hf.congr_fun fun i => by congr 2; ring
  have hpair : H * 𝔣 2 ^ 2 = 𝔣 1 * σ (𝔣 1) := by
    apply HasProd.unique _ (h.mul hg)
    apply HasProd.even_mul_odd
    · refine hH.congr_fun fun i => ?_
      have hodd : ((-X : ℤ⟦X⟧) ^ (2 * i + 1)) = -(X ^ (2 * i + 1)) := by
        rw [neg_pow, Odd.neg_one_pow ⟨i, rfl⟩, neg_one_mul]
      rw [hodd, sub_neg_eq_add]
      have : 2 * (2 * i + 1) = (2 * i + 1) + (2 * i + 1) := by ring
      rw [this, pow_add]; ring
    · rw [sq]
      refine (he.mul he).congr_fun fun i => ?_
      have hev : ((-X : ℤ⟦X⟧) ^ (2 * i + 1 + 1)) = X ^ (2 * i + 1 + 1) := by
        rw [neg_pow, Even.neg_one_pow ⟨i + 1, by ring⟩, one_mul]
      have heq : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
      rw [hev, heq]
  calc
    𝔣 1 * σ (𝔣 1) * 𝔣 4 = (H * 𝔣 2 ^ 2) * 𝔣 4 := by rw [← hpair]
    _ = (H * 𝔣 4) * 𝔣 2 ^ 2 := by ring
    _ = 𝔣 2 ^ 3 := by rw [hsplit]; ring

private lemma expand_qEulerProduct (m k : ℕ) (hm : m ≠ 0) (hk : k ≠ 0) :
    expand m hm (𝔣 k) = 𝔣 (m * k) := by
  rw [qEulerProduct_eq_expand k hk, qEulerProduct_eq_expand (m * k) (mul_ne_zero hm hk)]
  ext n
  by_cases hmk : m * k ∣ n
  · obtain ⟨r, rfl⟩ := hmk
    have hm_dvd : m ∣ m * k * r := ⟨k * r, by ring⟩
    rw [show m * k * r = m * (k * r) by ring, coeff_expand_mul, coeff_expand_mul,
      show m * (k * r) = (m * k) * r by ring, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd (m * k) (mul_ne_zero hm hk) _ hmk]
    by_cases hm_dvd : m ∣ n
    · obtain ⟨q, rfl⟩ := hm_dvd
      rw [coeff_expand_mul]
      have hk_ndvd : ¬ k ∣ q := fun ⟨r, hr⟩ => hmk ⟨r, by rw [hr]; ring⟩
      exact coeff_expand_of_not_dvd k hk _ hk_ndvd
    · exact coeff_expand_of_not_dvd m hm _ hm_dvd

private lemma reflected_product_three : 𝔣 3 * σ (𝔣 3) * 𝔣 12 = 𝔣 6 ^ 3 := by
  have h := congrArg (expand 3 (by decide)) reflected_product
  have hcomm : ∀ F : ℤ⟦X⟧, expand 3 (by decide) (σ F) = σ (expand 3 (by decide) F) := by
    intro F; ext n
    rw [coeff_rescale]
    by_cases hd : 3 ∣ n
    · obtain ⟨r, rfl⟩ := hd
      rw [coeff_expand_mul, coeff_expand_mul, coeff_rescale]
      congr 1
      have h3 : ((-1 : ℤ) ^ (3 * r)) = (-1) ^ r := by
        rw [pow_mul]; norm_num
      exact h3.symm
    · rw [coeff_expand_of_not_dvd 3 (by decide) (σ F) hd,
        coeff_expand_of_not_dvd 3 (by decide) F hd, mul_zero]
  simp only [map_mul, map_pow, hcomm] at h
  rw [expand_qEulerProduct 3 1 (by decide) one_ne_zero,
    expand_qEulerProduct 3 4 (by decide) (by decide),
    expand_qEulerProduct 3 2 (by decide) two_ne_zero] at h
  simpa using h

/-! ### Section 3: Analytic transfers to `ℤ⟦X⟧` -/

private def Represents (F : ℤ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℕ => (F.coeff n : ℂ) * 𝕢 τ ^ n) (f (𝕢 τ))

private lemma Represents.add {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) :
    Represents (F + G) (fun q => f q + g q) := fun τ => by
  simpa [map_add, add_mul] using (hf τ).add (hg τ)

private lemma Represents.sub {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) :
    Represents (F - G) (fun q => f q - g q) := fun τ => by
  simpa [map_sub, sub_mul] using (hf τ).sub (hg τ)

private lemma Represents.mul {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) :
    Represents (F * G) (fun q => f q * g q) := by
  intro τ
  let ι := Int.castRingHom ℂ
  simpa [← map_mul, coeff_map, ι] using
    ModularCurve.hasSum_qParam_mul 1 one_pos (map ι F) (map ι G)
      (fun z => f (𝕢 z)) (fun z => g (𝕢 z))
      (by simpa [coeff_map, ι, Represents] using hf)
      (by simpa [coeff_map, ι, Represents] using hg) τ

private lemma represents_const (c : ℤ) : Represents (C c) (fun _ => (c : ℂ)) := by
  intro τ
  refine (hasSum_ite_eq (0 : ℕ) (c : ℂ)).congr_fun fun n => ?_
  rw [coeff_C]
  split_ifs with h <;> simp_all

private lemma represents_X : Represents X id := by
  intro τ
  simpa +contextual [coeff_X, apply_ite, ite_mul] using hasSum_ite_eq (1 : ℕ) (𝕢 τ)

private lemma Represents.pow {F : ℤ⟦X⟧} {f : ℂ → ℂ} (hf : Represents F f) (n : ℕ) :
    Represents (F ^ n) (fun q => f q ^ n) := by
  induction n with
  | zero => simpa using represents_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private lemma represents_euler (k : ℕ) (hk : k ≠ 0) :
    Represents (𝔣 k) (fun q => eulerFunction (q ^ k)) := by
  rw [qEulerProduct_eq_expand k hk]
  intro τ
  have lt1 : ‖𝕢 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hk1 : ‖𝕢 τ ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) lt1 hk
  have inj : Function.Injective (k * ·) := mul_right_injective₀ hk
  apply (inj.hasSum_iff ?_).mp
  · refine (hasSum_eulerFunction_pentagonalSeries hk1).congr_fun fun n => ?_
    simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    congr 1
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hn
      simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]

private lemma Represents.eq_of_eval {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g)
    (heq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → f q = g q) : F = G := by
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Function.Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  let c (m : ℕ) : ℂ := (F.coeff m : ℂ) - G.coeff m
  have hh := hasFPowerSeriesOnBall_cuspFunction (c := c) one_pos han (fun τ => by
    have he := heq _ (Function.Periodic.qParam_ne_zero _)
      (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simpa [c, smul_eq_mul, sub_mul, he] using (hf τ).sub (hg τ))
  rw [hzero] at hh
  have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  apply PowerSeries.ext
  intro n
  have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) n).mp
    (congrFun hz n)
  simpa [c, sub_eq_zero] using hc

private lemma norm_pow_lt_one {q : ℂ} (h : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) h hk

private lemma euler_ne_zero {q : ℂ} (h : ‖q‖ < 1) : eulerFunction q ≠ 0 := by
  rw [eulerFunction_eq_tprod h]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have he' : q ^ (n + 1) = 1 := by linear_combination -he
    have := pow_lt_one₀ (norm_nonneg q) h (Nat.succ_ne_zero n)
    rwa [← norm_pow, he', norm_one, lt_self_iff_false] at this
  · simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) h).mul_right ‖q‖

private lemma qPochhammerInfRaw_eq_eulerFunction {q : ℂ} (h : ‖q‖ < 1) :
    QPochhammer.qPochhammerInfRaw q q = eulerFunction q := by
  rw [QPochhammer.qPochhammerInfRaw, eulerFunction_eq_tprod h]
  congr 1; funext n; rw [pow_succ']

/-- Cleared 3-dissection of `ψ(q) = f₂² / f₁`. -/
private lemma psi_three_dissection_ps :
    𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18 =
      𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3 + X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3 := by
  have h1 := represents_euler 1 one_ne_zero; simp only [pow_one] at h1
  have h2 := represents_euler 2 two_ne_zero
  have h3 := represents_euler 3 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h9 := represents_euler 9 (by decide)
  have h18 := represents_euler 18 (by decide)
  have hlhs := (((h2.pow 2).mul h3).mul h9).mul h18
  have hr1 := (h1.mul h6).mul (h9.pow 3)
  have hr2 := ((represents_X.mul h1).mul h3).mul (h18.pow 3)
  refine hlhs.eq_of_eval (hr1.add hr2) fun q _ hq => ?_
  have hd := ramanujanPsi_three_dissection q hq
  rw [qPochhammerInfRaw_eq_eulerFunction hq,
    qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq two_ne_zero),
    qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq (by decide)),
    qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq (by decide)),
    qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq (by decide)),
    qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq (by decide))] at hd
  have n1 := euler_ne_zero hq
  have n3 := euler_ne_zero (norm_pow_lt_one hq (by decide : (3 : ℕ) ≠ 0))
  have n9 := euler_ne_zero (norm_pow_lt_one hq (by decide : (9 : ℕ) ≠ 0))
  have n18 := euler_ne_zero (norm_pow_lt_one hq (by decide : (18 : ℕ) ≠ 0))
  field_simp at hd
  simp only [id_eq]
  linear_combination hd

/-- Cleared identity `f₁ f₂³ f₃⁹ = f₂⁸ f₃⁴ f₆ - X f₁⁴ f₆⁹` from
`eulerFunction_six_cube_nine_six_div_eq`. -/
private lemma six_cube_nine_six_ps :
    𝔣 1 * 𝔣 2 ^ 3 * 𝔣 3 ^ 9 = 𝔣 2 ^ 8 * 𝔣 3 ^ 4 * 𝔣 6 - X * 𝔣 1 ^ 4 * 𝔣 6 ^ 9 := by
  have h3_eq :
      𝔣 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 9 =
        𝔣 6 ^ 8 * 𝔣 9 ^ 4 * 𝔣 18 - X ^ 3 * 𝔣 3 ^ 4 * 𝔣 18 ^ 9 := by
    have h3 := represents_euler 3 (by decide)
    have h6 := represents_euler 6 (by decide)
    have h9 := represents_euler 9 (by decide)
    have h18 := represents_euler 18 (by decide)
    have hlhs := (h3.mul (h6.pow 3)).mul (h9.pow 9)
    have hr1 := ((h6.pow 8).mul (h9.pow 4)).mul h18
    have hr2 := ((represents_X.pow 3).mul (h3.pow 4)).mul (h18.pow 9)
    refine hlhs.eq_of_eval (hr1.sub hr2) fun q _ hq => ?_
    have hd := eulerFunction_six_cube_nine_six_div_eq q hq
    dsimp only at hd
    simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, QPochhammer.qPochhammerInf] at hd
    rw [qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq (by decide : (3 : ℕ) ≠ 0)),
      qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq (by decide : (6 : ℕ) ≠ 0)),
      qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq (by decide : (9 : ℕ) ≠ 0)),
      qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq (by decide : (18 : ℕ) ≠ 0))] at hd
    have n3 := euler_ne_zero (norm_pow_lt_one hq (by decide : (3 : ℕ) ≠ 0))
    have n9 := euler_ne_zero (norm_pow_lt_one hq (by decide : (9 : ℕ) ≠ 0))
    have n18 := euler_ne_zero (norm_pow_lt_one hq (by decide : (18 : ℕ) ≠ 0))
    field_simp at hd
    simp only [id_eq]
    linear_combination hd
  have hexp : expand 3 (by decide) (𝔣 1 * 𝔣 2 ^ 3 * 𝔣 3 ^ 9) =
      expand 3 (by decide) (𝔣 2 ^ 8 * 𝔣 3 ^ 4 * 𝔣 6 - X * 𝔣 1 ^ 4 * 𝔣 6 ^ 9) := by
    simp only [map_sub, map_mul, map_pow, expand_X,
      expand_qEulerProduct 3 1 (by decide) one_ne_zero,
      expand_qEulerProduct 3 2 (by decide) two_ne_zero,
      expand_qEulerProduct 3 3 (by decide) (by decide),
      expand_qEulerProduct 3 6 (by decide) (by decide)]
    exact h3_eq
  ext n
  have h := congrArg (coeff (3 * n)) hexp
  simpa only [coeff_expand_mul] using h

/-- Norm of `eulerFunction` over cube roots of unity:
`E(q) E(ω q) E(ω² q) = E(q³)⁴ / E(q⁹)`. -/
private lemma eulerFunction_cube_root_prod {q ω : ℂ} (hq : ‖q‖ < 1)
    (hω3 : ω ^ 3 = 1) (hωsum : 1 + ω + ω ^ 2 = 0) :
    eulerFunction q * eulerFunction (ω * q) * eulerFunction (ω ^ 2 * q) *
        eulerFunction (q ^ 9) = eulerFunction (q ^ 3) ^ 4 := by
  have hωnorm : ‖ω‖ = 1 := by
    have h1 : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, hω3, norm_one]
    nlinarith [norm_nonneg ω, sq_nonneg (‖ω‖ - 1)]
  have hq1 : ‖ω * q‖ < 1 := by rw [norm_mul, hωnorm, one_mul]; exact hq
  have hq2 : ‖ω ^ 2 * q‖ < 1 := by rw [norm_mul, norm_pow, hωnorm]; simpa using hq
  have hp0 := hasProd_eulerFunction hq
  have hp1 := hasProd_eulerFunction hq1
  have hp2 := hasProd_eulerFunction hq2
  have hmul := (hp0.mul hp1).mul hp2
  have hfactor (z : ℂ) : (1 - z) * (1 - ω * z) * (1 - ω ^ 2 * z) = 1 - z ^ 3 := by
    have h1 : ω + ω ^ 2 + ω ^ 3 = 0 := by linear_combination hωsum + hω3
    linear_combination -z * hωsum + z ^ 2 * h1 - z ^ 3 * hω3
  have hpow3 (n : ℕ) :
      (1 - q ^ (n + 1)) * (1 - (ω * q) ^ (n + 1)) * (1 - (ω ^ 2 * q) ^ (n + 1)) =
        if 3 ∣ (n + 1) then (1 - q ^ (n + 1)) ^ 3 else 1 - q ^ (3 * (n + 1)) := by
    split_ifs with h3
    · obtain ⟨k, hk⟩ := h3
      rw [hk, mul_pow, mul_pow]
      have h1 : ω ^ (3 * k) = 1 := by rw [pow_mul, hω3, one_pow]
      have h2 : (ω ^ 2) ^ (3 * k) = 1 := by
        rw [← pow_mul, show 2 * (3 * k) = 3 * (2 * k) by ring, pow_mul, hω3, one_pow]
      rw [h1, h2]
      ring
    · have hmod : (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
      have hdiv : n + 1 = 3 * ((n + 1) / 3) + (n + 1) % 3 := (Nat.div_add_mod (n + 1) 3).symm
      rw [mul_pow, mul_pow]
      rcases hmod with hr | hr
      · have hωn : ω ^ (n + 1) = ω := by
          rw [hdiv, hr, pow_add, pow_mul, hω3, one_pow, one_mul, pow_one]
        have hω2n : (ω ^ 2) ^ (n + 1) = ω ^ 2 := by
          rw [← pow_mul, mul_comm 2, pow_mul, hωn]
        rw [hωn, hω2n, hfactor, ← pow_mul, mul_comm (n + 1) 3]
      · have hωn : ω ^ (n + 1) = ω ^ 2 := by
          rw [hdiv, hr, pow_add, pow_mul, hω3, one_pow, one_mul]
        have hω2n : (ω ^ 2) ^ (n + 1) = ω := by
          rw [← pow_mul, mul_comm 2, pow_mul, hωn, ← pow_mul,
            show 2 * 2 = 3 + 1 by rfl, pow_add, hω3, one_mul, pow_one]
        rw [hωn, hω2n]
        have := hfactor (q ^ (n + 1))
        rw [← pow_mul, mul_comm (n + 1) 3] at this
        linear_combination this
  have hprod_eq : HasProd
      (fun n : ℕ => if 3 ∣ (n + 1) then (1 - q ^ (n + 1)) ^ 3 else 1 - q ^ (3 * (n + 1)))
      (eulerFunction q * eulerFunction (ω * q) * eulerFunction (ω ^ 2 * q)) :=
    hmul.congr_fun fun n => (hpow3 n).symm
  have h3 := hasProd_eulerFunction (norm_pow_lt_one hq (by decide : (3 : ℕ) ≠ 0))
  have h9 := hasProd_eulerFunction (norm_pow_lt_one hq (by decide : (9 : ℕ) ≠ 0))
  have hgrp := (Nat.divModEquiv 3).symm.hasProd_iff.mpr hprod_eq
  have hfib : HasProd (fun k : ℕ =>
      (1 - q ^ (3 * (3 * k + 1))) * (1 - q ^ (3 * (3 * k + 2))) *
        (1 - q ^ (3 * (k + 1))) ^ 3)
      (eulerFunction q * eulerFunction (ω * q) * eulerFunction (ω ^ 2 * q)) := by
    have hfib0 : HasProd (fun k : ℕ =>
        ∏ r : Fin 3,
          (if 3 ∣ (k * 3 + (r : ℕ) + 1) then (1 - q ^ (k * 3 + (r : ℕ) + 1)) ^ 3
            else 1 - q ^ (3 * (k * 3 + (r : ℕ) + 1))))
        (eulerFunction q * eulerFunction (ω * q) * eulerFunction (ω ^ 2 * q)) :=
      hgrp.prod_fiberwise fun k => hasProd_fintype _
    refine hfib0.congr_fun fun k => ?_
    rw [Fin.prod_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 : ¬ 3 ∣ (k * 3 + 0 + 1) := by omega
    have h1 : ¬ 3 ∣ (k * 3 + 1 + 1) := by omega
    have h2 : 3 ∣ (k * 3 + 2 + 1) := ⟨k + 1, by omega⟩
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    have e0 : 3 * (k * 3 + 0 + 1) = 3 * (3 * k + 1) := by ring
    have e1 : 3 * (k * 3 + 1 + 1) = 3 * (3 * k + 2) := by ring
    have e2 : k * 3 + 2 + 1 = 3 * (k + 1) := by ring
    rw [e0, e1, e2]
  have h3grp := (Nat.divModEquiv 3).symm.hasProd_iff.mpr h3
  have h3fib : HasProd (fun k : ℕ =>
      (1 - q ^ (3 * (3 * k + 1))) * (1 - q ^ (3 * (3 * k + 2))) *
        (1 - q ^ (9 * (k + 1)))) (eulerFunction (q ^ 3)) := by
    have h3fib0 : HasProd (fun k : ℕ =>
        ∏ r : Fin 3, (1 - (q ^ 3) ^ (k * 3 + (r : ℕ) + 1)))
        (eulerFunction (q ^ 3)) :=
      h3grp.prod_fiberwise fun k => hasProd_fintype _
    refine h3fib0.congr_fun fun k => ?_
    rw [Fin.prod_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    simp only [← pow_mul]
    congr 1
    · congr 1
      · congr 2; ring
      · congr 2; ring
    · congr 2; ring
  have h3cube : HasProd (fun k : ℕ => (1 - q ^ (3 * (k + 1))) ^ 3) (eulerFunction (q ^ 3) ^ 3) := by
    have hpow : eulerFunction (q ^ 3) ^ 3 =
        eulerFunction (q ^ 3) * eulerFunction (q ^ 3) * eulerFunction (q ^ 3) := by ring
    rw [hpow]
    exact ((h3.mul h3).mul h3).congr_fun fun k => by rw [← pow_mul]; ring
  have hsame : HasProd (fun k : ℕ =>
      (1 - q ^ (3 * (3 * k + 1))) * (1 - q ^ (3 * (3 * k + 2))) *
        (1 - q ^ (9 * (k + 1))) * (1 - q ^ (3 * (k + 1))) ^ 3)
      (eulerFunction q * eulerFunction (ω * q) * eulerFunction (ω ^ 2 * q) *
        eulerFunction (q ^ 9)) :=
    (hfib.mul h9).congr_fun fun k => by simp only [← pow_mul]; ring
  have hfinal := hsame.unique (h3fib.mul h3cube)
  rw [hfinal]; ring

/-- Cleared norm identity `A³ - 8 X³ B³ = f₃⁸ f₁₈ / (f₆⁴ f₉²)` where
`A = f₉² / f₁₈`, `B = f₃ f₁₈² / (f₆ f₉)`. -/
private lemma phi_neg_norm_three_ps :
    𝔣 6 ^ 4 * 𝔣 9 ^ 9 - 8 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 6 * 𝔣 18 ^ 9 =
      𝔣 3 ^ 8 * 𝔣 9 * 𝔣 18 ^ 4 := by
  have h3 := represents_euler 3 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h9 := represents_euler 9 (by decide)
  have h18 := represents_euler 18 (by decide)
  have hc8 : Represents 8 (fun _ => (8 : ℂ)) := by simpa using represents_const 8
  have hl1 := (h6.pow 4).mul (h9.pow 9)
  have hl2 := (((hc8.mul (represents_X.pow 3)).mul (h3.pow 3)).mul h6).mul (h18.pow 9)
  have hrhs := ((h3.pow 8).mul h9).mul (h18.pow 4)
  refine (hl1.sub hl2).eq_of_eval hrhs fun q hq0 hq => ?_
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    have : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have hωne : ω ≠ 1 := by
    dsimp [ω]
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hre : (2 * Real.pi / 3 : ℝ) = n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at this
      linarith
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h3 : (1 : ℝ) = 3 * (n : ℝ) := by
      have : (2 * Real.pi : ℝ) * (1 - 3 * (n : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hpi
      · linarith
    have : (1 : ℤ) = 3 * n := by exact_mod_cast h3
    omega
  have hωsum : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hωne
    · exact h0
  have hωnorm : ‖ω‖ = 1 := by
    have h1 : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, hω3, norm_one]
    nlinarith [norm_nonneg ω, sq_nonneg (‖ω‖ - 1)]
  have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hωnorm; norm_num at hωnorm
  have hq1 : ‖ω * q‖ < 1 := by rw [norm_mul, hωnorm, one_mul]; exact hq
  have hq2 : ‖ω ^ 2 * q‖ < 1 := by rw [norm_mul, norm_pow, hωnorm]; simpa using hq
  have hd0 := eulerFunction_sq_mul_three_dissection hq0 hq
  have hd1 := eulerFunction_sq_mul_three_dissection (mul_ne_zero hω0 hq0) hq1
  have hd2 := eulerFunction_sq_mul_three_dissection (mul_ne_zero (pow_ne_zero 2 hω0) hq0) hq2
  have hp3 (a : ℕ) : (ω * q) ^ (3 * a) = q ^ (3 * a) := by
    rw [mul_pow, pow_mul, hω3, one_pow, one_mul]
  have hp3' (a : ℕ) : (ω ^ 2 * q) ^ (3 * a) = q ^ (3 * a) := by
    rw [mul_pow, ← pow_mul, show 2 * (3 * a) = 3 * (2 * a) by ring, pow_mul, hω3, one_pow, one_mul]
  have h2_1 : (ω * q) ^ 2 = ω ^ 2 * q ^ 2 := by ring
  have h2_2 : (ω ^ 2 * q) ^ 2 = ω * q ^ 2 := by linear_combination q ^ 2 * ω * hω3
  have hpow_rw :
      (ω * q) ^ 3 = q ^ 3 ∧ (ω * q) ^ 6 = q ^ 6 ∧ (ω * q) ^ 9 = q ^ 9 ∧ (ω * q) ^ 18 = q ^ 18 ∧
      (ω ^ 2 * q) ^ 3 = q ^ 3 ∧ (ω ^ 2 * q) ^ 6 = q ^ 6 ∧ (ω ^ 2 * q) ^ 9 = q ^ 9 ∧
        (ω ^ 2 * q) ^ 18 = q ^ 18 :=
    ⟨hp3 1, hp3 2, hp3 3, hp3 6, hp3' 1, hp3' 2, hp3' 3, hp3' 6⟩
  rw [h2_1, hpow_rw.1, hpow_rw.2.1, hpow_rw.2.2.1, hpow_rw.2.2.2.1] at hd1
  rw [h2_2, hpow_rw.2.2.2.2.1, hpow_rw.2.2.2.2.2.1, hpow_rw.2.2.2.2.2.2.1,
    hpow_rw.2.2.2.2.2.2.2] at hd2
  have hnorm1 := eulerFunction_cube_root_prod hq hω3 hωsum
  have hnorm2 := eulerFunction_cube_root_prod (norm_pow_lt_one hq two_ne_zero) hω3 hωsum
  simp only [← pow_mul] at hnorm2
  norm_num at hnorm2
  have hprod :
      (eulerFunction q ^ 2 * eulerFunction (q ^ 6) * eulerFunction (q ^ 9) *
          eulerFunction (q ^ 18)) *
        (eulerFunction (ω * q) ^ 2 * eulerFunction (q ^ 6) * eulerFunction (q ^ 9) *
          eulerFunction (q ^ 18)) *
        (eulerFunction (ω ^ 2 * q) ^ 2 * eulerFunction (q ^ 6) * eulerFunction (q ^ 9) *
          eulerFunction (q ^ 18)) =
      (eulerFunction (q ^ 2) * (eulerFunction (q ^ 6) * eulerFunction (q ^ 9) ^ 3 -
          2 * q * eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 3)) *
        (eulerFunction (ω ^ 2 * q ^ 2) * (eulerFunction (q ^ 6) * eulerFunction (q ^ 9) ^ 3 -
          2 * (ω * q) * eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 3)) *
        (eulerFunction (ω * q ^ 2) * (eulerFunction (q ^ 6) * eulerFunction (q ^ 9) ^ 3 -
          2 * (ω ^ 2 * q) * eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 3)) := by
    rw [hd0, hd1, hd2]; ring
  set E3 := eulerFunction (q ^ 3)
  set E6 := eulerFunction (q ^ 6)
  set E9 := eulerFunction (q ^ 9)
  set E18 := eulerFunction (q ^ 18)
  set P1 := eulerFunction q * eulerFunction (ω * q) * eulerFunction (ω ^ 2 * q)
  set P2 := eulerFunction (q ^ 2) * eulerFunction (ω * q ^ 2) * eulerFunction (ω ^ 2 * q ^ 2)
  have hcube (u v : ℂ) : (u - v) * (u - ω * v) * (u - ω ^ 2 * v) = u ^ 3 - v ^ 3 := by
    have h1 : ω + ω ^ 2 + ω ^ 3 = 0 := by linear_combination hωsum + hω3
    linear_combination -u ^ 2 * v * hωsum + u * v ^ 2 * h1 - v ^ 3 * hω3
  have hprod2 : P1 ^ 2 * E6 ^ 3 * E9 ^ 3 * E18 ^ 3 =
      P2 * ((E6 * E9 ^ 3) ^ 3 - (2 * q * E3 * E18 ^ 3) ^ 3) := by
    calc
      P1 ^ 2 * E6 ^ 3 * E9 ^ 3 * E18 ^ 3
        = (eulerFunction q ^ 2 * E6 * E9 * E18) *
            (eulerFunction (ω * q) ^ 2 * E6 * E9 * E18) *
            (eulerFunction (ω ^ 2 * q) ^ 2 * E6 * E9 * E18) := by ring
      _ = P2 * ((E6 * E9 ^ 3 - 2 * q * E3 * E18 ^ 3) *
            (E6 * E9 ^ 3 - ω * (2 * q * E3 * E18 ^ 3)) *
            (E6 * E9 ^ 3 - ω ^ 2 * (2 * q * E3 * E18 ^ 3))) := by
          rw [hprod]; ring
      _ = P2 * ((E6 * E9 ^ 3) ^ 3 - (2 * q * E3 * E18 ^ 3) ^ 3) := by rw [hcube]
  have n6 : E6 ≠ 0 := euler_ne_zero (norm_pow_lt_one hq (by decide : (6 : ℕ) ≠ 0))
  have n9 : E9 ≠ 0 := euler_ne_zero (norm_pow_lt_one hq (by decide : (9 : ℕ) ≠ 0))
  have n18 : E18 ≠ 0 := euler_ne_zero (norm_pow_lt_one hq (by decide : (18 : ℕ) ≠ 0))
  have hP1 : P1 = E3 ^ 4 / E9 := eq_div_of_mul_eq n9 hnorm1
  have hP2 : P2 = E6 ^ 4 / E18 := eq_div_of_mul_eq n18 hnorm2
  rw [hP1, hP2] at hprod2
  field_simp at hprod2
  change E6 ^ 4 * E9 ^ 9 - 8 * id q ^ 3 * E3 ^ 3 * E6 * E18 ^ 9 = E3 ^ 8 * E9 * E18 ^ 4
  simp only [id_eq]
  linear_combination -hprod2

/-! ### Section 4: `psModEq` algebra and all dissections for `G33` and `G36` -/

private def psModEq (M : ℤ) (F G : ℤ⟦X⟧) : Prop :=
  ∀ n : ℕ, coeff n F ≡ coeff n G [ZMOD M]

private lemma psModEq_refl (M : ℤ) (F : ℤ⟦X⟧) : psModEq M F F := fun _ => Int.ModEq.rfl

private lemma psModEq_symm {M : ℤ} {F G : ℤ⟦X⟧} (h : psModEq M F G) : psModEq M G F :=
  fun n => (h n).symm

private lemma psModEq_trans {M : ℤ} {F G H : ℤ⟦X⟧} (h1 : psModEq M F G) (h2 : psModEq M G H) :
    psModEq M F H := fun n => (h1 n).trans (h2 n)

private lemma psModEq_of_eq {M : ℤ} {F G : ℤ⟦X⟧} (h : F = G) : psModEq M F G := by
  subst h; exact psModEq_refl M F

private lemma psModEq_of_dvd {M M' : ℤ} {F G : ℤ⟦X⟧} (hd : M' ∣ M) (h : psModEq M F G) :
    psModEq M' F G := fun n => (h n).of_dvd hd

private lemma psModEq_add {M : ℤ} {F₁ F₂ G₁ G₂ : ℤ⟦X⟧}
    (h1 : psModEq M F₁ G₁) (h2 : psModEq M F₂ G₂) : psModEq M (F₁ + F₂) (G₁ + G₂) := by
  intro n; simp only [map_add]; exact (h1 n).add (h2 n)

private lemma psModEq_sub {M : ℤ} {F₁ F₂ G₁ G₂ : ℤ⟦X⟧}
    (h1 : psModEq M F₁ G₁) (h2 : psModEq M F₂ G₂) : psModEq M (F₁ - F₂) (G₁ - G₂) := by
  intro n; simp only [map_sub]; exact (h1 n).sub (h2 n)

private lemma int_modEq_sum {ι : Type*} {s : Finset ι} {M : ℤ} {f g : ι → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD M]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma psModEq_mul {M : ℤ} {F₁ F₂ G₁ G₂ : ℤ⟦X⟧}
    (h1 : psModEq M F₁ G₁) (h2 : psModEq M F₂ G₂) : psModEq M (F₁ * F₂) (G₁ * G₂) := by
  intro n
  rw [coeff_mul, coeff_mul]
  exact int_modEq_sum fun p _ => (h1 p.1).mul (h2 p.2)

private lemma psModEq_pow {M : ℤ} {F G : ℤ⟦X⟧} (h : psModEq M F G) (k : ℕ) :
    psModEq M (F ^ k) (G ^ k) := by
  induction k with
  | zero => exact psModEq_refl M 1
  | succ k ih => simpa only [pow_succ] using psModEq_mul ih h

private lemma psModEq_mul_const_left {M c : ℤ} {F G : ℤ⟦X⟧} (h : psModEq M F G) :
    psModEq (c * M) (C c * F) (C c * G) := by
  intro n
  rw [coeff_C_mul, coeff_C_mul, Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h n)
  exact ⟨k, by linear_combination c * hk⟩

private lemma psModEq_intCast_mul {M : ℤ} (c : ℤ) {F G : ℤ⟦X⟧} (h : psModEq M F G) :
    psModEq (c * M) ((c : ℤ⟦X⟧) * F) ((c : ℤ⟦X⟧) * G) := by
  have hc : (c : ℤ⟦X⟧) = C c := (map_intCast (C : ℤ →+* ℤ⟦X⟧) c).symm
  rw [hc]
  exact psModEq_mul_const_left h

private lemma psModEq_of_const_mul_zero (M c : ℤ) (hM : M ∣ c) (F : ℤ⟦X⟧) :
    psModEq M (C c * F) 0 := by
  intro n
  rw [coeff_C_mul, map_zero]
  exact Int.modEq_zero_iff_dvd.mpr (hM.trans (dvd_mul_right c _))

private lemma psModEq_cancel_unit_left {M : ℤ} {U F G : ℤ⟦X⟧} (hU : IsUnit U)
    (h : psModEq M (U * F) (U * G)) : psModEq M F G := by
  obtain ⟨u, rfl⟩ := hU
  have h1 := psModEq_mul (psModEq_refl M (↑u⁻¹ : ℤ⟦X⟧)) h
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using h1

private lemma psModEq_cancel_unit_right {M : ℤ} {U F G : ℤ⟦X⟧} (hU : IsUnit U)
    (h : psModEq M (F * U) (G * U)) : psModEq M F G := by
  rw [mul_comm F U, mul_comm G U] at h
  exact psModEq_cancel_unit_left hU h

private lemma psModEq_expand {M : ℤ} {F G : ℤ⟦X⟧} (k : ℕ) (hk : k ≠ 0) (h : psModEq M F G) :
    psModEq M (expand k hk F) (expand k hk G) := by
  intro n
  by_cases hd : k ∣ n
  · obtain ⟨r, rfl⟩ := hd
    rw [coeff_expand_mul, coeff_expand_mul]
    exact h r
  · rw [coeff_expand_of_not_dvd k hk F hd, coeff_expand_of_not_dvd k hk G hd]

private lemma psModEq_qEuler_two (k : ℕ) (hk : 1 ≤ k) :
    psModEq 2 (𝔣 k ^ 2) (𝔣 (2 * k)) := by
  intro n
  have h := qEulerProduct_iterated_primePower_congruence 2 1 k 1 1
    Nat.prime_two hk one_pos one_pos le_rfl n
  simpa [mul_comm] using h

private lemma psModEq_qEuler_four (k : ℕ) (hk : 1 ≤ k) :
    psModEq 4 (𝔣 k ^ 4) (𝔣 (2 * k) ^ 2) := by
  intro n
  have h := qEulerProduct_iterated_primePower_congruence 2 2 k 1 1
    Nat.prime_two hk one_pos one_pos (by decide) n
  simpa [mul_comm] using h

private lemma psModEq_qEuler_eight (k : ℕ) (hk : 1 ≤ k) :
    psModEq 8 (𝔣 k ^ 8) (𝔣 (2 * k) ^ 4) := by
  intro n
  have h := qEulerProduct_iterated_primePower_congruence 2 3 k 1 1
    Nat.prime_two hk one_pos one_pos (by decide) n
  simpa [mul_comm] using h

private lemma psModEq_qEuler_sixteen (k : ℕ) (hk : 1 ≤ k) :
    psModEq 16 (𝔣 k ^ 16) (𝔣 (2 * k) ^ 8) := by
  intro n
  have h := qEulerProduct_iterated_primePower_congruence 2 4 k 1 1
    Nat.prime_two hk one_pos one_pos (by decide) n
  simpa [mul_comm] using h

private noncomputable def evenPart (F : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (2 * n) F

private noncomputable def oddPart (F : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (2 * n + 1) F

private lemma coeff_evenPart (F : ℤ⟦X⟧) (n : ℕ) : coeff n (evenPart F) = coeff (2 * n) F := by
  simp [evenPart]

private lemma coeff_oddPart (F : ℤ⟦X⟧) (n : ℕ) : coeff n (oddPart F) = coeff (2 * n + 1) F := by
  simp [oddPart]

private lemma eq_evenPart_add_oddPart (F : ℤ⟦X⟧) :
    F = expand 2 two_ne_zero (evenPart F) + X * expand 2 two_ne_zero (oddPart F) := by
  ext n
  rw [map_add]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [coeff_expand_mul, coeff_evenPart]
    have hnd : ¬ 2 ∣ (2 * k) → False := fun h => h ⟨k, rfl⟩
    cases k with
    | zero => simp
    | succ m =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, coeff_succ_X_mul,
        coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega), add_zero]
  · rw [coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega), zero_add,
      coeff_succ_X_mul, coeff_expand_mul, coeff_oddPart]

private lemma oddPart_eq_of_decomp {F A B : ℤ⟦X⟧}
    (h : F = expand 2 two_ne_zero A + X * expand 2 two_ne_zero B) : oddPart F = B := by
  ext n
  rw [coeff_oddPart, h, map_add, coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega),
    zero_add, coeff_succ_X_mul, coeff_expand_mul]

private lemma evenPart_eq_of_decomp {F A B : ℤ⟦X⟧}
    (h : F = expand 2 two_ne_zero A + X * expand 2 two_ne_zero B) : evenPart F = A := by
  ext n
  rw [coeff_evenPart, h, map_add, coeff_expand_mul]
  cases n with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, coeff_succ_X_mul,
      coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega), add_zero]

private lemma psModEq_evenPart_of_decomp {M : ℤ} {F A B : ℤ⟦X⟧}
    (h : psModEq M F (expand 2 two_ne_zero A + X * expand 2 two_ne_zero B)) :
    psModEq M (evenPart F) A := by
  intro n
  have h1 := h (2 * n)
  rw [← coeff_evenPart, map_add, coeff_expand_mul] at h1
  cases n with
  | zero => simpa using h1
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, coeff_succ_X_mul,
      coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega), add_zero] at h1
    exact h1

private lemma psModEq_oddPart_of_decomp {M : ℤ} {F A B : ℤ⟦X⟧}
    (h : psModEq M F (expand 2 two_ne_zero A + X * expand 2 two_ne_zero B)) :
    psModEq M (oddPart F) B := by
  intro n
  have h1 := h (2 * n + 1)
  rw [← coeff_oddPart, map_add, coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega),
    zero_add, coeff_succ_X_mul, coeff_expand_mul] at h1
  exact h1

private noncomputable def mod3Part (r : ℕ) (F : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (3 * n + r) F

private lemma coeff_mod3Part (r : ℕ) (F : ℤ⟦X⟧) (n : ℕ) :
    coeff n (mod3Part r F) = coeff (3 * n + r) F := by
  simp [mod3Part]

private lemma psModEq_mod3Part_0 {M : ℤ} {F A B C : ℤ⟦X⟧}
    (h : psModEq M F (expand 3 (by decide) A + X * expand 3 (by decide) B +
      X ^ 2 * expand 3 (by decide) C)) :
    psModEq M (mod3Part 0 F) A := by
  intro n
  have h1 := h (3 * n)
  rw [coeff_mod3Part, Nat.add_zero]
  rw [map_add, map_add, coeff_expand_mul] at h1
  have hB : coeff (3 * n) (X * expand 3 (by decide) B) = 0 := by
    cases n with
    | zero => simp
    | succ m =>
      rw [show 3 * (m + 1) = (3 * m + 2) + 1 by ring, coeff_succ_X_mul,
        coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
  have hC : coeff (3 * n) (X ^ 2 * expand 3 (by decide) C) = 0 := by
    cases n with
    | zero => simp
    | succ m =>
      rw [show 3 * (m + 1) = (3 * m + 1) + 2 by ring, coeff_X_pow_mul,
        coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
  rw [hB, hC, add_zero, add_zero] at h1
  exact h1

private lemma oddPart_mul_expand2 (F G : ℤ⟦X⟧) :
    oddPart (F * expand 2 two_ne_zero G) = oddPart F * G := by
  ext n
  rw [coeff_oddPart, coeff_mul, coeff_mul]
  have hsupp : ∀ p ∈ Finset.antidiagonal (2 * n + 1),
      coeff p.1 F * coeff p.2 (expand 2 two_ne_zero G) ≠ 0 →
      p ∈ (Finset.antidiagonal n).image (fun q : ℕ × ℕ => (2 * q.1 + 1, 2 * q.2)) := by
    intro p hp hne
    have h2 : coeff p.2 (expand 2 two_ne_zero G) ≠ 0 := right_ne_zero_of_mul hne
    have hd : 2 ∣ p.2 := by
      by_contra hnd; exact h2 (coeff_expand_of_not_dvd 2 two_ne_zero _ hnd)
    obtain ⟨b, hb⟩ := hd
    have hsum := Finset.mem_antidiagonal.mp hp
    refine Finset.mem_image.mpr ⟨(n - b, b), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega
  rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal n).image
    (fun q : ℕ × ℕ => (2 * q.1 + 1, 2 * q.2))) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have := Finset.mem_antidiagonal.mp hq
      exact Finset.mem_antidiagonal.mpr (by omega)) (fun p hp hnot => by
        by_contra hne; exact hnot (hsupp p hp hne))]
  rw [Finset.sum_image (fun a _ b _ h => by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    ext <;> omega)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_oddPart, coeff_expand_mul]

private lemma evenPart_mul_expand2 (F G : ℤ⟦X⟧) :
    evenPart (F * expand 2 two_ne_zero G) = evenPart F * G := by
  ext n
  rw [coeff_evenPart, coeff_mul, coeff_mul]
  have hsupp : ∀ p ∈ Finset.antidiagonal (2 * n),
      coeff p.1 F * coeff p.2 (expand 2 two_ne_zero G) ≠ 0 →
      p ∈ (Finset.antidiagonal n).image (fun q : ℕ × ℕ => (2 * q.1, 2 * q.2)) := by
    intro p hp hne
    have h2 : coeff p.2 (expand 2 two_ne_zero G) ≠ 0 := right_ne_zero_of_mul hne
    have hd : 2 ∣ p.2 := by
      by_contra hnd; exact h2 (coeff_expand_of_not_dvd 2 two_ne_zero _ hnd)
    obtain ⟨b, hb⟩ := hd
    have hsum := Finset.mem_antidiagonal.mp hp
    refine Finset.mem_image.mpr ⟨(n - b, b), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega
  rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal n).image
    (fun q : ℕ × ℕ => (2 * q.1, 2 * q.2))) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have := Finset.mem_antidiagonal.mp hq
      exact Finset.mem_antidiagonal.mpr (by omega)) (fun p hp hnot => by
        by_contra hne; exact hnot (hsupp p hp hne))]
  rw [Finset.sum_image (fun a _ b _ h => by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    ext <;> omega)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_evenPart, coeff_expand_mul]

private lemma psModEq_mod3Part_1 {M : ℤ} {F A B C : ℤ⟦X⟧}
    (h : psModEq M F (expand 3 (by decide) A + X * expand 3 (by decide) B +
      X ^ 2 * expand 3 (by decide) C)) :
    psModEq M (mod3Part 1 F) B := by
  intro n
  have h1 := h (3 * n + 1)
  rw [coeff_mod3Part]
  rw [map_add, map_add, coeff_expand_of_not_dvd 3 (by decide) _ (by omega), zero_add,
    coeff_succ_X_mul, coeff_expand_mul] at h1
  have hC : coeff (3 * n + 1) (X ^ 2 * expand 3 (by decide) C) = 0 := by
    cases n with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, pow_two, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul]
    | succ m =>
      rw [show 3 * (m + 1) + 1 = (3 * m + 2) + 2 by ring, coeff_X_pow_mul,
        coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
  rw [hC, add_zero] at h1
  exact h1

private lemma psModEq_mod3Part_2 {M : ℤ} {F A B C : ℤ⟦X⟧}
    (h : psModEq M F (expand 3 (by decide) A + X * expand 3 (by decide) B +
      X ^ 2 * expand 3 (by decide) C)) :
    psModEq M (mod3Part 2 F) C := by
  intro n
  have h1 := h (3 * n + 2)
  rw [coeff_mod3Part]
  rw [map_add, map_add, coeff_expand_of_not_dvd 3 (by decide) _ (by omega), zero_add,
    show 3 * n + 2 = (3 * n + 1) + 1 by ring, coeff_succ_X_mul,
    coeff_expand_of_not_dvd 3 (by decide) _ (by omega), zero_add,
    show (3 * n + 1) + 1 = 3 * n + 2 by ring, coeff_X_pow_mul, coeff_expand_mul] at h1
  exact h1

/-- Exact odd part of `G33`: `oddPart G33 * (f₁⁶ f₃⁴) = 2 f₂⁶ f₆⁴`. -/
private lemma G33_odd_cleared :
    oddPart (overpartitionPairEvenDistinctGF 3 3) * (𝔣 1 ^ 6 * 𝔣 3 ^ 4) =
      2 * 𝔣 2 ^ 6 * 𝔣 6 ^ 4 := by
  have hf13 := f1_mul_f3_two_dissection
  have hsig := congrArg σ hf13
  simp only [map_sub, map_mul, map_pow, rescale_neg_one_X,
    rescale_even two_ne_zero (by decide), rescale_even (by decide) (by decide : Even 4),
    rescale_even (by decide) (by decide : Even 6), rescale_even (by decide) (by decide : Even 8),
    rescale_even (by decide) (by decide : Even 12),
    rescale_even (by decide) (by decide : Even 24)] at hsig
  -- Multiply by `f₁ f₃` and use `reflected_product` and `reflected_product_three`:
  -- `f₁ σ(f₁) f₄ = f₂³`, `f₃ σ(f₃) f₁₂ = f₆³`!
  set P := 𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6
  set Q := 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4
  have hinv_f13 :
      𝔣 2 ^ 4 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 8 ^ 2 * 𝔣 12 * 𝔣 24 ^ 2 =
        𝔣 1 * 𝔣 3 * (P + X * Q) := by
    have hmul : 𝔣 1 * 𝔣 3 * (σ (𝔣 1) * σ (𝔣 3) * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 8 ^ 2 *
        𝔣 12 ^ 2 * 𝔣 24 ^ 2) = 𝔣 1 * 𝔣 3 * (P + X * Q) := by
      dsimp only [P, Q]
      linear_combination (𝔣 1 * 𝔣 3) * hsig
    calc
      𝔣 2 ^ 4 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 8 ^ 2 * 𝔣 12 * 𝔣 24 ^ 2
        = (𝔣 2 ^ 3) * (𝔣 6 ^ 3) * 𝔣 2 * 𝔣 4 * 𝔣 6 * 𝔣 8 ^ 2 * 𝔣 12 * 𝔣 24 ^ 2 := by ring
      _ = (𝔣 1 * σ (𝔣 1) * 𝔣 4) * (𝔣 3 * σ (𝔣 3) * 𝔣 12) * 𝔣 2 * 𝔣 4 * 𝔣 6 * 𝔣 8 ^ 2 *
            𝔣 12 * 𝔣 24 ^ 2 := by rw [reflected_product, reflected_product_three]
      _ = 𝔣 1 * 𝔣 3 * (σ (𝔣 1) * σ (𝔣 3) * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 8 ^ 2 *
            𝔣 12 ^ 2 * 𝔣 24 ^ 2) := by ring
      _ = 𝔣 1 * 𝔣 3 * (P + X * Q) := hmul
  have hsq :
      overpartitionPairEvenDistinctGF 3 3 *
          (𝔣 2 ^ 4 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 8 ^ 2 * 𝔣 12 * 𝔣 24 ^ 2) ^ 2 =
        𝔣 4 ^ 2 * 𝔣 6 ^ 2 * (P ^ 2 + X ^ 2 * Q ^ 2) +
          X * (2 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * P * Q) := by
    have hcl := G33_cleared
    set G33 := overpartitionPairEvenDistinctGF 3 3
    calc
      G33 * (𝔣 2 ^ 4 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 8 ^ 2 * 𝔣 12 * 𝔣 24 ^ 2) ^ 2
        = (G33 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2)) * (P + X * Q) ^ 2 := by rw [hinv_f13]; ring
      _ = 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * (P + X * Q) ^ 2 := by rw [hcl]
      _ = 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * (P ^ 2 + X ^ 2 * Q ^ 2) +
            X * (2 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * P * Q) := by ring
  set D := 𝔣 1 ^ 4 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 12 ^ 2
  set P0 := 𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 ^ 6
  set Q0 := 𝔣 2 ^ 6 * 𝔣 3 ^ 2 * 𝔣 12 ^ 4
  have hD : expand 2 two_ne_zero D = 𝔣 2 ^ 4 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 8 ^ 2 * 𝔣 12 * 𝔣 24 ^ 2 := by
    simp only [D, map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero (by decide),
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_qEulerProduct 2 6 two_ne_zero (by decide),
      expand_qEulerProduct 2 12 two_ne_zero (by decide)]
  have hP0 : expand 2 two_ne_zero P0 = P := by
    simp only [P0, P, map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_qEulerProduct 2 6 two_ne_zero (by decide)]
  have hQ0 : expand 2 two_ne_zero Q0 = Q := by
    simp only [Q0, Q, map_mul, map_pow, expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero (by decide),
      expand_qEulerProduct 2 12 two_ne_zero (by decide)]
  have h46 : expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 3 ^ 2) = 𝔣 4 ^ 2 * 𝔣 6 ^ 2 := by
    simp only [map_mul, map_pow, expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero (by decide)]
  have hdecomp :
      overpartitionPairEvenDistinctGF 3 3 * expand 2 two_ne_zero (D ^ 2) =
        expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 3 ^ 2 * (P0 ^ 2 + X * Q0 ^ 2)) +
          X * expand 2 two_ne_zero (2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 2 * P0 * Q0) := by
    rw [map_pow, hD, hsq]
    simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, hP0, hQ0,
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero (by decide)]
  have hodd_lhs : oddPart (overpartitionPairEvenDistinctGF 3 3 * expand 2 two_ne_zero (D ^ 2)) =
      oddPart (overpartitionPairEvenDistinctGF 3 3) * D ^ 2 :=
    oddPart_mul_expand2 _ _
  have hodd_eq : oddPart (overpartitionPairEvenDistinctGF 3 3) * D ^ 2 =
      2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 2 * P0 * Q0 := by
    rw [← hodd_lhs]
    exact oddPart_eq_of_decomp hdecomp
  have hU : IsUnit (𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 * 𝔣 12 ^ 4) :=
    ((((((isUnit_qEulerProduct le_rfl).pow 2).mul ((isUnit_qEulerProduct (by decide)).pow 2)).mul
      ((isUnit_qEulerProduct (by decide)).pow 4)).mul
      ((isUnit_qEulerProduct (by decide)).pow 4)).mul
      ((isUnit_qEulerProduct (by decide)).pow 2)).mul
      ((isUnit_qEulerProduct (by decide)).pow 4)
  have hD2 : (𝔣 1 ^ 6 * 𝔣 3 ^ 4) *
      (𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 * 𝔣 12 ^ 4) = D ^ 2 := by
    dsimp only [D]; ring
  have hPQ : 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 2 * P0 * Q0 = (2 * 𝔣 2 ^ 6 * 𝔣 6 ^ 4) *
      (𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 * 𝔣 12 ^ 4) := by
    dsimp only [P0, Q0]; ring
  have hmul_eq : (oddPart (overpartitionPairEvenDistinctGF 3 3) * (𝔣 1 ^ 6 * 𝔣 3 ^ 4)) *
      (𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 * 𝔣 12 ^ 4) =
      (2 * 𝔣 2 ^ 6 * 𝔣 6 ^ 4) *
      (𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 * 𝔣 12 ^ 4) := by
    rw [mul_assoc, hD2, hodd_eq, hPQ]
  exact hU.mul_right_cancel hmul_eq

/-- Exact odd part of `G36`: `oddPart G36 * (f₁⁶ f₃²) = 2 f₂⁶ f₆²`. -/
private lemma G36_odd_cleared :
    oddPart (overpartitionPairEvenDistinctGF 3 6) * (𝔣 1 ^ 6 * 𝔣 3 ^ 2) =
      2 * 𝔣 2 ^ 6 * 𝔣 6 ^ 2 := by
  have hrel : overpartitionPairEvenDistinctGF 3 6 * 𝔣 12 ^ 2 =
      overpartitionPairEvenDistinctGF 3 3 * 𝔣 6 ^ 2 := by
    have hU : IsUnit (𝔣 1 ^ 2 * 𝔣 3 ^ 2) :=
      ((isUnit_qEulerProduct le_rfl).pow 2).mul ((isUnit_qEulerProduct (by decide)).pow 2)
    have h33 := G33_cleared
    have h36 := G36_cleared
    set G33 := overpartitionPairEvenDistinctGF 3 3
    set G36 := overpartitionPairEvenDistinctGF 3 6
    apply hU.mul_right_cancel
    calc
      G36 * 𝔣 12 ^ 2 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2)
        = G36 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2 * 𝔣 12 ^ 2) := by ring
      _ = 𝔣 4 ^ 2 * 𝔣 6 ^ 4 := h36
      _ = (𝔣 4 ^ 2 * 𝔣 6 ^ 2) * 𝔣 6 ^ 2 := by ring
      _ = G33 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2) * 𝔣 6 ^ 2 := by rw [h33]
      _ = G33 * 𝔣 6 ^ 2 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2) := by ring
  have hodd_rel : oddPart (overpartitionPairEvenDistinctGF 3 6) * 𝔣 6 ^ 2 =
      oddPart (overpartitionPairEvenDistinctGF 3 3) * 𝔣 3 ^ 2 := by
    have h := congrArg oddPart hrel
    have h12 : 𝔣 12 ^ 2 = expand 2 two_ne_zero (𝔣 6 ^ 2) := by
      rw [map_pow, expand_qEulerProduct 2 6 two_ne_zero (by decide)]
    have h6 : 𝔣 6 ^ 2 = expand 2 two_ne_zero (𝔣 3 ^ 2) := by
      rw [map_pow, expand_qEulerProduct 2 3 two_ne_zero (by decide)]
    have hR : oddPart (overpartitionPairEvenDistinctGF 3 3 * 𝔣 6 ^ 2) =
        oddPart (overpartitionPairEvenDistinctGF 3 3) * 𝔣 3 ^ 2 := by
      rw [h6, oddPart_mul_expand2]
    rw [h12, oddPart_mul_expand2] at h
    exact h.trans hR
  have hU : IsUnit (𝔣 3 ^ 2 * 𝔣 6 ^ 2) :=
    ((isUnit_qEulerProduct (by decide)).pow 2).mul ((isUnit_qEulerProduct (by decide)).pow 2)
  have h33o := G33_odd_cleared
  set O33 := oddPart (overpartitionPairEvenDistinctGF 3 3)
  set O36 := oddPart (overpartitionPairEvenDistinctGF 3 6)
  apply hU.mul_right_cancel
  calc
    O36 * (𝔣 1 ^ 6 * 𝔣 3 ^ 2) * (𝔣 3 ^ 2 * 𝔣 6 ^ 2)
      = (O36 * 𝔣 6 ^ 2) * (𝔣 1 ^ 6 * 𝔣 3 ^ 4) := by ring
    _ = (O33 * 𝔣 3 ^ 2) * (𝔣 1 ^ 6 * 𝔣 3 ^ 4) := by rw [hodd_rel]
    _ = (O33 * (𝔣 1 ^ 6 * 𝔣 3 ^ 4)) * 𝔣 3 ^ 2 := by ring
    _ = (2 * 𝔣 2 ^ 6 * 𝔣 6 ^ 4) * 𝔣 3 ^ 2 := by rw [h33o]
    _ = 2 * 𝔣 2 ^ 6 * 𝔣 6 ^ 2 * (𝔣 3 ^ 2 * 𝔣 6 ^ 2) := by ring

/-- Master 1: `oddPart G33 ≡ 2 * f₁² * f₂² * f₃⁴ (mod 16)`. -/
private lemma G33_odd_mod16 :
    psModEq 16 (oddPart (overpartitionPairEvenDistinctGF 3 3))
      (2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4) := by
  have hU : IsUnit (𝔣 1 ^ 6 * 𝔣 3 ^ 4) :=
    ((isUnit_qEulerProduct le_rfl).pow 6).mul ((isUnit_qEulerProduct (by decide)).pow 4)
  apply psModEq_cancel_unit_right hU
  rw [G33_odd_cleared]
  have h1 : psModEq 8 (𝔣 2 ^ 6 * 𝔣 6 ^ 4) (𝔣 1 ^ 8 * 𝔣 2 ^ 2 * 𝔣 3 ^ 8) := by
    have ha := psModEq_symm (psModEq_qEuler_eight 1 le_rfl)
    have hb := psModEq_symm (psModEq_qEuler_eight 3 (by decide))
    have hc := psModEq_mul (psModEq_mul ha (psModEq_refl 8 (𝔣 2 ^ 2))) hb
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hc (psModEq_of_eq ?_)) <;> ring
  have h2 := psModEq_intCast_mul 2 h1
  refine psModEq_trans (psModEq_of_eq ?_)
    (psModEq_trans h2 (psModEq_of_eq ?_)) <;> norm_num <;> ring

private lemma two_mul_tri (t : ℕ) : 2 * (t * (t + 1) / 2) = t * (t + 1) := by
  obtain ⟨c, hc⟩ := Nat.even_mul_succ_self t
  omega

private lemma tri_inj : Function.Injective (fun t : ℕ => t * (t + 1) / 2) := by
  intro a b hab
  have ha := two_mul_tri a
  have hb := two_mul_tri b
  have hmul : a * (a + 1) = b * (b + 1) := by dsimp only at hab; rw [← ha, hab, hb]
  nlinarith

private lemma le_tri (t : ℕ) : t ≤ t * (t + 1) / 2 := by
  have ht := two_mul_tri t
  rcases t with _ | t'
  · omega
  · nlinarith

/-- 3-dissection of `f₁³` from `pentagonalSeries_pow_three`:
`f₁³ ≡ f₃ + X * f₉³ (mod 2)` and `[X^{3n+1}] f₁³ = -3 [X^n] f₃³`, `[X^{3n+2}] f₁³ = 0`. -/
private noncomputable def C1Series : ℤ⟦X⟧ := mod3Part 0 (𝔣 1 ^ 3)

private lemma coeff_f1_cube (n : ℕ) :
    coeff n (𝔣 1 ^ 3) =
      ∑ t ∈ Finset.range (n + 1),
        if t * (t + 1) / 2 = n then (-1 : ℤ) ^ t * (2 * t + 1) else 0 := by
  rw [qEulerProduct_one, pentagonalSeries_pow_three, jacobiCubeSeries, coeff_mk]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hch : (t + 1).choose 2 = t * (t + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  rw [hch]

private lemma f1_cube_three_dissection :
    𝔣 1 ^ 3 = expand 3 (by decide) C1Series - 3 * X * 𝔣 9 ^ 3 := by
  have h9 : expand 3 (by decide) (𝔣 3 ^ 3) = 𝔣 9 ^ 3 := by
    rw [map_pow, expand_qEulerProduct 3 3 (by decide) (by decide)]
  ext n
  rw [map_sub, ← h9]
  have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod3 with hm | hm | hm
  · obtain ⟨k, rfl⟩ : 3 ∣ n := Nat.dvd_of_mod_eq_zero hm
    rw [coeff_expand_mul, C1Series, coeff_mod3Part, Nat.add_zero]
    have h0 : coeff (3 * k) (3 * X * expand 3 (by decide) (𝔣 3 ^ 3)) = 0 := by
      rw [mul_assoc, ← map_ofNat C 3, coeff_C_mul]
      cases k with
      | zero => simp
      | succ m =>
        rw [show 3 * (m + 1) = (3 * m + 2) + 1 by ring, coeff_succ_X_mul,
          coeff_expand_of_not_dvd 3 (by decide) _ (by omega), mul_zero]
    rw [h0, sub_zero]
  · set k := n / 3
    have hn : n = 3 * k + 1 := by omega
    rw [hn, coeff_expand_of_not_dvd 3 (by decide) _ (by omega), zero_sub,
      mul_assoc, ← map_ofNat C 3, coeff_C_mul, coeff_succ_X_mul, coeff_expand_mul]
    rw [coeff_f1_cube, show 𝔣 3 ^ 3 = expand 3 (by decide) (𝔣 1 ^ 3) by
      rw [map_pow, expand_qEulerProduct 3 1 (by decide) one_ne_zero]]
    by_cases h3k : 3 ∣ k
    · obtain ⟨m, hm_eq⟩ := h3k
      rw [hm_eq, coeff_expand_mul, coeff_f1_cube, Finset.mul_sum, ← Finset.sum_neg_distrib]
      have hterm : ∀ t ∈ Finset.range (3 * (3 * m) + 1 + 1),
          (if t * (t + 1) / 2 = 3 * (3 * m) + 1 then (-1 : ℤ) ^ t * (2 * t + 1) else 0) ≠ 0 →
          t ∈ (Finset.range (m + 1)).image (fun r => 3 * r + 1) := by
        intro t ht hne
        split_ifs at hne with heq
        · have ht3 : t % 3 = 1 := by
            have h2 : t * (t + 1) = 2 * (3 * (3 * m) + 1) := by
              have hev : Even (t * (t + 1)) := Nat.even_mul_succ_self t
              obtain ⟨c, hc⟩ := hev; omega
            have hmod : (t % 3) * ((t + 1) % 3) % 3 = (2 * (3 * (3 * m) + 1)) % 3 := by
              rw [← Nat.mul_mod, h2]
            have htmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
            rcases htmod with h | h | h
            · rw [h] at hmod; omega
            · exact h
            · have h1 : (t + 1) % 3 = 0 := by omega
              rw [h1] at hmod; omega
          set r := t / 3
          have htr : t = 3 * r + 1 := by omega
          have hrm : r * (r + 1) / 2 = m := by
            have h1 := two_mul_tri t
            have h2 := two_mul_tri r
            rw [heq, htr] at h1
            have : (3 * r + 1) * (3 * r + 1 + 1) = 9 * (r * (r + 1)) + 2 := by ring
            omega
          have hrle : r ≤ m := (le_tri r).trans (by omega)
          exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), htr.symm⟩
        · exact absurd rfl hne
      rw [← Finset.sum_subset (s₁ := (Finset.range (m + 1)).image (fun r => 3 * r + 1))
        (fun t ht => by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
          rw [Finset.mem_range] at hr ⊢; omega) (fun t ht hnot => by
            by_contra hne; exact hnot (hterm t ht hne))]
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq_iff : (3 * r + 1) * (3 * r + 1 + 1) / 2 = 3 * (3 * m) + 1 ↔ r * (r + 1) / 2 = m := by
        have hev1 := Nat.even_mul_succ_self (3 * r + 1)
        have hev2 := Nat.even_mul_succ_self r
        obtain ⟨c1, hc1⟩ := hev1; obtain ⟨c2, hc2⟩ := hev2
        have : (3 * r + 1) * (3 * r + 1 + 1) = 9 * (r * (r + 1)) + 2 := by ring
        omega
      by_cases hr : r * (r + 1) / 2 = m
      · rw [ite_eq_left (heq_iff.mpr hr), ite_eq_left hr]
        have hpow : (-1 : ℤ) ^ (3 * r + 1) = -((-1 : ℤ) ^ r) := by
          rw [pow_succ, pow_mul]; norm_num
        rw [hpow]; push_cast; ring
      · rw [ite_eq_right (mt heq_iff.mp hr), ite_eq_right hr]; ring
    · rw [coeff_expand_of_not_dvd 3 (by decide) _ h3k, mul_zero, neg_zero]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right]
      intro heq
      have h2 : t * (t + 1) = 2 * (3 * k + 1) := by
        have hev := Nat.even_mul_succ_self t; obtain ⟨c, hc⟩ := hev; omega
      have ht3 : t % 3 = 1 := by
        have hmod : (t % 3) * ((t + 1) % 3) % 3 = (2 * (3 * k + 1)) % 3 := by
          rw [← Nat.mul_mod, h2]
        have htmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases htmod with h | h | h
        · rw [h] at hmod; omega
        · exact h
        · have h1 : (t + 1) % 3 = 0 := by omega
          rw [h1] at hmod; omega
      set r := t / 3
      have htr : t = 3 * r + 1 := by omega
      have h9 : (3 * r + 1) * (3 * r + 1 + 1) = 9 * (r * (r + 1)) + 2 := by ring
      have hev := Nat.even_mul_succ_self r; obtain ⟨c, hc⟩ := hev
      rw [htr] at h2
      exact h3k ⟨3 * c, by omega⟩
  · set k := n / 3
    have hn : n = 3 * k + 2 := by omega
    rw [hn, coeff_expand_of_not_dvd 3 (by decide) _ (by omega), zero_sub,
      mul_assoc, ← map_ofNat C 3, coeff_C_mul, coeff_succ_X_mul,
      coeff_expand_of_not_dvd 3 (by decide) _ (by omega), mul_zero, neg_zero]
    rw [coeff_f1_cube]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro heq
    have h2 : t * (t + 1) = 2 * (3 * k + 2) := by
      have hev := Nat.even_mul_succ_self t; obtain ⟨c, hc⟩ := hev; omega
    have hmod : (t % 3) * ((t + 1) % 3) % 3 = (2 * (3 * k + 2)) % 3 := by
      rw [← Nat.mul_mod, h2]
    have htmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases htmod with h | h | h
    · rw [h] at hmod; omega
    · have h1 : (t + 1) % 3 = 2 := by omega
      rw [h, h1] at hmod; omega
    · have h1 : (t + 1) % 3 = 0 := by omega
      rw [h1] at hmod; omega

private lemma C1Series_mod2 : psModEq 2 C1Series (𝔣 1) := by
  intro n
  rw [C1Series, coeff_mod3Part, Nat.add_zero, coeff_f1_cube, qEulerProduct_one]
  by_cases hpent : n ∈ Set.range pentagonal
  · obtain ⟨m, rfl⟩ := hpent
    rw [coeff_pentagonalSeries_pentagonal]
    have hodd_rhs : Int.ModEq 2 (m.negOnePow : ℤ) 1 := by
      rcases Int.even_or_odd m with he | ho
      · rw [Int.negOnePow_even m he]; rfl
      · rw [Int.negOnePow_odd m ho]; decide
    have hpm : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m
    have ht_ex : ∃ t0 : ℕ, t0 * (t0 + 1) / 2 = 3 * pentagonal m := by
      rcases lt_trichotomy m 0 with hm | rfl | hm
      · refine ⟨3 * (-m).toNat, ?_⟩
        have h1 : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        have htri := two_mul_tri (3 * (-m).toNat)
        have hmul : ((3 * (-m).toNat * (3 * (-m).toNat + 1) : ℕ) : ℤ) =
            6 * (pentagonal m : ℤ) := by
          push_cast; rw [h1]; linarith
        have htriZ := congrArg (Nat.cast : ℕ → ℤ) htri
        rw [Nat.cast_mul, hmul] at htriZ
        have : (2 : ℤ) * ((3 * (-m).toNat * (3 * (-m).toNat + 1) / 2 : ℕ) : ℤ) =
            2 * ((3 * pentagonal m : ℕ) : ℤ) := by
          rw [Nat.cast_mul]; push_cast at htriZ ⊢; linarith
        omega
      · exact ⟨0, by have := two_mul_natCast_pentagonal 0; omega⟩
      · refine ⟨3 * m.toNat - 1, ?_⟩
        have hpos : 1 ≤ m.toNat := by omega
        have h1 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
        have htri := two_mul_tri (3 * m.toNat - 1)
        have hsub : ((3 * m.toNat - 1 : ℕ) : ℤ) = 3 * m - 1 := by omega
        have hadd : ((3 * m.toNat - 1 + 1 : ℕ) : ℤ) = 3 * m := by omega
        have hmul : (((3 * m.toNat - 1) * (3 * m.toNat - 1 + 1) : ℕ) : ℤ) =
            6 * (pentagonal m : ℤ) := by
          rw [Nat.cast_mul, hsub, hadd]; linarith
        have htriZ := congrArg (Nat.cast : ℕ → ℤ) htri
        rw [Nat.cast_mul, hmul] at htriZ
        have : (2 : ℤ) * (((3 * m.toNat - 1) * (3 * m.toNat - 1 + 1) / 2 : ℕ) : ℤ) =
            2 * ((3 * pentagonal m : ℕ) : ℤ) := by
          rw [Nat.cast_mul]; push_cast at htriZ ⊢; linarith
        omega
    obtain ⟨t0, ht0⟩ := ht_ex
    have ht0_le : t0 ≤ 3 * pentagonal m := (le_tri t0).trans (by omega)
    have huniq : ∀ t : ℕ, t * (t + 1) / 2 = 3 * pentagonal m → t = t0 :=
      fun t ht => tri_inj (ht.trans ht0.symm)
    rw [Finset.sum_eq_single t0 (fun t _ hne => ite_eq_right (fun h => hne (huniq t h)))
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h), ite_eq_left ht0]
    refine Int.ModEq.trans ?_ hodd_rhs.symm
    have h1 : Int.ModEq 2 ((-1 : ℤ) ^ t0) 1 := by
      rcases Nat.even_or_odd t0 with he | ho
      · rw [he.neg_one_pow]
      · rw [ho.neg_one_pow]; decide
    have h2 : Int.ModEq 2 (2 * (t0 : ℤ) + 1) 1 := by
      rw [Int.modEq_iff_dvd]; exact ⟨-t0, by ring⟩
    simpa using h1.mul h2
  · rw [coeff_pentagonalSeries_eq_zero _ hpent]
    have hzero : ∑ t ∈ Finset.range (3 * n + 1),
        (if t * (t + 1) / 2 = 3 * n then (-1 : ℤ) ^ t * (2 * t + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ite_eq_right fun ht => hpent ?_
      have h2 : t * (t + 1) = 6 * n := by
        have hev := Nat.even_mul_succ_self t; obtain ⟨c, hc⟩ := hev; omega
      have hmod : (t % 3) * ((t + 1) % 3) % 3 = (6 * n) % 3 := by rw [← Nat.mul_mod, h2]
      have htmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases htmod with h | h | h
      · obtain ⟨q, rfl⟩ : 3 ∣ t := Nat.dvd_of_mod_eq_zero h
        refine ⟨-(q : ℤ), ?_⟩
        have hpm := two_mul_natCast_pentagonal (-(q : ℤ))
        have hmul : (3 * (q : ℤ)) * (3 * (q : ℤ) + 1) = 6 * (n : ℤ) := by
          zify at h2; exact h2
        have hzn : (pentagonal (-(q : ℤ)) : ℤ) = (n : ℤ) := by linarith
        exact Int.ofNat.inj hzn
      · have h1 : (t + 1) % 3 = 2 := by omega
        rw [h, h1] at hmod; omega
      · obtain ⟨q, hq⟩ : 3 ∣ (t + 1) := by omega
        refine ⟨(q : ℤ), ?_⟩
        have hpm := two_mul_natCast_pentagonal (q : ℤ)
        have htz : (t : ℤ) = 3 * (q : ℤ) - 1 := by omega
        zify at h2; nlinarith
    rw [hzero]

/-- `C1(X²)` exact identity from `f₂³ = (f₁²/f₂) * (f₂²/f₁)²`. -/
private lemma C1_expand2_cleared :
    expand 2 two_ne_zero C1Series * (𝔣 1 ^ 2 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3) =
      𝔣 2 ^ 3 * 𝔣 3 ^ 9 - 2 * X * 𝔣 1 ^ 3 * 𝔣 6 ^ 9 := by
  have hphi := qEulerProduct_sq_div_three_dissection
  have hpsi := psi_three_dissection_ps
  -- Multiply `hphi * hpsi^2`:
  -- `f₁² f₆ f₉ f₁₈ * (f₂² f₃ f₉ f₁₈)² = f₂ (f₆ f₉³ - 2 X f₃ f₁₈³) * f₁² (f₆ f₉³ + X f₃ f₁₈³)²`
  have hmul :
      𝔣 2 ^ 3 * (𝔣 3 ^ 2 * 𝔣 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3) =
        𝔣 6 ^ 3 * 𝔣 9 ^ 9 - 2 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9 -
          3 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 6 := by
    have hU : IsUnit (𝔣 1 ^ 2 * 𝔣 2) :=
      ((isUnit_qEulerProduct le_rfl).pow 2).mul (isUnit_qEulerProduct (by decide))
    apply hU.mul_right_cancel
    have h1 : (𝔣 1 ^ 2 * 𝔣 6 * 𝔣 9 * 𝔣 18) * (𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18) ^ 2 =
        (𝔣 2 * 𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 2 * 𝔣 3 * 𝔣 18 ^ 3) *
          (𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3 + X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3) ^ 2 := by
      rw [hphi, hpsi]
    linear_combination h1
  -- Expand `f1_cube_three_dissection` by 2: `f₂³ = expand 6 C1Series - 3 X² f₁₈³`!
  have hf2_cube : 𝔣 2 ^ 3 = expand 3 (by decide) (expand 2 two_ne_zero C1Series) -
      3 * X ^ 2 * 𝔣 18 ^ 3 := by
    have h := congrArg (expand 2 two_ne_zero) f1_cube_three_dissection
    simp only [map_sub, map_mul, map_pow, map_ofNat, expand_X,
      expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 9 two_ne_zero (by decide)] at h
    have hexp_comm : expand 2 two_ne_zero (expand 3 (by decide) C1Series) =
        expand 3 (by decide) (expand 2 two_ne_zero C1Series) := by
      ext n
      by_cases h6 : 6 ∣ n
      · obtain ⟨k, rfl⟩ := h6
        rw [show 6 * k = 2 * (3 * k) by ring, coeff_expand_mul, coeff_expand_mul,
          show 2 * (3 * k) = 3 * (2 * k) by ring, coeff_expand_mul, coeff_expand_mul]
      · have hL : coeff n (expand 2 two_ne_zero (expand 3 (by decide) C1Series)) = 0 := by
          by_cases h2 : 2 ∣ n
          · obtain ⟨q, rfl⟩ := h2
            rw [coeff_expand_mul]
            exact coeff_expand_of_not_dvd 3 (by decide) _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
          · exact coeff_expand_of_not_dvd 2 two_ne_zero _ h2
        have hR : coeff n (expand 3 (by decide) (expand 2 two_ne_zero C1Series)) = 0 := by
          by_cases h3 : 3 ∣ n
          · obtain ⟨q, rfl⟩ := h3
            rw [coeff_expand_mul]
            exact coeff_expand_of_not_dvd 2 two_ne_zero _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
          · exact coeff_expand_of_not_dvd 3 (by decide) _ h3
        rw [hL, hR]
    rwa [hexp_comm] at h
  rw [hf2_cube] at hmul
  have hC6 : expand 3 (by decide) (expand 2 two_ne_zero C1Series) *
      (𝔣 3 ^ 2 * 𝔣 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3) =
      𝔣 6 ^ 3 * 𝔣 9 ^ 9 - 2 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9 := by
    linear_combination hmul
  have hexp : expand 3 (by decide)
      (expand 2 two_ne_zero C1Series * (𝔣 1 ^ 2 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3)) =
      expand 3 (by decide) (𝔣 2 ^ 3 * 𝔣 3 ^ 9 - 2 * X * 𝔣 1 ^ 3 * 𝔣 6 ^ 9) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, expand_X,
      expand_qEulerProduct 3 1 (by decide) one_ne_zero,
      expand_qEulerProduct 3 2 (by decide) two_ne_zero,
      expand_qEulerProduct 3 3 (by decide) (by decide),
      expand_qEulerProduct 3 6 (by decide) (by decide)]
    exact hC6
  ext n
  have h := congrArg (coeff (3 * n)) hexp
  simpa only [coeff_expand_mul] using h

/-- The triangular-number theta series `ψ(X) = ∑_{j ≥ 0} X^{j(j+1)/2}`. -/
private noncomputable def psiSeries : ℤ⟦X⟧ :=
  letI := Classical.propDecidable
  PowerSeries.mk fun n => if ∃ j : ℕ, j * (j + 1) / 2 = n then 1 else 0

private lemma coeff_psiSeries (n : ℕ) :
    letI := Classical.propDecidable
    coeff n psiSeries = if ∃ j : ℕ, j * (j + 1) / 2 = n then 1 else 0 := by
  simp [psiSeries]

private lemma psiSeries_mul_f1 : psiSeries * 𝔣 1 = 𝔣 2 ^ 2 := by
  classical
  have hpsi_rep : Represents psiSeries (fun q => QPochhammer.qPochhammerInfRaw (q ^ 2) (q ^ 2) ^ 2 /
      QPochhammer.qPochhammerInfRaw q q) := by
    intro τ
    dsimp only
    have hq : ‖𝕢 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    rw [← (ramanujan_psi_f_chi_eq_qPochhammer (𝕢 τ) hq).1]
    -- `ramanujanThetaRaw q (q^3) = ∑' j : ℕ, q^{j(j+1)/2}`
    have hsum_nat : HasSum (fun j : ℕ => 𝕢 τ ^ (j * (j + 1) / 2))
        (ramanujanThetaRaw (𝕢 τ) (𝕢 τ ^ 3)) := by
      let e : ℤ ≃ ℕ :=
        { toFun := fun k => if k ≤ 0 then 2 * (-k).toNat else 2 * k.toNat - 1
          invFun := fun j => if j % 2 = 0 then -((j / 2 : ℕ) : ℤ) else ((j / 2 + 1 : ℕ) : ℤ)
          left_inv := fun k => by
            dsimp only
            split_ifs with h1 h2 <;> omega
          right_inv := fun j => by
            dsimp only
            split_ifs with h1 h2 <;> omega }
      have hterm : ∀ k : ℤ,
          𝕢 τ ^ (k * (k + 1) / 2).toNat * (𝕢 τ ^ 3) ^ (k * (k - 1) / 2).toNat =
            𝕢 τ ^ (e k * (e k + 1) / 2) := by
        intro k
        have hq0 : 𝕢 τ ≠ 0 := Function.Periodic.qParam_ne_zero _
        have h1 : 2 ∣ k * (k + 1) := by
          rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨r * (r + r + 1), by ring⟩
          · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
        have h2 : 2 ∣ k * (k - 1) := by
          rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨r * (r + r - 1), by ring⟩
          · exact ⟨(2 * r + 1) * r, by ring⟩
        obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2
        have hdiv1 : k * (k + 1) / 2 = a1 := by omega
        have hdiv2 : k * (k - 1) / 2 = a2 := by omega
        have ha1_nn : 0 ≤ a1 := by
          rcases le_or_gt 0 k with hk | hk <;> nlinarith
        have ha2_nn : 0 ≤ a2 := by
          rcases le_or_gt 0 k with hk | hk <;> nlinarith
        rw [hdiv1, hdiv2, ← pow_mul, ← pow_add]
        congr 1
        apply Nat.cast_injective (R := ℤ)
        rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg ha1_nn, Int.toNat_of_nonneg ha2_nn,
          Nat.cast_ofNat]
        dsimp only [e]
        simp only [Equiv.coe_fn_mk]
        split_ifs with hk
        · have hkn : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          have htri := two_mul_tri (2 * (-k).toNat)
          have htri' : (2 : ℤ) * ((2 * (-k).toNat * (2 * (-k).toNat + 1) / 2 : ℕ) : ℤ) =
              2 * (-k) * (2 * (-k) + 1) := by
            have := congrArg (Nat.cast : ℕ → ℤ) htri
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_one, hkn] at this
            simpa using this
          linarith
        · have hkn : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
          have hpos : 1 ≤ k.toNat := by omega
          have htri := two_mul_tri (2 * k.toNat - 1)
          have hsub : ((2 * k.toNat - 1 : ℕ) : ℤ) = 2 * k - 1 := by omega
          have hadd : ((2 * k.toNat - 1 + 1 : ℕ) : ℤ) = 2 * k := by omega
          have htri' : (2 : ℤ) * (((2 * k.toNat - 1) * (2 * k.toNat - 1 + 1) / 2 : ℕ) : ℤ) =
              (2 * k - 1) * (2 * k) := by
            have := congrArg (Nat.cast : ℕ → ℤ) htri
            rw [Nat.cast_mul, Nat.cast_mul, hsub, hadd] at this
            simpa using this
          linarith
      have hsumm : Summable (fun k : ℤ =>
          𝕢 τ ^ (k * (k + 1) / 2).toNat * (𝕢 τ ^ 3) ^ (k * (k - 1) / 2).toNat) := by
        rw [← e.symm.summable_iff]
        refine Summable.of_norm_bounded (g := fun n : ℕ => ‖𝕢 τ‖ ^ n)
          (summable_geometric_of_lt_one (norm_nonneg _) hq) fun j => ?_
        rw [Function.comp_apply]
        have h1 := hterm (e.symm j)
        rw [e.apply_symm_apply] at h1
        rw [h1, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (le_tri j)
      have hhs : HasSum (fun j : ℕ => 𝕢 τ ^ (j * (j + 1) / 2))
          (∑' k : ℤ, 𝕢 τ ^ (k * (k + 1) / 2).toNat * (𝕢 τ ^ 3) ^ (k * (k - 1) / 2).toNat) :=
        (e.symm.hasSum_iff.mpr hsumm.hasSum).congr_fun fun j => by
          rw [Function.comp_apply]
          have h1 := hterm (e.symm j)
          rw [e.apply_symm_apply] at h1
          exact h1.symm
      simpa [ramanujanThetaRaw, ramanujanThetaTerm] using hhs
    apply (tri_inj.hasSum_iff ?_).mp
    · refine hsum_nat.congr_fun fun j => ?_
      simp [Function.comp_apply, coeff_psiSeries]
    · intro n hn
      have hne : ¬ ∃ j : ℕ, j * (j + 1) / 2 = n := by simpa [Set.mem_range] using hn
      simp [coeff_psiSeries, hne]
  have h1 := represents_euler 1 one_ne_zero; simp only [pow_one] at h1
  have h2 := represents_euler 2 two_ne_zero
  refine (hpsi_rep.mul h1).eq_of_eval (h2.pow 2) fun q _ hq => ?_
  rw [qPochhammerInfRaw_eq_eulerFunction hq,
    qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq two_ne_zero)]
  exact div_mul_cancel₀ _ (euler_ne_zero hq)

private lemma coeff_psiSeries_pow_four (n : ℕ) :
    coeff n (psiSeries ^ 4) = ∑ d ∈ Nat.divisors (2 * n + 1), (d : ℤ) := by
  classical
  have htri_inj := tri_inj
  have htri_le := le_tri
  let P : ℤ⟦X⟧ := ∑ j : Fin (n + 1), (X : ℤ⟦X⟧) ^ (j.val * (j.val + 1) / 2)
  have hagree : ∀ m ≤ n, coeff m psiSeries = coeff m P := by
    intro m hm
    rw [coeff_psiSeries, map_sum]
    simp_rw [coeff_X_pow]
    by_cases h : ∃ j : ℕ, j * (j + 1) / 2 = m
    · obtain ⟨j0, hj0⟩ := h
      have hj0_lt : j0 < n + 1 := Nat.lt_succ_of_le ((htri_le j0).trans (hj0.le.trans hm))
      rw [ite_eq_left ⟨j0, hj0⟩, Finset.sum_eq_single ⟨j0, hj0_lt⟩]
      · simp [hj0]
      · intro j _ hne
        rw [ite_eq_right]
        intro heq
        exact hne (Fin.ext (htri_inj (heq.symm.trans hj0.symm)))
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      intro j _
      rw [ite_eq_right]
      intro heq
      exact h ⟨j.val, heq.symm⟩
  have hpow_agree : ∀ k : ℕ, ∀ m ≤ n, coeff m (psiSeries ^ k) = coeff m (P ^ k) := by
    intro k
    induction k with
    | zero => intro m _; rfl
    | succ k ih =>
      intro m hm
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h1 : p.1 ≤ m := by
        have := Finset.mem_antidiagonal.mp hp; omega
      have h2 : p.2 ≤ m := by
        have := Finset.mem_antidiagonal.mp hp; omega
      rw [ih p.1 (h1.trans hm), hagree p.2 (h2.trans hm)]
  have hP4 : P ^ 4 = ∑ t : Fin 4 → Fin (n + 1),
      (X : ℤ⟦X⟧) ^ (∑ i : Fin 4, (t i).val * ((t i).val + 1) / 2) := by
    dsimp only [P]
    rw [Fintype.sum_pow]
    simp_rw [Finset.prod_pow_eq_pow_sum]
  have hcard : coeff n (P ^ 4) =
      (Fintype.card { t : Fin 4 → Fin (n + 1) //
        (∑ i, ((t i).val * ((t i).val + 1) / 2)) = n } : ℤ) := by
    rw [hP4, map_sum]
    simp_rw [coeff_X_pow]
    have hsw : ∀ t : Fin 4 → Fin (n + 1),
        (if n = ∑ i, (t i).val * ((t i).val + 1) / 2 then (1 : ℤ) else 0) =
        if (∑ i, (t i).val * ((t i).val + 1) / 2) = n then (1 : ℤ) else 0 := fun t => by
      by_cases h : (∑ i, (t i).val * ((t i).val + 1) / 2) = n
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    simp_rw [hsw, Finset.sum_boole, Fintype.card_subtype]
  rw [hpow_agree 4 n le_rfl, hcard, four_triangular_numbers_eq_divisor_sum]
  push_cast; rfl

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    ∑ d ∈ Nat.divisors (a * b), d = (∑ d ∈ Nat.divisors a, d) * (∑ d ∈ Nat.divisors b, d) := by
  simpa [ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop

/-- Prime-to-3 divisor sum: `σ₁⁽³⁾(n) = σ₁(n / 3^{v₃(n)})`. -/
private def sigmaNo3 (n : ℕ) : ℕ :=
  ∑ d ∈ Nat.divisors (n / 3 ^ n.factorization 3), d

private lemma sigmaNo3_eq_sub (k : ℕ) :
    (sigmaNo3 (2 * k + 1) : ℤ) =
      (∑ d ∈ Nat.divisors (2 * k + 1), (d : ℤ)) -
        if 3 ∣ (2 * k + 1) then 3 * ∑ d ∈ Nat.divisors ((2 * k + 1) / 3), (d : ℤ) else 0 := by
  have hpos : 2 * k + 1 ≠ 0 := by omega
  by_cases h3 : 3 ∣ (2 * k + 1)
  · rw [ite_eq_left h3]
    set e := (2 * k + 1).factorization 3
    set m := (2 * k + 1) / 3 ^ e
    have he : 1 ≤ e :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp (by simpa using h3)
    have hdvd : 3 ^ e ∣ (2 * k + 1) := Nat.ordProj_dvd (2 * k + 1) 3
    have hm_eq : 2 * k + 1 = 3 ^ e * m := (Nat.mul_div_cancel' hdvd).symm
    have h3m_ndvd : ¬ 3 ∣ m := by
      intro h3m
      have : 3 ^ (e + 1) ∣ (2 * k + 1) := by
        obtain ⟨r, hr⟩ := h3m; exact ⟨r, by rw [hm_eq, hr, pow_succ]; ring⟩
      have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp this
      omega
    have hm_cop : Nat.Coprime (3 ^ e) m :=
      Nat.Coprime.pow_left e (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr h3m_ndvd)
    have hm_eq' : (2 * k + 1) / 3 = 3 ^ (e - 1) * m := by
      have : 3 ^ e * m = 3 * (3 ^ (e - 1) * m) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel he]
      rw [hm_eq, this, Nat.mul_div_cancel_left _ (by decide)]
    have hm_cop' : Nat.Coprime (3 ^ (e - 1)) m :=
      Nat.Coprime.pow_left (e - 1) (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr h3m_ndvd)
    have hmul1 : ∑ d ∈ Nat.divisors (2 * k + 1), d =
        (∑ d ∈ Nat.divisors (3 ^ e), d) * (∑ d ∈ Nat.divisors m, d) := by
      rw [hm_eq, sum_divisors_mul_coprime hm_cop]
    have hmul2 : ∑ d ∈ Nat.divisors ((2 * k + 1) / 3), d =
        (∑ d ∈ Nat.divisors (3 ^ (e - 1)), d) * (∑ d ∈ Nat.divisors m, d) := by
      rw [hm_eq', sum_divisors_mul_coprime hm_cop']
    have hpow_sum (r : ℕ) : ∑ d ∈ Nat.divisors (3 ^ r), d = ∑ i ∈ Finset.range (r + 1), 3 ^ i := by
      rw [Nat.divisors_prime_pow Nat.prime_three, Finset.sum_map]; rfl
    have hgeom : (∑ d ∈ Nat.divisors (3 ^ e), d) =
        1 + 3 * (∑ d ∈ Nat.divisors (3 ^ (e - 1)), d) := by
      rw [hpow_sum e, hpow_sum (e - 1), show e + 1 = (e - 1 + 1) + 1 by omega,
        Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
    have hcast1 : (∑ d ∈ Nat.divisors (2 * k + 1), (d : ℤ)) =
        ((∑ d ∈ Nat.divisors (2 * k + 1), d : ℕ) : ℤ) := by push_cast; rfl
    have hcast2 : (∑ d ∈ Nat.divisors ((2 * k + 1) / 3), (d : ℤ)) =
        ((∑ d ∈ Nat.divisors ((2 * k + 1) / 3), d : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast1, hcast2, hmul1, hmul2, hgeom, sigmaNo3]
    push_cast; ring
  · rw [ite_eq_right h3, sub_zero, sigmaNo3, Nat.factorization_eq_zero_of_not_dvd h3,
      pow_zero, Nat.div_one]
    push_cast; rfl

/-- `sigmaNo3Series = ψ(X)⁴ - 3 X ψ(X³)⁴` has `k`-th coefficient `sigmaNo3 (2k + 1)`. -/
private noncomputable def sigmaNo3Series : ℤ⟦X⟧ :=
  psiSeries ^ 4 - 3 * X * expand 3 (by decide) (psiSeries ^ 4)

private lemma coeff_sigmaNo3Series (k : ℕ) :
    coeff k sigmaNo3Series = (sigmaNo3 (2 * k + 1) : ℤ) := by
  rw [sigmaNo3Series, map_sub, coeff_psiSeries_pow_four, sigmaNo3_eq_sub]
  congr 1
  rw [mul_assoc, (map_ofNat C 3).symm, coeff_C_mul]
  by_cases h3 : 3 ∣ (2 * k + 1)
  · rw [ite_eq_left h3]
    have hk : k % 3 = 1 := by omega
    set m := k / 3
    have hkm : k = 3 * m + 1 := by omega
    rw [hkm, coeff_succ_X_mul, coeff_expand_mul, coeff_psiSeries_pow_four]
    have hdiv : (2 * (3 * m + 1) + 1) / 3 = 2 * m + 1 := by omega
    rw [hdiv]
  · rw [ite_eq_right h3]
    cases k with
    | zero => simp
    | succ r =>
      rw [coeff_succ_X_mul, coeff_expand_of_not_dvd 3 (by decide) _ (by omega), mul_zero]

/-- Cleared identity: `(f₂ f₆² / (f₁ f₃)) C1(X²) = sigmaNo3Series`. -/
private lemma C1_expand2_mul_eq_sigmaNo3Series :
    expand 2 two_ne_zero C1Series * (𝔣 2 * 𝔣 6 ^ 2) =
      sigmaNo3Series * (𝔣 1 * 𝔣 3) := by
  have hpsi4 : psiSeries ^ 4 * 𝔣 1 ^ 4 = 𝔣 2 ^ 8 := by
    calc
      psiSeries ^ 4 * 𝔣 1 ^ 4 = (psiSeries * 𝔣 1) ^ 4 := by ring
      _ = (𝔣 2 ^ 2) ^ 4 := by rw [psiSeries_mul_f1]
      _ = 𝔣 2 ^ 8 := by ring
  have hpsi4_3 : expand 3 (by decide) (psiSeries ^ 4) * 𝔣 3 ^ 4 = 𝔣 6 ^ 8 := by
    have h := congrArg (expand 3 (by decide)) hpsi4
    rw [map_mul, map_pow (expand 3 (by decide)) (𝔣 1) 4,
      map_pow (expand 3 (by decide)) (𝔣 2) 8,
      expand_qEulerProduct 3 1 (by decide) one_ne_zero,
      expand_qEulerProduct 3 2 (by decide) two_ne_zero] at h
    exact h
  have hsig : sigmaNo3Series * (𝔣 1 ^ 4 * 𝔣 3 ^ 4) =
      𝔣 2 ^ 8 * 𝔣 3 ^ 4 - 3 * X * 𝔣 1 ^ 4 * 𝔣 6 ^ 8 := by
    rw [sigmaNo3Series, sub_mul]
    calc
      psiSeries ^ 4 * (𝔣 1 ^ 4 * 𝔣 3 ^ 4) -
          3 * X * expand 3 (by decide) (psiSeries ^ 4) * (𝔣 1 ^ 4 * 𝔣 3 ^ 4)
        = (psiSeries ^ 4 * 𝔣 1 ^ 4) * 𝔣 3 ^ 4 -
            3 * X * (expand 3 (by decide) (psiSeries ^ 4) * 𝔣 3 ^ 4) * 𝔣 1 ^ 4 := by ring
      _ = 𝔣 2 ^ 8 * 𝔣 3 ^ 4 - 3 * X * 𝔣 1 ^ 4 * 𝔣 6 ^ 8 := by rw [hpsi4, hpsi4_3]; ring
  have hU : IsUnit (𝔣 1 ^ 3 * 𝔣 3 ^ 3 * 𝔣 6) :=
    (((isUnit_qEulerProduct le_rfl).pow 3).mul ((isUnit_qEulerProduct (by decide)).pow 3)).mul
      (isUnit_qEulerProduct (by decide))
  apply hU.mul_right_cancel
  calc
    expand 2 two_ne_zero C1Series * (𝔣 2 * 𝔣 6 ^ 2) * (𝔣 1 ^ 3 * 𝔣 3 ^ 3 * 𝔣 6)
      = 𝔣 1 * (expand 2 two_ne_zero C1Series * (𝔣 1 ^ 2 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3)) := by ring
    _ = 𝔣 1 * (𝔣 2 ^ 3 * 𝔣 3 ^ 9 - 2 * X * 𝔣 1 ^ 3 * 𝔣 6 ^ 9) := by rw [C1_expand2_cleared]
    _ = 𝔣 1 * 𝔣 2 ^ 3 * 𝔣 3 ^ 9 - 2 * X * 𝔣 1 ^ 4 * 𝔣 6 ^ 9 := by ring
    _ = (𝔣 2 ^ 8 * 𝔣 3 ^ 4 * 𝔣 6 - X * 𝔣 1 ^ 4 * 𝔣 6 ^ 9) - 2 * X * 𝔣 1 ^ 4 * 𝔣 6 ^ 9 := by
          rw [six_cube_nine_six_ps]
    _ = (𝔣 2 ^ 8 * 𝔣 3 ^ 4 - 3 * X * 𝔣 1 ^ 4 * 𝔣 6 ^ 8) * 𝔣 6 := by ring
    _ = sigmaNo3Series * (𝔣 1 ^ 4 * 𝔣 3 ^ 4) * 𝔣 6 := by rw [← hsig]
    _ = sigmaNo3Series * (𝔣 1 * 𝔣 3) * (𝔣 1 ^ 3 * 𝔣 3 ^ 3 * 𝔣 6) := by ring

/-- Master 4: `bped_{3,6}(6k + 3) ≡ 12 * sigmaNo3(2k + 1) + 16 * coeff k (X * f₁₂³) (mod 32)`. -/
private lemma G36_6k3_mod32 (k : ℕ) :
    overpartitionPairEvenDistinct 3 6 (6 * k + 3) ≡
      12 * (sigmaNo3 (2 * k + 1) : ℤ) + 16 * coeff k (X * 𝔣 12 ^ 3) [ZMOD 32] := by
  -- From `G36_odd_cleared`: `oddPart G36 * f₁⁶ f₃² = 2 f₂⁶ f₆² = 2 f₂³ f₆² (f₂/f₁²)³`.
  -- Multiply by `(f₃⁸ f₉ f₁₈⁴)³` and use `phi_neg_norm_three_ps` & 3-dissection:
  -- Set `U0 = f₆ f₉³`, `V0 = 2 f₃ f₁₈³`, so `f₁² (f₆ f₉ f₁₈) = f₂ (U0 - X V0)` and
  -- `U0³ - X³ V0³ = f₆³ f₉⁹ - 8 X³ f₃³ f₁₈⁹` while `phi_neg_norm_three_ps` says
  -- `f₆ (U0³ - X³ V0³) = f₃⁸ f₉ f₁₈⁴`, hence
  -- `f₂ (U0² + X U0 V0 + X² V0²) * (f₆ f₉ f₁₈) * f₆ = f₁² ...` Wait:
  -- `(U0 - X V0) * (U0² + X U0 V0 + X² V0²) = U0³ - X³ V0³`.
  -- Multiply by `f₂ * f₆`:
  -- `f₁² * (f₆² f₉ f₁₈) * (U0² + X U0 V0 + X² V0²) = f₂ * f₃⁸ f₉ f₁₈⁴`!
  -- Cancel `f₉ f₁₈`:
  -- `f₁² * (f₆² * (U0² + X U0 V0 + X² V0²)) = f₂ * f₃⁸ f₁₈³` — no, wait:
  -- `(U0 - X V0) * f₂ = f₁² * f₆ f₉ f₁₈`, so
  -- `f₁² * f₆² f₉ f₁₈ * (U0² + X U0 V0 + X² V0²) = f₂ * f₆ * (U0³ - X³ V0³) = f₂ * f₃⁸ f₉ f₁₈⁴`!
  -- Cancel `f₉ f₁₈`:
  -- `f₁² * f₆² * (U0² + X U0 V0 + X² V0²) = f₂ * f₃⁸ f₁₈³`!
  set U0 := 𝔣 6 * 𝔣 9 ^ 3
  set V0 := 2 * 𝔣 3 * 𝔣 18 ^ 3
  have hinv_f1_sq :
      𝔣 2 * 𝔣 3 ^ 8 * 𝔣 18 ^ 3 =
        𝔣 1 ^ 2 * 𝔣 6 ^ 2 * (U0 ^ 2 + X * U0 * V0 + X ^ 2 * V0 ^ 2) := by
    have hU : IsUnit (𝔣 9 * 𝔣 18) :=
      (isUnit_qEulerProduct (by decide)).mul (isUnit_qEulerProduct (by decide))
    apply hU.mul_right_cancel
    have hphi : 𝔣 1 ^ 2 * 𝔣 6 * 𝔣 9 * 𝔣 18 = 𝔣 2 * (U0 - X * V0) := by
      dsimp [U0, V0]; linear_combination qEulerProduct_sq_div_three_dissection
    have hnorm : 𝔣 6 * (U0 ^ 3 - X ^ 3 * V0 ^ 3) = 𝔣 3 ^ 8 * 𝔣 9 * 𝔣 18 ^ 4 := by
      dsimp [U0, V0]; linear_combination phi_neg_norm_three_ps
    calc
      𝔣 2 * 𝔣 3 ^ 8 * 𝔣 18 ^ 3 * (𝔣 9 * 𝔣 18)
        = 𝔣 2 * (𝔣 3 ^ 8 * 𝔣 9 * 𝔣 18 ^ 4) := by ring
      _ = 𝔣 2 * (𝔣 6 * (U0 ^ 3 - X ^ 3 * V0 ^ 3)) := by rw [← hnorm]
      _ = 𝔣 6 * (𝔣 2 * (U0 - X * V0)) * (U0 ^ 2 + X * U0 * V0 + X ^ 2 * V0 ^ 2) := by ring
      _ = 𝔣 6 * (𝔣 1 ^ 2 * 𝔣 6 * 𝔣 9 * 𝔣 18) * (U0 ^ 2 + X * U0 * V0 + X ^ 2 * V0 ^ 2) := by
            rw [← hphi]
      _ = 𝔣 1 ^ 2 * 𝔣 6 ^ 2 * (U0 ^ 2 + X * U0 * V0 + X ^ 2 * V0 ^ 2) * (𝔣 9 * 𝔣 18) := by ring
  -- Cube `hinv_f1_sq` and substitute into `G36_odd_cleared`:
  -- `oddPart G36 * f₃²⁶ f₁₈⁹ = 2 * f₂³ * f₆⁸ * (U0² + X U0 V0 + X² V0²)³`!
  have hG36_cubed :
      oddPart (overpartitionPairEvenDistinctGF 3 6) * (𝔣 3 ^ 26 * 𝔣 18 ^ 9) =
        2 * 𝔣 2 ^ 3 * 𝔣 6 ^ 8 * (U0 ^ 2 + X * U0 * V0 + X ^ 2 * V0 ^ 2) ^ 3 := by
    have hU : IsUnit (𝔣 1 ^ 6) := (isUnit_qEulerProduct le_rfl).pow 6
    apply hU.mul_right_cancel
    calc
      oddPart (overpartitionPairEvenDistinctGF 3 6) * (𝔣 3 ^ 26 * 𝔣 18 ^ 9) * 𝔣 1 ^ 6
        = (oddPart (overpartitionPairEvenDistinctGF 3 6) * (𝔣 1 ^ 6 * 𝔣 3 ^ 2)) *
            (𝔣 3 ^ 24 * 𝔣 18 ^ 9) := by ring
      _ = (2 * 𝔣 2 ^ 6 * 𝔣 6 ^ 2) * (𝔣 3 ^ 24 * 𝔣 18 ^ 9) := by rw [G36_odd_cleared]
      _ = 2 * 𝔣 2 ^ 3 * 𝔣 6 ^ 2 * (𝔣 2 * 𝔣 3 ^ 8 * 𝔣 18 ^ 3) ^ 3 := by ring
      _ = 2 * 𝔣 2 ^ 3 * 𝔣 6 ^ 2 *
            (𝔣 1 ^ 2 * 𝔣 6 ^ 2 * (U0 ^ 2 + X * U0 * V0 + X ^ 2 * V0 ^ 2)) ^ 3 := by
            rw [hinv_f1_sq]
      _ = 2 * 𝔣 2 ^ 3 * 𝔣 6 ^ 8 * (U0 ^ 2 + X * U0 * V0 + X ^ 2 * V0 ^ 2) ^ 3 * 𝔣 1 ^ 6 := by
            ring
  -- Now reduce `(U0² + X U0 V0 + X² V0²)³` mod 16 (times 2 gives mod 32)!
  -- Write `V0 = 2 * W0` where `W0 = f₃ f₁₈³`!
  set W0 := 𝔣 3 * 𝔣 18 ^ 3
  have hV0 : V0 = 2 * W0 := by dsimp [V0, W0]; ring
  have hexp_cube :
      psModEq 16 ((U0 ^ 2 + X * U0 * V0 + X ^ 2 * V0 ^ 2) ^ 3)
        ((U0 ^ 6 + 8 * X ^ 3 * U0 ^ 3 * W0 ^ 3) +
          X * (6 * U0 ^ 5 * W0) +
          X ^ 2 * (24 * U0 ^ 4 * W0 ^ 2)) := by
    rw [hV0]
    have hpol : (U0 ^ 2 + X * U0 * (2 * W0) + X ^ 2 * (2 * W0) ^ 2) ^ 3 -
        ((U0 ^ 6 + 8 * X ^ 3 * U0 ^ 3 * W0 ^ 3) + X * (6 * U0 ^ 5 * W0) +
          X ^ 2 * (24 * U0 ^ 4 * W0 ^ 2)) =
        C 16 * (3 * X ^ 3 * U0 ^ 3 * W0 ^ 3 + 6 * X ^ 4 * U0 ^ 2 * W0 ^ 4 +
          6 * X ^ 5 * U0 * W0 ^ 5 + 4 * X ^ 6 * W0 ^ 6) := by
      rw [map_ofNat C 16]; ring
    intro n
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    rw [← map_sub, hpol, coeff_C_mul]
    omega
  -- Substitute `f₂³ = expand 3 (expand 2 C1Series) - 3 X² f₁₈³`:
  have hf2_cube : 𝔣 2 ^ 3 = expand 3 (by decide) (expand 2 two_ne_zero C1Series) -
      3 * X ^ 2 * 𝔣 18 ^ 3 := by
    have h := congrArg (expand 2 two_ne_zero) f1_cube_three_dissection
    simp only [map_sub, map_mul, map_pow, map_ofNat, expand_X,
      expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 9 two_ne_zero (by decide)] at h
    have hexp_comm : expand 2 two_ne_zero (expand 3 (by decide) C1Series) =
        expand 3 (by decide) (expand 2 two_ne_zero C1Series) := by
      ext n
      by_cases h6 : 6 ∣ n
      · obtain ⟨r, rfl⟩ := h6
        rw [show 6 * r = 2 * (3 * r) by ring, coeff_expand_mul, coeff_expand_mul,
          show 2 * (3 * r) = 3 * (2 * r) by ring, coeff_expand_mul, coeff_expand_mul]
      · have hL : coeff n (expand 2 two_ne_zero (expand 3 (by decide) C1Series)) = 0 := by
          by_cases h2 : 2 ∣ n
          · obtain ⟨q, rfl⟩ := h2
            rw [coeff_expand_mul]
            exact coeff_expand_of_not_dvd 3 (by decide) _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
          · exact coeff_expand_of_not_dvd 2 two_ne_zero _ h2
        have hR : coeff n (expand 3 (by decide) (expand 2 two_ne_zero C1Series)) = 0 := by
          by_cases h3 : 3 ∣ n
          · obtain ⟨q, rfl⟩ := h3
            rw [coeff_expand_mul]
            exact coeff_expand_of_not_dvd 2 two_ne_zero _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
          · exact coeff_expand_of_not_dvd 3 (by decide) _ h3
        rw [hL, hR]
    rwa [hexp_comm] at h
  -- Multiply by `2 * f₂³ * f₆⁸` and extract `mod3Part 1`!
  set u := 𝔣 2 * 𝔣 3 ^ 3
  set w := 𝔣 1 * 𝔣 6 ^ 3
  have hu : expand 3 (by decide) u = U0 := by
    simp only [u, U0, map_mul, map_pow, expand_qEulerProduct 3 2 (by decide) two_ne_zero,
      expand_qEulerProduct 3 3 (by decide) (by decide)]
  have hw : expand 3 (by decide) w = W0 := by
    simp only [w, W0, map_mul, map_pow, expand_qEulerProduct 3 1 (by decide) one_ne_zero,
      expand_qEulerProduct 3 6 (by decide) (by decide)]
  have h36 : expand 3 (by decide) (𝔣 1 ^ 26 * 𝔣 6 ^ 9) = 𝔣 3 ^ 26 * 𝔣 18 ^ 9 := by
    simp only [map_mul, map_pow, expand_qEulerProduct 3 1 (by decide) one_ne_zero,
      expand_qEulerProduct 3 6 (by decide) (by decide)]
  have hmod32 : psModEq 32
      (oddPart (overpartitionPairEvenDistinctGF 3 6) * expand 3 (by decide) (𝔣 1 ^ 26 * 𝔣 6 ^ 9))
      (2 * 𝔣 2 ^ 3 * 𝔣 6 ^ 8 *
        ((U0 ^ 6 + 8 * X ^ 3 * U0 ^ 3 * W0 ^ 3) + X * (6 * U0 ^ 5 * W0) +
          X ^ 2 * (24 * U0 ^ 4 * W0 ^ 2))) := by
    rw [h36, hG36_cubed]
    have h1 := psModEq_intCast_mul 2 hexp_cube
    have h2 := psModEq_mul (psModEq_refl 32 (𝔣 2 ^ 3 * 𝔣 6 ^ 8)) h1
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h2 (psModEq_of_eq ?_)) <;>
      norm_num <;> ring
  -- Rewrite the RHS in 3-dissected form and extract `mod3Part 1`!
  have hB : psModEq 32
      (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 6)) * (𝔣 1 ^ 26 * 𝔣 6 ^ 9))
      (12 * 𝔣 2 ^ 8 * expand 2 two_ne_zero C1Series * u ^ 5 * w -
        144 * X * 𝔣 2 ^ 8 * 𝔣 6 ^ 3 * u ^ 4 * w ^ 2) := by
    have hLHS : mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 6) *
        expand 3 (by decide) (𝔣 1 ^ 26 * 𝔣 6 ^ 9)) =
        mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 6)) * (𝔣 1 ^ 26 * 𝔣 6 ^ 9) := by
      ext n
      rw [coeff_mod3Part, coeff_mul, coeff_mul]
      have hsupp : ∀ p ∈ Finset.antidiagonal (3 * n + 1),
          coeff p.1 (oddPart (overpartitionPairEvenDistinctGF 3 6)) *
            coeff p.2 (expand 3 (by decide) (𝔣 1 ^ 26 * 𝔣 6 ^ 9)) ≠ 0 →
          p ∈ (Finset.antidiagonal n).image (fun q => (3 * q.1 + 1, 3 * q.2)) := by
        intro p hp hne
        have h2 : coeff p.2 (expand 3 (by decide) (𝔣 1 ^ 26 * 𝔣 6 ^ 9)) ≠ 0 :=
          right_ne_zero_of_mul hne
        have hd : 3 ∣ p.2 := by
          by_contra hnd
          exact h2 (coeff_expand_of_not_dvd 3 (by decide) _ hnd)
        obtain ⟨b, hb⟩ := hd
        have hsum := Finset.mem_antidiagonal.mp hp
        refine Finset.mem_image.mpr ⟨(n - b, b), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
        ext <;> dsimp <;> omega
      rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal n).image
        (fun q : ℕ × ℕ => (3 * q.1 + 1, 3 * q.2))) (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          have := Finset.mem_antidiagonal.mp hq
          exact Finset.mem_antidiagonal.mpr (by omega)) (fun p hp hnot => by
            by_contra hne; exact hnot (hsupp p hp hne))]
      rw [Finset.sum_image (fun a _ b _ h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        ext <;> omega)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [coeff_mod3Part, coeff_expand_mul]
    rw [← hLHS]
    apply psModEq_mod3Part_1 (A := 2 * 𝔣 2 ^ 8 * expand 2 two_ne_zero C1Series *
        (u ^ 6 + 8 * X * u ^ 3 * w ^ 3) - 36 * X * 𝔣 2 ^ 8 * 𝔣 6 ^ 3 * u ^ 5 * w)
      (C := 48 * 𝔣 2 ^ 8 * expand 2 two_ne_zero C1Series * u ^ 4 * w ^ 2 -
        6 * 𝔣 2 ^ 8 * 𝔣 6 ^ 3 * (u ^ 6 + 8 * X * u ^ 3 * w ^ 3))
    refine psModEq_trans hmod32 (psModEq_of_eq ?_)
    rw [hf2_cube]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, expand_X, hu, hw,
      expand_qEulerProduct 3 2 (by decide) two_ne_zero,
      expand_qEulerProduct 3 6 (by decide) (by decide)]
    ring
  -- Simplify the RHS of `hB` mod 32!
  -- Term 1: `12 * f₂⁸ * C1(X²) * u⁵ * w = 12 * sigmaNo3Series * (f₁² f₂¹² f₃¹⁶ f₆)`
  -- Mod 8 (times 4 gives mod 32): `f₁²⁴ ≡ f₂¹² (mod 8)` and `f₃¹⁶ ≡ f₆⁸ (mod 8)`!
  -- So `12 * sigmaNo3Series * (f₁² f₂¹² f₃¹⁶ f₆) ≡ 12 * sigmaNo3Series * (f₁²⁶ f₆⁹) (mod 32)`!
  -- Term 2: `-144 * X * f₂⁸ f₆³ u⁴ w² ≡ 16 * X * f₁²⁶ f₆⁹ f₁₂³ (mod 32)`!
  have hRHS1 : psModEq 32
      (12 * 𝔣 2 ^ 8 * expand 2 two_ne_zero C1Series * u ^ 5 * w)
      (12 * sigmaNo3Series * (𝔣 1 ^ 26 * 𝔣 6 ^ 9)) := by
    have hrew : 12 * 𝔣 2 ^ 8 * expand 2 two_ne_zero C1Series * u ^ 5 * w =
        12 * sigmaNo3Series * (𝔣 1 ^ 2 * 𝔣 2 ^ 12 * 𝔣 3 ^ 16 * 𝔣 6) := by
      calc
        12 * 𝔣 2 ^ 8 * expand 2 two_ne_zero C1Series * u ^ 5 * w
          = 12 * (expand 2 two_ne_zero C1Series * (𝔣 2 * 𝔣 6 ^ 2)) *
              (𝔣 1 * 𝔣 2 ^ 12 * 𝔣 3 ^ 15 * 𝔣 6) := by dsimp [u, w]; ring
        _ = 12 * (sigmaNo3Series * (𝔣 1 * 𝔣 3)) * (𝔣 1 * 𝔣 2 ^ 12 * 𝔣 3 ^ 15 * 𝔣 6) := by
              rw [C1_expand2_mul_eq_sigmaNo3Series]
        _ = 12 * sigmaNo3Series * (𝔣 1 ^ 2 * 𝔣 2 ^ 12 * 𝔣 3 ^ 16 * 𝔣 6) := by ring
    rw [hrew]
    have hf1_24 : psModEq 8 (𝔣 2 ^ 12) (𝔣 1 ^ 24) := by
      have h := psModEq_pow (psModEq_symm (psModEq_qEuler_eight 1 le_rfl)) 3
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h (psModEq_of_eq ?_)) <;> ring
    have hf3_16 : psModEq 8 (𝔣 3 ^ 16) (𝔣 6 ^ 8) := by
      have h := psModEq_pow (psModEq_qEuler_eight 3 (by decide)) 2
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h (psModEq_of_eq ?_)) <;> ring
    have hprod8 : psModEq 8 (𝔣 1 ^ 2 * 𝔣 2 ^ 12 * 𝔣 3 ^ 16 * 𝔣 6) (𝔣 1 ^ 26 * 𝔣 6 ^ 9) := by
      have h := psModEq_mul (psModEq_mul (psModEq_refl 8 (𝔣 1 ^ 2)) hf1_24)
        (psModEq_mul hf3_16 (psModEq_refl 8 (𝔣 6)))
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h (psModEq_of_eq ?_)) <;> ring
    have hmul32 := psModEq_intCast_mul 4 (psModEq_mul (psModEq_refl 8 (3 * sigmaNo3Series)) hprod8)
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hmul32 (psModEq_of_eq ?_)) <;>
      norm_num <;> ring
  have hRHS2 : psModEq 32
      (-(144 * X * 𝔣 2 ^ 8 * 𝔣 6 ^ 3 * u ^ 4 * w ^ 2))
      (16 * X * 𝔣 12 ^ 3 * (𝔣 1 ^ 26 * 𝔣 6 ^ 9)) := by
    have h144 : (-144 : ℤ) ≡ 16 [ZMOD 32] := by decide
    have h1 : psModEq 2 (𝔣 2 ^ 12 * 𝔣 3 ^ 12) (𝔣 1 ^ 24 * 𝔣 12 ^ 3) := by
      have ha : psModEq 2 (𝔣 2 ^ 12) (𝔣 1 ^ 24) :=
        psModEq_of_dvd (by decide : (2 : ℤ) ∣ 8) (by
          have h := psModEq_pow (psModEq_symm (psModEq_qEuler_eight 1 le_rfl)) 3
          refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h (psModEq_of_eq ?_)) <;> ring)
      have hb : psModEq 2 (𝔣 3 ^ 12) (𝔣 12 ^ 3) := by
        have h36 := psModEq_pow (psModEq_qEuler_two 3 (by decide)) 6
        have h612 := psModEq_pow (psModEq_qEuler_two 6 (by decide)) 3
        refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h36
          (psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h612 (psModEq_of_eq ?_)))) <;> ring
      exact psModEq_mul ha hb
    have h2 : psModEq 32 (16 * (X * 𝔣 1 ^ 2 * 𝔣 6 ^ 9 * (𝔣 2 ^ 12 * 𝔣 3 ^ 12)))
        (16 * (X * 𝔣 1 ^ 2 * 𝔣 6 ^ 9 * (𝔣 1 ^ 24 * 𝔣 12 ^ 3))) := by
      have := psModEq_intCast_mul 16 (psModEq_mul (psModEq_refl 2 (X * 𝔣 1 ^ 2 * 𝔣 6 ^ 9)) h1)
      simpa [show (16 : ℤ) * 2 = 32 by norm_num] using this
    have hneg : psModEq 32 (-(144 * X * 𝔣 2 ^ 8 * 𝔣 6 ^ 3 * u ^ 4 * w ^ 2))
        (16 * (X * 𝔣 1 ^ 2 * 𝔣 6 ^ 9 * (𝔣 2 ^ 12 * 𝔣 3 ^ 12))) := by
      have hdiff : -(144 * X * 𝔣 2 ^ 8 * 𝔣 6 ^ 3 * u ^ 4 * w ^ 2) -
          16 * (X * 𝔣 1 ^ 2 * 𝔣 6 ^ 9 * (𝔣 2 ^ 12 * 𝔣 3 ^ 12)) =
          C 32 * (-5 * X * 𝔣 1 ^ 2 * 𝔣 2 ^ 12 * 𝔣 3 ^ 12 * 𝔣 6 ^ 9) := by
        dsimp [u, w]; rw [map_ofNat C 32]; ring
      intro n
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← map_sub, hdiff, coeff_C_mul]
      omega
    refine psModEq_trans hneg (psModEq_trans h2 (psModEq_of_eq ?_))
    ring
  have hB' : psModEq 32
      (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 6)) * (𝔣 1 ^ 26 * 𝔣 6 ^ 9))
      ((12 * sigmaNo3Series + 16 * (X * 𝔣 12 ^ 3)) * (𝔣 1 ^ 26 * 𝔣 6 ^ 9)) := by
    have hsum := psModEq_add hRHS1 hRHS2
    refine psModEq_trans hB
      (psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hsum (psModEq_of_eq ?_)))
      <;> ring
  have hU : IsUnit (𝔣 1 ^ 26 * 𝔣 6 ^ 9) :=
    ((isUnit_qEulerProduct le_rfl).pow 26).mul ((isUnit_qEulerProduct (by decide)).pow 9)
  have hfinal := psModEq_cancel_unit_right hU hB' k
  rw [coeff_mod3Part, coeff_oddPart, show 2 * (3 * k + 1) + 1 = 6 * k + 3 by ring] at hfinal
  rw [map_add, (map_ofNat C 12).symm, (map_ofNat C 16).symm,
    coeff_C_mul, coeff_C_mul, coeff_sigmaNo3Series] at hfinal
  exact hfinal

/-- Master 5: `bped_{3,6}(24s + 15) ≡ 2 * bped_{3,3}(12s + 7) (mod 16)`. -/
private lemma G36_24s15_eq_two_G33_12s7_mod16 (s : ℕ) :
    overpartitionPairEvenDistinct 3 6 (24 * s + 15) ≡
      2 * overpartitionPairEvenDistinct 3 3 (12 * s + 7) [ZMOD 16] := by
  set G33 := overpartitionPairEvenDistinctGF 3 3
  set O36 := oddPart (overpartitionPairEvenDistinctGF 3 6)
  -- From `G36_odd_cleared` and `G33_cleared`:
  -- `O36 * (f₁⁴ f₄²) = 2 * G33 * f₂⁶`!
  have hrel : O36 * (𝔣 1 ^ 4 * 𝔣 4 ^ 2) = 2 * G33 * 𝔣 2 ^ 6 := by
    have hU : IsUnit (𝔣 1 ^ 2 * 𝔣 3 ^ 2) :=
      ((isUnit_qEulerProduct le_rfl).pow 2).mul ((isUnit_qEulerProduct (by decide)).pow 2)
    apply hU.mul_right_cancel
    calc
      O36 * (𝔣 1 ^ 4 * 𝔣 4 ^ 2) * (𝔣 1 ^ 2 * 𝔣 3 ^ 2)
        = (O36 * (𝔣 1 ^ 6 * 𝔣 3 ^ 2)) * 𝔣 4 ^ 2 := by ring
      _ = (2 * 𝔣 2 ^ 6 * 𝔣 6 ^ 2) * 𝔣 4 ^ 2 := by rw [G36_odd_cleared]
      _ = 2 * (𝔣 4 ^ 2 * 𝔣 6 ^ 2) * 𝔣 2 ^ 6 := by ring
      _ = 2 * (G33 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2)) * 𝔣 2 ^ 6 := by rw [G33_cleared]
      _ = 2 * G33 * 𝔣 2 ^ 6 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2) := by ring
  have h4 := qEulerProduct_fourth_two_dissection
  have h4mod : psModEq 4 O36 (2 * G33) := by
    have hU : IsUnit (𝔣 1 ^ 4 * 𝔣 4 ^ 2) :=
      ((isUnit_qEulerProduct le_rfl).pow 4).mul ((isUnit_qEulerProduct (by decide)).pow 2)
    apply psModEq_cancel_unit_right hU
    rw [hrel]
    have ha : psModEq 2 (𝔣 2 ^ 6) (𝔣 1 ^ 4 * 𝔣 4 ^ 2) := by
      have h12 := psModEq_pow (psModEq_qEuler_two 1 le_rfl) 2
      have h24 := psModEq_pow (psModEq_qEuler_two 2 (by decide)) 2
      have hmul := psModEq_mul h12 (psModEq_symm h24)
      refine psModEq_trans (psModEq_of_eq ?_)
        (psModEq_trans (psModEq_symm hmul) (psModEq_of_eq ?_)) <;> ring
    have hb := psModEq_intCast_mul 2 (psModEq_mul (psModEq_refl 2 G33) ha)
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hb (psModEq_of_eq ?_)) <;>
      norm_num <;> ring
  have hf2_8 : psModEq 8 (𝔣 2 ^ 8) (𝔣 4 ^ 4) := psModEq_qEuler_eight 2 (by decide)
  have hf4_8 : psModEq 8 (𝔣 8 ^ 4) (𝔣 4 ^ 8) := psModEq_symm (psModEq_qEuler_eight 4 (by decide))
  have hprod8 : psModEq 8 (𝔣 2 ^ 8 * 𝔣 8 ^ 4) (𝔣 4 ^ 12) := by
    have h := psModEq_mul hf2_8 hf4_8
    refine psModEq_trans h (psModEq_of_eq ?_); ring
  have h1 : psModEq 16 (2 * G33 * (𝔣 2 ^ 8 * 𝔣 8 ^ 4)) (2 * G33 * 𝔣 4 ^ 12) := by
    have := psModEq_intCast_mul 2 (psModEq_mul (psModEq_refl 8 G33) hprod8)
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans this (psModEq_of_eq ?_)) <;>
      norm_num <;> ring
  have h2 : O36 * 𝔣 4 ^ 12 - 4 * X * O36 * 𝔣 2 ^ 4 * 𝔣 8 ^ 8 =
      2 * G33 * (𝔣 2 ^ 8 * 𝔣 8 ^ 4) := by
    calc
      O36 * 𝔣 4 ^ 12 - 4 * X * O36 * 𝔣 2 ^ 4 * 𝔣 8 ^ 8
        = O36 * (𝔣 4 ^ 12 - 4 * X * 𝔣 2 ^ 4 * 𝔣 8 ^ 8) := by ring
      _ = O36 * (𝔣 1 ^ 4 * 𝔣 2 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 ^ 4) := by rw [← h4]
      _ = (O36 * (𝔣 1 ^ 4 * 𝔣 4 ^ 2)) * (𝔣 2 ^ 2 * 𝔣 8 ^ 4) := by ring
      _ = (2 * G33 * 𝔣 2 ^ 6) * (𝔣 2 ^ 2 * 𝔣 8 ^ 4) := by rw [hrel]
      _ = 2 * G33 * (𝔣 2 ^ 8 * 𝔣 8 ^ 4) := by ring
  have hcorr : psModEq 16 (4 * X * O36 * 𝔣 2 ^ 4 * 𝔣 8 ^ 8)
      (8 * X * G33 * 𝔣 2 ^ 4 * 𝔣 8 ^ 8) := by
    have h := psModEq_intCast_mul 4
      (psModEq_mul (psModEq_refl 4 (X * 𝔣 2 ^ 4 * 𝔣 8 ^ 8)) h4mod)
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h (psModEq_of_eq ?_)) <;>
      norm_num <;> ring
  have hdiff : psModEq 16 ((O36 - 2 * G33) * 𝔣 4 ^ 12) (8 * X * G33 * 𝔣 2 ^ 4 * 𝔣 8 ^ 8) := by
    have h3 := psModEq_trans (psModEq_of_eq (by ring :
      (O36 - 2 * G33) * 𝔣 4 ^ 12 =
      (O36 * 𝔣 4 ^ 12 - 4 * X * O36 * 𝔣 2 ^ 4 * 𝔣 8 ^ 8) +
      4 * X * O36 * 𝔣 2 ^ 4 * 𝔣 8 ^ 8 - 2 * G33 * 𝔣 4 ^ 12))
      (psModEq_sub (psModEq_add (psModEq_trans (psModEq_of_eq h2) h1) hcorr)
        (psModEq_refl 16 _))
    refine psModEq_trans h3 (psModEq_of_eq ?_); ring
  have hmod2 : psModEq 2 (G33 * 𝔣 2 ^ 4 * 𝔣 8 ^ 8 * 𝔣 2) (𝔣 4 ^ 12 * (𝔣 32 * 𝔣 6)) := by
    have hU : IsUnit (𝔣 1 ^ 2 * 𝔣 3 ^ 2) :=
      ((isUnit_qEulerProduct le_rfl).pow 2).mul ((isUnit_qEulerProduct (by decide)).pow 2)
    apply psModEq_cancel_unit_right hU
    have hL : G33 * 𝔣 2 ^ 4 * 𝔣 8 ^ 8 * 𝔣 2 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2) =
        𝔣 2 ^ 5 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 8 ^ 8 := by
      calc
        _ = (G33 * (𝔣 1 ^ 2 * 𝔣 3 ^ 2)) * (𝔣 2 ^ 5 * 𝔣 8 ^ 8) := by ring
        _ = (𝔣 4 ^ 2 * 𝔣 6 ^ 2) * (𝔣 2 ^ 5 * 𝔣 8 ^ 8) := by rw [G33_cleared]
        _ = 𝔣 2 ^ 5 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 8 ^ 8 := by ring
    rw [hL]
    have h12 := psModEq_qEuler_two 1 le_rfl
    have h36 := psModEq_qEuler_two 3 (by decide)
    have h24 := psModEq_pow (psModEq_qEuler_two 2 (by decide)) 2
    have h48 := psModEq_pow (psModEq_qEuler_two 4 (by decide)) 8
    have h816 := psModEq_qEuler_two 8 (by decide)
    have h1632 := psModEq_qEuler_two 16 (by decide)
    have h4_32 : psModEq 2 (𝔣 4 ^ 8) (𝔣 32) := by
      have h1 := psModEq_pow (psModEq_qEuler_two 4 (by decide)) 4
      have h2 := psModEq_pow h816 2
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h1
        (psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h2
          (psModEq_trans (psModEq_of_eq ?_) h1632)))) <;> ring
    have hL2 : psModEq 2 (𝔣 2 ^ 5 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 8 ^ 8)
        (𝔣 2 * 𝔣 4 ^ 20 * 𝔣 6 ^ 2) := by
      have hmul := psModEq_mul (psModEq_mul (psModEq_refl 2 (𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2)) h24)
        (psModEq_symm h48)
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hmul (psModEq_of_eq ?_)) <;> ring
    have hR2 : psModEq 2 (𝔣 4 ^ 12 * (𝔣 32 * 𝔣 6) * (𝔣 1 ^ 2 * 𝔣 3 ^ 2))
        (𝔣 2 * 𝔣 4 ^ 20 * 𝔣 6 ^ 2) := by
      have hmul := psModEq_mul (psModEq_mul (psModEq_refl 2 (𝔣 4 ^ 12 * 𝔣 6)) (psModEq_symm h4_32))
        (psModEq_mul h12 h36)
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hmul (psModEq_of_eq ?_)) <;> ring
    exact psModEq_trans hL2 (psModEq_symm hR2)
  have hdiff2 : psModEq 16 ((O36 - 2 * G33) * 𝔣 2 * 𝔣 4 ^ 12)
      (8 * X * (𝔣 32 * 𝔣 6) * 𝔣 4 ^ 12) := by
    have hA := psModEq_mul hdiff (psModEq_refl 16 (𝔣 2))
    have hB := psModEq_intCast_mul 8 (psModEq_mul (psModEq_refl 2 X) hmod2)
    refine psModEq_trans (psModEq_of_eq ?_)
      (psModEq_trans hA (psModEq_trans (psModEq_of_eq ?_)
        (psModEq_trans hB (psModEq_of_eq ?_)))) <;> norm_num <;> ring
  have hU4 : IsUnit (𝔣 4 ^ 12) := (isUnit_qEulerProduct (by decide)).pow 12
  have hdiff3 := psModEq_cancel_unit_right hU4 hdiff2
  have hodd_diff : psModEq 16 (oddPart (O36 - 2 * G33) * 𝔣 1) (8 * (𝔣 16 * 𝔣 3)) := by
    have hL : oddPart ((O36 - 2 * G33) * 𝔣 2) = oddPart (O36 - 2 * G33) * 𝔣 1 := by
      rw [show 𝔣 2 = expand 2 two_ne_zero (𝔣 1) from
        (expand_qEulerProduct 2 1 two_ne_zero one_ne_zero).symm]
      exact oddPart_mul_expand2 _ _
    rw [← hL]
    apply psModEq_oddPart_of_decomp (A := 0)
    refine psModEq_trans hdiff3 (psModEq_of_eq ?_)
    simp only [map_zero, zero_add, map_mul, map_ofNat,
      expand_qEulerProduct 2 16 two_ne_zero (by decide),
      expand_qEulerProduct 2 3 two_ne_zero (by decide)]
    ring
  have hD8 : psModEq 8 (oddPart (O36 - 2 * G33)) 0 := by
    apply psModEq_cancel_unit_right (isUnit_qEulerProduct le_rfl)
    rw [zero_mul]
    refine psModEq_trans (psModEq_of_dvd (by decide : (8 : ℤ) ∣ 16) hodd_diff) ?_
    exact psModEq_of_const_mul_zero 8 8 dvd_rfl (𝔣 16 * 𝔣 3)
  set D := oddPart (O36 - 2 * G33)
  have hD_f2 : psModEq 16 (D * 𝔣 2) (8 * (𝔣 16 * 𝔣 1 * 𝔣 3)) := by
    have h1 := psModEq_mul hodd_diff (psModEq_refl 16 (𝔣 1))
    have h2 : psModEq 16 (D * 𝔣 1 ^ 2) (D * 𝔣 2) := by
      intro n
      have hdiff_2 : psModEq 2 (𝔣 1 ^ 2 - 𝔣 2) 0 := by
        intro m; simpa [map_sub] using (psModEq_qEuler_two 1 le_rfl m).sub_right (coeff m (𝔣 2))
      have hprod : coeff n (D * (𝔣 1 ^ 2 - 𝔣 2)) ≡ 0 [ZMOD 16] := by
        rw [coeff_mul]
        refine Int.ModEq.trans (int_modEq_sum fun p _ => ?_)
          (by rw [Finset.sum_const_zero])
        have ha : (8 : ℤ) ∣ coeff p.1 D := Int.modEq_zero_iff_dvd.mp (hD8 p.1)
        have hb : (2 : ℤ) ∣ coeff p.2 (𝔣 1 ^ 2 - 𝔣 2) := Int.modEq_zero_iff_dvd.mp (hdiff_2 p.2)
        exact Int.modEq_zero_iff_dvd.mpr (by
          obtain ⟨a, ha⟩ := ha; obtain ⟨b, hb⟩ := hb; exact ⟨a * b, by rw [ha, hb]; ring⟩)
      rw [mul_sub, map_sub] at hprod
      exact Int.modEq_iff_dvd.mpr (by
        have := Int.modEq_zero_iff_dvd.mp hprod
        obtain ⟨c, hc⟩ := this; exact ⟨-c, by linarith⟩)
    refine psModEq_trans (psModEq_symm h2)
      (psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h1 (psModEq_of_eq ?_))) <;> ring
  set M0 := 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 8 ^ 2 * 𝔣 12 ^ 2 * 𝔣 24 ^ 2
  have hM0_exp : M0 =
      expand 2 two_ne_zero (𝔣 1 * 𝔣 2 ^ 2 * 𝔣 3 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 12 ^ 2) := by
    simp only [M0, map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero (by decide),
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_qEulerProduct 2 6 two_ne_zero (by decide),
      expand_qEulerProduct 2 12 two_ne_zero (by decide)]
  have hDM : psModEq 16 (D * 𝔣 2 * M0)
      (8 * 𝔣 16 * (𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 - X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4)) := by
    have h1 := psModEq_mul hD_f2 (psModEq_refl 16 M0)
    refine psModEq_trans h1 (psModEq_of_eq ?_)
    have hf13 := f1_mul_f3_two_dissection
    calc
      8 * (𝔣 16 * 𝔣 1 * 𝔣 3) * M0
        = 8 * 𝔣 16 * (𝔣 1 * 𝔣 3 * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 8 ^ 2 * 𝔣 12 ^ 2 * 𝔣 24 ^ 2) := by
            dsimp [M0]; ring
      _ = 8 * 𝔣 16 * (𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 - X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) := by
            rw [hf13]
  set M1 := 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 12 ^ 2
  have hoddD : psModEq 16 (oddPart D * M1) (8 * 𝔣 8 * 𝔣 2 ^ 6 * 𝔣 3 ^ 2 * 𝔣 12 ^ 4) := by
    have hL : oddPart (D * 𝔣 2 * M0) = oddPart D * M1 := by
      have hf2 : 𝔣 2 * M0 = expand 2 two_ne_zero M1 := by
        simp only [M0, M1, map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
          expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
          expand_qEulerProduct 2 3 two_ne_zero (by decide),
          expand_qEulerProduct 2 4 two_ne_zero (by decide),
          expand_qEulerProduct 2 6 two_ne_zero (by decide),
          expand_qEulerProduct 2 12 two_ne_zero (by decide)]
        ring
      rw [mul_assoc, hf2]
      exact oddPart_mul_expand2 D M1
    rw [← hL]
    apply psModEq_oddPart_of_decomp (A := 8 * 𝔣 8 * 𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 ^ 6)
    refine psModEq_trans hDM ?_
    have hneg : psModEq 16 (-(8 * 𝔣 16 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4))
        (8 * 𝔣 16 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) := by
      have hdiff_16 : -(8 * 𝔣 16 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) -
          8 * 𝔣 16 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4 =
          C 16 * (-𝔣 16 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) := by
        rw [map_ofNat C 16]; ring
      intro n
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← map_sub, hdiff_16, coeff_C_mul]
      omega
    refine psModEq_trans (psModEq_of_eq (by ring :
      8 * 𝔣 16 * (𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 - X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) =
      8 * 𝔣 16 * 𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 + (-(8 * 𝔣 16 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4))))
      (psModEq_trans (psModEq_add (psModEq_refl 16 _) hneg) (psModEq_of_eq ?_))
    simp only [map_mul, map_pow, map_ofNat,
      expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero (by decide),
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_qEulerProduct 2 6 two_ne_zero (by decide),
      expand_qEulerProduct 2 8 two_ne_zero (by decide),
      expand_qEulerProduct 2 12 two_ne_zero (by decide)]
    ring
  have hRHS_M1 : psModEq 2 (𝔣 8 * 𝔣 2 ^ 6 * 𝔣 3 ^ 2 * 𝔣 12 ^ 4)
      ((𝔣 2 ^ 3 * 𝔣 3 * 𝔣 12) * M1) := by
    have h12 := psModEq_qEuler_two 1 le_rfl
    have h48 := psModEq_qEuler_two 4 (by decide)
    have h612 := psModEq_qEuler_two 6 (by decide)
    have hmul := psModEq_mul (psModEq_mul (psModEq_refl 2 (𝔣 2 ^ 5 * 𝔣 3 ^ 2 * 𝔣 12 ^ 3))
      (psModEq_symm h12)) (psModEq_mul (psModEq_symm h48) (psModEq_symm h612))
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hmul (psModEq_of_eq ?_)) <;>
      (dsimp [M1]; ring)
  have hoddD_clean : psModEq 16 (oddPart D) (8 * (𝔣 2 ^ 3 * 𝔣 3 * 𝔣 12)) := by
    have hUM1 : IsUnit M1 :=
      ((((((isUnit_qEulerProduct le_rfl).pow 2).mul ((isUnit_qEulerProduct (by decide)).pow 2)).mul
        (isUnit_qEulerProduct (by decide))).mul ((isUnit_qEulerProduct (by decide)).pow 2)).mul
        ((isUnit_qEulerProduct (by decide)).pow 2)).mul
        ((isUnit_qEulerProduct (by decide)).pow 2)
    apply psModEq_cancel_unit_right hUM1
    have h16 := psModEq_intCast_mul 8 hRHS_M1
    refine psModEq_trans hoddD (psModEq_trans (psModEq_of_eq ?_)
      (psModEq_trans h16 (psModEq_of_eq ?_))) <;> norm_num <;> ring
  have hcoeff_s := hoddD_clean (3 * s + 1)
  have hzero : coeff (3 * s + 1) (𝔣 2 ^ 3 * 𝔣 3 * 𝔣 12) = 0 := by
    have hf2_cube : 𝔣 2 ^ 3 = expand 3 (by decide) (expand 2 two_ne_zero C1Series) -
        3 * X ^ 2 * 𝔣 18 ^ 3 := by
      have h := congrArg (expand 2 two_ne_zero) f1_cube_three_dissection
      simp only [map_sub, map_mul, map_pow, map_ofNat, expand_X,
        expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
        expand_qEulerProduct 2 9 two_ne_zero (by decide)] at h
      have hexp_comm : expand 2 two_ne_zero (expand 3 (by decide) C1Series) =
          expand 3 (by decide) (expand 2 two_ne_zero C1Series) := by
        ext n
        by_cases h6 : 6 ∣ n
        · obtain ⟨r, rfl⟩ := h6
          rw [show 6 * r = 2 * (3 * r) by ring, coeff_expand_mul, coeff_expand_mul,
            show 2 * (3 * r) = 3 * (2 * r) by ring, coeff_expand_mul, coeff_expand_mul]
        · have hL : coeff n (expand 2 two_ne_zero (expand 3 (by decide) C1Series)) = 0 := by
            by_cases h2 : 2 ∣ n
            · obtain ⟨q, rfl⟩ := h2
              rw [coeff_expand_mul]
              exact coeff_expand_of_not_dvd 3 (by decide) _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
            · exact coeff_expand_of_not_dvd 2 two_ne_zero _ h2
          have hR : coeff n (expand 3 (by decide) (expand 2 two_ne_zero C1Series)) = 0 := by
            by_cases h3 : 3 ∣ n
            · obtain ⟨q, rfl⟩ := h3
              rw [coeff_expand_mul]
              exact coeff_expand_of_not_dvd 2 two_ne_zero _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
            · exact coeff_expand_of_not_dvd 3 (by decide) _ h3
          rw [hL, hR]
      rwa [hexp_comm] at h
    have hdecomp : 𝔣 2 ^ 3 * 𝔣 3 * 𝔣 12 =
        expand 3 (by decide) (expand 2 two_ne_zero C1Series * 𝔣 1 * 𝔣 4) +
        X * expand 3 (by decide) 0 +
        X ^ 2 * expand 3 (by decide) (-3 * 𝔣 6 ^ 3 * 𝔣 1 * 𝔣 4) := by
      rw [hf2_cube]
      simp only [map_zero, mul_zero, add_zero, map_mul, map_pow, map_neg, map_ofNat,
        expand_qEulerProduct 3 1 (by decide) one_ne_zero,
        expand_qEulerProduct 3 4 (by decide) (by decide),
        expand_qEulerProduct 3 6 (by decide) (by decide)]
      ring
    have h1 := psModEq_mod3Part_1 (M := 0) (psModEq_of_eq hdecomp) s
    rw [coeff_mod3Part, map_zero] at h1
    exact Int.modEq_zero_iff.mp h1
  rw [(map_ofNat C 8).symm, coeff_C_mul, hzero, mul_zero] at hcoeff_s
  rw [show D = oddPart (O36 - 2 * G33) from rfl, coeff_oddPart, coeff_oddPart, map_sub,
    show O36 = oddPart (overpartitionPairEvenDistinctGF 3 6) from rfl,
    show G33 = overpartitionPairEvenDistinctGF 3 3 from rfl, coeff_oddPart,
    (map_ofNat C 2).symm, coeff_C_mul] at hcoeff_s
  have hidx1 : 2 * (2 * (2 * (3 * s + 1) + 1) + 1) + 1 = 24 * s + 15 := by ring
  have hidx2 : 2 * (2 * (3 * s + 1) + 1) + 1 = 12 * s + 7 := by ring
  rw [hidx1, hidx2] at hcoeff_s
  change coeff (24 * s + 15) (overpartitionPairEvenDistinctGF 3 6) ≡
    2 * coeff (12 * s + 7) (overpartitionPairEvenDistinctGF 3 3) [ZMOD 16]
  rw [Int.modEq_iff_dvd]
  obtain ⟨c, hc⟩ := Int.modEq_zero_iff_dvd.mp hcoeff_s
  exact ⟨-c, by linarith⟩

/-- Master 6a: `bped_{3,3}(6k + 1) ≡ coeff k (2 * f₁² * f₂² + 8 * X * f₁³ * f₃ * f₂₄) (mod 16)`. -/
private lemma G33_6k1_mod16 :
    psModEq 16 (mod3Part 0 (oddPart (overpartitionPairEvenDistinctGF 3 3)))
      (2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 + 8 * X * 𝔣 1 ^ 3 * 𝔣 3 * 𝔣 24) := by
  have hodd := G33_odd_mod16
  have hphi := qEulerProduct_sq_div_three_dissection
  have hf2_cube : 𝔣 2 ^ 3 = expand 3 (by decide) (expand 2 two_ne_zero C1Series) -
      3 * X ^ 2 * 𝔣 18 ^ 3 := by
    have h := congrArg (expand 2 two_ne_zero) f1_cube_three_dissection
    simp only [map_sub, map_mul, map_pow, map_ofNat, expand_X,
      expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 9 two_ne_zero (by decide)] at h
    have hexp_comm : expand 2 two_ne_zero (expand 3 (by decide) C1Series) =
        expand 3 (by decide) (expand 2 two_ne_zero C1Series) := by
      ext n
      by_cases h6 : 6 ∣ n
      · obtain ⟨r, rfl⟩ := h6
        rw [show 6 * r = 2 * (3 * r) by ring, coeff_expand_mul, coeff_expand_mul,
          show 2 * (3 * r) = 3 * (2 * r) by ring, coeff_expand_mul, coeff_expand_mul]
      · have hL : coeff n (expand 2 two_ne_zero (expand 3 (by decide) C1Series)) = 0 := by
          by_cases h2 : 2 ∣ n
          · obtain ⟨q, rfl⟩ := h2
            rw [coeff_expand_mul]
            exact coeff_expand_of_not_dvd 3 (by decide) _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
          · exact coeff_expand_of_not_dvd 2 two_ne_zero _ h2
        have hR : coeff n (expand 3 (by decide) (expand 2 two_ne_zero C1Series)) = 0 := by
          by_cases h3 : 3 ∣ n
          · obtain ⟨q, rfl⟩ := h3
            rw [coeff_expand_mul]
            exact coeff_expand_of_not_dvd 2 two_ne_zero _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
          · exact coeff_expand_of_not_dvd 3 (by decide) _ h3
        rw [hL, hR]
    rwa [hexp_comm] at h
  -- Multiply `hodd` by `f₆ f₉ f₁₈ = expand 3 (f₂ f₃ f₆)` and extract `mod3Part 0`!
  have h1 : psModEq 16
      (oddPart (overpartitionPairEvenDistinctGF 3 3) * expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6))
      (expand 3 (by decide) (2 * 𝔣 1 ^ 4 * 𝔣 2 * 𝔣 3 ^ 3 * expand 2 two_ne_zero C1Series +
          12 * X * 𝔣 1 ^ 5 * 𝔣 6 ^ 6) +
        X * expand 3 (by decide) (-4 * 𝔣 1 ^ 5 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series) +
        X ^ 2 * expand 3 (by decide) (-6 * 𝔣 1 ^ 4 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3)) := by
    have hmul := psModEq_mul hodd (psModEq_refl 16 (𝔣 6 * 𝔣 9 * 𝔣 18))
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hmul (psModEq_of_eq ?_))
    · simp only [map_mul, expand_qEulerProduct 3 2 (by decide) two_ne_zero,
        expand_qEulerProduct 3 3 (by decide) (by decide),
        expand_qEulerProduct 3 6 (by decide) (by decide)]
    · calc
        2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 * (𝔣 6 * 𝔣 9 * 𝔣 18)
          = 2 * (𝔣 1 ^ 2 * 𝔣 6 * 𝔣 9 * 𝔣 18) * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 := by ring
        _ = 2 * (𝔣 2 * 𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 2 * 𝔣 3 * 𝔣 18 ^ 3) * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 := by
              rw [hphi]
        _ = 2 * (𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 3 * 𝔣 18 ^ 3) * 𝔣 2 ^ 3 * 𝔣 3 ^ 4 := by ring
        _ = 2 * (𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 3 * 𝔣 18 ^ 3) *
              (expand 3 (by decide) (expand 2 two_ne_zero C1Series) - 3 * X ^ 2 * 𝔣 18 ^ 3) *
              𝔣 3 ^ 4 := by rw [hf2_cube]
        _ = _ := by
              simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, expand_X,
                expand_qEulerProduct 3 1 (by decide) one_ne_zero,
                expand_qEulerProduct 3 2 (by decide) two_ne_zero,
                expand_qEulerProduct 3 3 (by decide) (by decide),
                expand_qEulerProduct 3 6 (by decide) (by decide)]
              ring
  have hmod0 : psModEq 16
      (mod3Part 0 (oddPart (overpartitionPairEvenDistinctGF 3 3)) * (𝔣 2 * 𝔣 3 * 𝔣 6))
      (2 * 𝔣 1 ^ 4 * 𝔣 2 * 𝔣 3 ^ 3 * expand 2 two_ne_zero C1Series +
        12 * X * 𝔣 1 ^ 5 * 𝔣 6 ^ 6) := by
    have hL : mod3Part 0 (oddPart (overpartitionPairEvenDistinctGF 3 3) *
        expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) =
        mod3Part 0 (oddPart (overpartitionPairEvenDistinctGF 3 3)) * (𝔣 2 * 𝔣 3 * 𝔣 6) := by
      ext n
      rw [coeff_mod3Part, Nat.add_zero, coeff_mul, coeff_mul]
      have hsupp : ∀ p ∈ Finset.antidiagonal (3 * n),
          coeff p.1 (oddPart (overpartitionPairEvenDistinctGF 3 3)) *
            coeff p.2 (expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) ≠ 0 →
          p ∈ (Finset.antidiagonal n).image (fun q => (3 * q.1, 3 * q.2)) := by
        intro p hp hne
        have h2 : coeff p.2 (expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) ≠ 0 :=
          right_ne_zero_of_mul hne
        have hd : 3 ∣ p.2 := by
          by_contra hnd; exact h2 (coeff_expand_of_not_dvd 3 (by decide) _ hnd)
        obtain ⟨b, hb⟩ := hd
        have hsum := Finset.mem_antidiagonal.mp hp
        refine Finset.mem_image.mpr ⟨(n - b, b), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
        ext <;> dsimp <;> omega
      rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal n).image
        (fun q : ℕ × ℕ => (3 * q.1, 3 * q.2))) (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          have := Finset.mem_antidiagonal.mp hq
          exact Finset.mem_antidiagonal.mpr (by omega)) (fun p hp hnot => by
            by_contra hne; exact hnot (hsupp p hp hne))]
      rw [Finset.sum_image (fun a _ b _ h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        ext <;> omega)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [coeff_mod3Part, Nat.add_zero, coeff_expand_mul]
    rw [← hL]
    exact psModEq_mod3Part_0 h1
  -- Multiply by `f₁² f₃³ f₆³` and substitute `C1_expand2_cleared`!
  have hU : IsUnit (𝔣 1 ^ 2 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 6 ^ 4) :=
    ((((isUnit_qEulerProduct le_rfl).pow 2).mul (isUnit_qEulerProduct (by decide))).mul
      ((isUnit_qEulerProduct (by decide)).pow 4)).mul ((isUnit_qEulerProduct (by decide)).pow 4)
  apply psModEq_cancel_unit_right hU
  have hstep1 := psModEq_mul hmod0 (psModEq_refl 16 (𝔣 1 ^ 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3))
  have hrew : (2 * 𝔣 1 ^ 4 * 𝔣 2 * 𝔣 3 ^ 3 * expand 2 two_ne_zero C1Series +
        12 * X * 𝔣 1 ^ 5 * 𝔣 6 ^ 6) * (𝔣 1 ^ 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3) =
      2 * 𝔣 1 ^ 4 * 𝔣 2 ^ 3 * 𝔣 3 ^ 12 + 8 * X * 𝔣 1 ^ 7 * 𝔣 3 ^ 3 * 𝔣 6 ^ 9 := by
    calc
      _ = 2 * 𝔣 1 ^ 4 * 𝔣 3 ^ 3 *
            (expand 2 two_ne_zero C1Series * (𝔣 1 ^ 2 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3)) +
            12 * X * 𝔣 1 ^ 7 * 𝔣 3 ^ 3 * 𝔣 6 ^ 9 := by ring
      _ = 2 * 𝔣 1 ^ 4 * 𝔣 3 ^ 3 * (𝔣 2 ^ 3 * 𝔣 3 ^ 9 - 2 * X * 𝔣 1 ^ 3 * 𝔣 6 ^ 9) +
            12 * X * 𝔣 1 ^ 7 * 𝔣 3 ^ 3 * 𝔣 6 ^ 9 := by rw [C1_expand2_cleared]
      _ = 2 * 𝔣 1 ^ 4 * 𝔣 2 ^ 3 * 𝔣 3 ^ 12 + 8 * X * 𝔣 1 ^ 7 * 𝔣 3 ^ 3 * 𝔣 6 ^ 9 := by ring
  -- Now mod 16:
  -- Term 1: `2 * f₁⁴ f₂³ f₃¹² ≡ 2 * f₁⁴ f₂³ f₃⁴ f₆⁴ (mod 16)` since `f₃⁸ ≡ f₆⁴ (mod 8)`!
  -- Term 2: `8 X f₁⁷ f₃³ f₆⁹ ≡ 8 X f₁⁵ f₂ f₃⁵ f₆⁴ f₂₄ (mod 16)` since mod 2 `f₁² ≡ f₂`!
  have hT1 : psModEq 16 (2 * 𝔣 1 ^ 4 * 𝔣 2 ^ 3 * 𝔣 3 ^ 12)
      (2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * (𝔣 1 ^ 2 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 6 ^ 4)) := by
    have h := psModEq_intCast_mul 2
      (psModEq_mul (psModEq_refl 8 (𝔣 1 ^ 4 * 𝔣 2 ^ 3 * 𝔣 3 ^ 4))
        (psModEq_qEuler_eight 3 (by decide)))
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h (psModEq_of_eq ?_)) <;>
      norm_num <;> ring
  have hT2 : psModEq 16 (8 * X * 𝔣 1 ^ 7 * 𝔣 3 ^ 3 * 𝔣 6 ^ 9)
      (8 * X * 𝔣 1 ^ 3 * 𝔣 3 * 𝔣 24 * (𝔣 1 ^ 2 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 6 ^ 4)) := by
    have h12 := psModEq_qEuler_two 1 le_rfl
    have h36 := psModEq_qEuler_two 3 (by decide)
    have h612 := psModEq_pow (psModEq_qEuler_two 6 (by decide)) 2
    have h1224 := psModEq_qEuler_two 12 (by decide)
    have h6_24 : psModEq 2 (𝔣 6 ^ 4) (𝔣 24) :=
      psModEq_trans (psModEq_of_eq (by ring)) (psModEq_trans h612 h1224)
    have hmod2 : psModEq 2 (𝔣 1 ^ 7 * 𝔣 3 ^ 3 * 𝔣 6 ^ 9)
        (𝔣 1 ^ 5 * 𝔣 2 * 𝔣 3 ^ 5 * 𝔣 6 ^ 4 * 𝔣 24) := by
      have hm := psModEq_mul (psModEq_mul (psModEq_refl 2 (𝔣 1 ^ 5 * 𝔣 3 ^ 3 * 𝔣 6 ^ 4)) h12)
        (psModEq_mul (psModEq_symm h36) h6_24)
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hm (psModEq_of_eq ?_)) <;> ring
    have h := psModEq_intCast_mul 8 (psModEq_mul (psModEq_refl 2 X) hmod2)
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h (psModEq_of_eq ?_)) <;>
      norm_num <;> ring
  refine psModEq_trans (psModEq_of_eq ?_)
    (psModEq_trans hstep1 (psModEq_trans (psModEq_of_eq hrew)
      (psModEq_trans (psModEq_add hT1 hT2) (psModEq_of_eq ?_)))) <;> ring

/-- Master 6b: `bped_{3,3}(18m + 13) ≡ coeff m (10 * f₃² * f₆² + 8 * f₁ * f₃³ * f₈) (mod 16)`. -/
private lemma G33_18m13_mod16 :
    psModEq 16 (mod3Part 2 (mod3Part 0 (oddPart (overpartitionPairEvenDistinctGF 3 3))))
      (10 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 + 8 * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) := by
  have h6k1 := G33_6k1_mod16
  have hphi := qEulerProduct_sq_div_three_dissection
  have hf2_cube : 𝔣 2 ^ 3 = expand 3 (by decide) (expand 2 two_ne_zero C1Series) -
      3 * X ^ 2 * 𝔣 18 ^ 3 := by
    have h := congrArg (expand 2 two_ne_zero) f1_cube_three_dissection
    simp only [map_sub, map_mul, map_pow, map_ofNat, expand_X,
      expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 9 two_ne_zero (by decide)] at h
    have hexp_comm : expand 2 two_ne_zero (expand 3 (by decide) C1Series) =
        expand 3 (by decide) (expand 2 two_ne_zero C1Series) := by
      ext n
      by_cases h6 : 6 ∣ n
      · obtain ⟨r, rfl⟩ := h6
        rw [show 6 * r = 2 * (3 * r) by ring, coeff_expand_mul, coeff_expand_mul,
          show 2 * (3 * r) = 3 * (2 * r) by ring, coeff_expand_mul, coeff_expand_mul]
      · have hL : coeff n (expand 2 two_ne_zero (expand 3 (by decide) C1Series)) = 0 := by
          by_cases h2 : 2 ∣ n
          · obtain ⟨q, rfl⟩ := h2
            rw [coeff_expand_mul]
            exact coeff_expand_of_not_dvd 3 (by decide) _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
          · exact coeff_expand_of_not_dvd 2 two_ne_zero _ h2
        have hR : coeff n (expand 3 (by decide) (expand 2 two_ne_zero C1Series)) = 0 := by
          by_cases h3 : 3 ∣ n
          · obtain ⟨q, rfl⟩ := h3
            rw [coeff_expand_mul]
            exact coeff_expand_of_not_dvd 2 two_ne_zero _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
          · exact coeff_expand_of_not_dvd 3 (by decide) _ h3
        rw [hL, hR]
    rwa [hexp_comm] at h
  -- Multiply `h6k1` by `f₆ f₉ f₁₈ = expand 3 (f₂ f₃ f₆)` and extract `mod3Part 2`!
  have hdecomp : psModEq 16
      ((2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 + 8 * X * 𝔣 1 ^ 3 * 𝔣 3 * 𝔣 24) *
        expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6))
      (expand 3 (by decide) (2 * 𝔣 2 * 𝔣 3 ^ 3 * expand 2 two_ne_zero C1Series +
          12 * X * 𝔣 1 * 𝔣 6 ^ 6) +
        X * expand 3 (by decide) (-4 * 𝔣 1 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series +
          8 * 𝔣 1 * 𝔣 2 * 𝔣 3 * 𝔣 6 * 𝔣 8 * C1Series) +
        X ^ 2 * expand 3 (by decide) (10 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3 +
          8 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 6 * 𝔣 8)) := by
    have h1 : 2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * (𝔣 6 * 𝔣 9 * 𝔣 18) =
        expand 3 (by decide) (2 * 𝔣 2 * 𝔣 3 ^ 3 * expand 2 two_ne_zero C1Series +
          12 * X * 𝔣 1 * 𝔣 6 ^ 6) +
        X * expand 3 (by decide) (-4 * 𝔣 1 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series) +
        X ^ 2 * expand 3 (by decide) (-6 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3) := by
      calc
        2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * (𝔣 6 * 𝔣 9 * 𝔣 18)
          = 2 * (𝔣 1 ^ 2 * 𝔣 6 * 𝔣 9 * 𝔣 18) * 𝔣 2 ^ 2 := by ring
        _ = 2 * (𝔣 2 * 𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 2 * 𝔣 3 * 𝔣 18 ^ 3) * 𝔣 2 ^ 2 := by rw [hphi]
        _ = 2 * (𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 3 * 𝔣 18 ^ 3) * 𝔣 2 ^ 3 := by ring
        _ = 2 * (𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 3 * 𝔣 18 ^ 3) *
              (expand 3 (by decide) (expand 2 two_ne_zero C1Series) - 3 * X ^ 2 * 𝔣 18 ^ 3) := by
              rw [hf2_cube]
        _ = _ := by
              simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, expand_X,
                expand_qEulerProduct 3 1 (by decide) one_ne_zero,
                expand_qEulerProduct 3 2 (by decide) two_ne_zero,
                expand_qEulerProduct 3 3 (by decide) (by decide),
                expand_qEulerProduct 3 6 (by decide) (by decide)]
              ring
    have h2 : 8 * X * 𝔣 1 ^ 3 * 𝔣 3 * 𝔣 24 * (𝔣 6 * 𝔣 9 * 𝔣 18) =
        X * expand 3 (by decide) (8 * 𝔣 1 * 𝔣 2 * 𝔣 3 * 𝔣 6 * 𝔣 8 * C1Series) +
        X ^ 2 * expand 3 (by decide) (-24 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 6 * 𝔣 8) := by
      rw [f1_cube_three_dissection]
      simp only [map_mul, map_pow, map_neg, map_ofNat,
        expand_qEulerProduct 3 1 (by decide) one_ne_zero,
        expand_qEulerProduct 3 2 (by decide) two_ne_zero,
        expand_qEulerProduct 3 3 (by decide) (by decide),
        expand_qEulerProduct 3 6 (by decide) (by decide),
        expand_qEulerProduct 3 8 (by decide) (by decide)]
      ring
    have hexp_eq : expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6) = 𝔣 6 * 𝔣 9 * 𝔣 18 := by
      simp only [map_mul, expand_qEulerProduct 3 2 (by decide) two_ne_zero,
        expand_qEulerProduct 3 3 (by decide) (by decide),
        expand_qEulerProduct 3 6 (by decide) (by decide)]
    rw [hexp_eq, add_mul, h1, h2]
    have h6_10 : psModEq 16 (-6 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3) (10 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3) := by
      have hd : -6 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3 - 10 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3 =
          C 16 * (-(𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3)) := by
        rw [map_ofNat C 16]; ring
      intro n
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← map_sub, hd, coeff_C_mul]; omega
    have h24_8 : psModEq 16 (-24 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 6 * 𝔣 8)
        (8 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 6 * 𝔣 8) := by
      have hd : -24 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 6 * 𝔣 8 - 8 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 6 * 𝔣 8 =
          C 16 * (-2 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 6 * 𝔣 8) := by
        rw [map_ofNat C 16]; ring
      intro n
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← map_sub, hd, coeff_C_mul]; omega
    have hC := psModEq_expand 3 (by decide) (psModEq_add h6_10 h24_8)
    have hX2 := psModEq_mul (psModEq_refl 16 (X ^ 2)) hC
    set P01 := expand 3 (by decide)
      (2 * 𝔣 2 * 𝔣 3 ^ 3 * expand 2 two_ne_zero C1Series + 12 * X * 𝔣 1 * 𝔣 6 ^ 6) +
      X * expand 3 (by decide)
        (-4 * 𝔣 1 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series +
          8 * 𝔣 1 * 𝔣 2 * 𝔣 3 * 𝔣 6 * 𝔣 8 * C1Series)
    refine psModEq_trans (psModEq_of_eq (by dsimp [P01]; simp only [map_add]; ring))
      (psModEq_trans (psModEq_add (psModEq_refl 16 P01) hX2)
        (psModEq_of_eq (by dsimp [P01])))
  have hmod2_eq : psModEq 16
      (mod3Part 2 (mod3Part 0 (oddPart (overpartitionPairEvenDistinctGF 3 3))) *
        (𝔣 2 * 𝔣 3 * 𝔣 6))
      ((10 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 + 8 * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) * (𝔣 2 * 𝔣 3 * 𝔣 6)) := by
    have hL : mod3Part 2 (mod3Part 0 (oddPart (overpartitionPairEvenDistinctGF 3 3)) *
        expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) =
        mod3Part 2 (mod3Part 0 (oddPart (overpartitionPairEvenDistinctGF 3 3))) *
          (𝔣 2 * 𝔣 3 * 𝔣 6) := by
      ext n
      rw [coeff_mod3Part, coeff_mul, coeff_mul]
      have hsupp : ∀ p ∈ Finset.antidiagonal (3 * n + 2),
          coeff p.1 (mod3Part 0 (oddPart (overpartitionPairEvenDistinctGF 3 3))) *
            coeff p.2 (expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) ≠ 0 →
          p ∈ (Finset.antidiagonal n).image (fun q => (3 * q.1 + 2, 3 * q.2)) := by
        intro p hp hne
        have h2 : coeff p.2 (expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) ≠ 0 :=
          right_ne_zero_of_mul hne
        have hd : 3 ∣ p.2 := by
          by_contra hnd; exact h2 (coeff_expand_of_not_dvd 3 (by decide) _ hnd)
        obtain ⟨b, hb⟩ := hd
        have hsum := Finset.mem_antidiagonal.mp hp
        refine Finset.mem_image.mpr ⟨(n - b, b), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
        ext <;> dsimp <;> omega
      rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal n).image
        (fun q : ℕ × ℕ => (3 * q.1 + 2, 3 * q.2))) (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          have := Finset.mem_antidiagonal.mp hq
          exact Finset.mem_antidiagonal.mpr (by omega)) (fun p hp hnot => by
            by_contra hne; exact hnot (hsupp p hp hne))]
      rw [Finset.sum_image (fun a _ b _ h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        ext <;> omega)]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only
      rw [coeff_mod3Part, coeff_mod3Part, coeff_mod3Part, coeff_expand_mul]
    rw [← hL]
    have hstep := psModEq_mod3Part_2
      (psModEq_trans (psModEq_mul h6k1 (psModEq_refl 16 (expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6))))
        hdecomp)
    refine psModEq_trans hstep (psModEq_of_eq ?_); ring
  have hU : IsUnit (𝔣 2 * 𝔣 3 * 𝔣 6) :=
    ((isUnit_qEulerProduct (by decide)).mul (isUnit_qEulerProduct (by decide))).mul
      (isUnit_qEulerProduct (by decide))
  exact psModEq_cancel_unit_right hU hmod2_eq

/-- Master 6c: `bped_{3,3}(162m + 121) ≡ bped_{3,3}(18m + 13) (mod 16)` for all `m : ℕ`. -/
private lemma G33_162m121_mod16 (m : ℕ) :
    overpartitionPairEvenDistinct 3 3 (162 * m + 121) ≡
      overpartitionPairEvenDistinct 3 3 (18 * m + 13) [ZMOD 16] := by
  have h18 := G33_18m13_mod16
  -- Step 1: Extract `mod3Part 0` of `10 f₃² f₆² + 8 f₁ f₃³ f₈`!
  -- Mod 2: `f₁ f₃³ f₈ ≡ f₁⁹ f₃³ = (f₁³)³ f₃³ ≡ (f₃ + X f₉³)³ f₃³`
  -- `= (f₃⁶ + X³ f₃³ f₉⁹) + X f₃⁵ f₉³ + X² f₃⁴ f₉⁶`!
  -- So `mod3Part 0 (f₁ f₃³ f₈) ≡ f₁⁶ + X f₁³ f₃⁹ (mod 2)`!
  -- Step 2: Extract `mod3Part 2` of `10 f₁² f₂² + 8 (f₁⁶ + X f₁³ f₃⁹)`:
  -- - `mod3Part 2 (10 f₁² f₂²) ≡ 10 * (-3 f₃² f₆²) ≡ 2 f₃² f₆² (mod 16)`!
  -- - `mod3Part 2 (f₁⁶ + X f₁³ f₃⁹) ≡ mod3Part 2 (f₂³ + X (f₃ + X f₉³) f₃⁹)`
  --   `≡ f₆³ + f₃³ f₁⁹ ≡ f₃² f₆² + f₁ f₃³ f₈ (mod 2)`!
  -- Adding: `2 f₃² f₆² + 8 (f₃² f₆² + f₁ f₃³ f₈) = 10 f₃² f₆² + 8 f₁ f₃³ f₈`!
  have hf1_cube_mod2 : psModEq 2 (𝔣 1 ^ 3) (𝔣 3 + X * 𝔣 9 ^ 3) := by
    rw [f1_cube_three_dissection]
    have hC := psModEq_expand 3 (by decide) C1Series_mod2
    rw [expand_qEulerProduct 3 1 (by decide) one_ne_zero] at hC
    have h3 : psModEq 2 (-(3 * X * 𝔣 9 ^ 3)) (X * 𝔣 9 ^ 3) := by
      have hd : -(3 * X * 𝔣 9 ^ 3) - X * 𝔣 9 ^ 3 = C 2 * (-2 * X * 𝔣 9 ^ 3) := by
        rw [map_ofNat C 2]; ring
      intro n
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← map_sub, hd, coeff_C_mul]; omega
    refine psModEq_trans (psModEq_of_eq (by ring)) (psModEq_add hC h3)
  have hf1_8_mod2 : psModEq 2 (𝔣 1 ^ 8) (𝔣 8) := by
    have h1 := psModEq_pow (psModEq_qEuler_two 1 le_rfl) 4
    have h2 := psModEq_pow (psModEq_qEuler_two 2 (by decide)) 2
    have h3 := psModEq_qEuler_two 4 (by decide)
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h1
      (psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h2
        (psModEq_trans (psModEq_of_eq ?_) h3)))) <;> ring
  have hmod2_A : psModEq 2 (mod3Part 0 (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8))
      (𝔣 1 ^ 6 + X * 𝔣 1 ^ 3 * 𝔣 3 ^ 9) := by
    apply psModEq_mod3Part_0 (B := 𝔣 1 ^ 5 * 𝔣 3 ^ 3) (C := 𝔣 1 ^ 4 * 𝔣 3 ^ 6)
    have h1 : psModEq 2 (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) ((𝔣 1 ^ 3) ^ 3 * 𝔣 3 ^ 3) := by
      have h := psModEq_mul (psModEq_refl 2 (𝔣 1 * 𝔣 3 ^ 3)) (psModEq_symm hf1_8_mod2)
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h (psModEq_of_eq ?_)) <;> ring
    have h2 : psModEq 2 ((𝔣 1 ^ 3) ^ 3 * 𝔣 3 ^ 3) ((𝔣 3 + X * 𝔣 9 ^ 3) ^ 3 * 𝔣 3 ^ 3) :=
      psModEq_mul (psModEq_pow hf1_cube_mod2 3) (psModEq_refl 2 (𝔣 3 ^ 3))
    have h3 : psModEq 2 ((𝔣 3 + X * 𝔣 9 ^ 3) ^ 3 * 𝔣 3 ^ 3)
        ((𝔣 3 ^ 6 + X ^ 3 * 𝔣 3 ^ 3 * 𝔣 9 ^ 9) + X * (𝔣 3 ^ 5 * 𝔣 9 ^ 3) +
          X ^ 2 * (𝔣 3 ^ 4 * 𝔣 9 ^ 6)) := by
      have hd : (𝔣 3 + X * 𝔣 9 ^ 3) ^ 3 * 𝔣 3 ^ 3 -
          ((𝔣 3 ^ 6 + X ^ 3 * 𝔣 3 ^ 3 * 𝔣 9 ^ 9) + X * (𝔣 3 ^ 5 * 𝔣 9 ^ 3) +
            X ^ 2 * (𝔣 3 ^ 4 * 𝔣 9 ^ 6)) =
          C 2 * (X * 𝔣 3 ^ 5 * 𝔣 9 ^ 3 + X ^ 2 * 𝔣 3 ^ 4 * 𝔣 9 ^ 6) := by
        rw [map_ofNat C 2]; ring
      intro n
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← map_sub, hd, coeff_C_mul]; omega
    refine psModEq_trans h1 (psModEq_trans h2 (psModEq_trans h3 (psModEq_of_eq ?_)))
    simp only [map_add, map_mul, map_pow, expand_X,
      expand_qEulerProduct 3 1 (by decide) one_ne_zero,
      expand_qEulerProduct 3 3 (by decide) (by decide)]
  have hmod2_B : psModEq 2 (mod3Part 2 (𝔣 1 ^ 6 + X * 𝔣 1 ^ 3 * 𝔣 3 ^ 9))
      (𝔣 3 ^ 2 * 𝔣 6 ^ 2 + 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) := by
    have hf2_cube_mod2 : psModEq 2 (𝔣 1 ^ 6) (𝔣 6 + X ^ 2 * 𝔣 18 ^ 3) := by
      have h1 : psModEq 2 (𝔣 1 ^ 6) (𝔣 2 ^ 3) := by
        have h := psModEq_pow (psModEq_qEuler_two 1 le_rfl) 3
        refine psModEq_trans (psModEq_of_eq ?_) h; ring
      have h2 := psModEq_expand 2 two_ne_zero hf1_cube_mod2
      simp only [map_add, map_mul, map_pow, expand_X,
        expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
        expand_qEulerProduct 2 3 two_ne_zero (by decide),
        expand_qEulerProduct 2 9 two_ne_zero (by decide)] at h2
      exact psModEq_trans h1 h2
    have hstep : psModEq 2 (mod3Part 2 (𝔣 1 ^ 6 + X * 𝔣 1 ^ 3 * 𝔣 3 ^ 9))
        (𝔣 6 ^ 3 + 𝔣 1 ^ 9 * 𝔣 3 ^ 3) := by
      apply psModEq_mod3Part_2 (A := 𝔣 2) (B := 𝔣 1 ^ 10)
      have hterm2 : psModEq 2 (X * 𝔣 1 ^ 3 * 𝔣 3 ^ 9)
          (X * (𝔣 3 + X * 𝔣 9 ^ 3) * 𝔣 3 ^ 9) :=
        psModEq_mul (psModEq_mul (psModEq_refl 2 X) hf1_cube_mod2) (psModEq_refl 2 (𝔣 3 ^ 9))
      refine psModEq_trans (psModEq_add hf2_cube_mod2 hterm2) (psModEq_of_eq ?_)
      simp only [map_add, map_mul, map_pow,
        expand_qEulerProduct 3 1 (by decide) one_ne_zero,
        expand_qEulerProduct 3 2 (by decide) two_ne_zero,
        expand_qEulerProduct 3 3 (by decide) (by decide),
        expand_qEulerProduct 3 6 (by decide) (by decide)]
      ring
    have h63 : psModEq 2 (𝔣 6 ^ 3) (𝔣 3 ^ 2 * 𝔣 6 ^ 2) := by
      have h := psModEq_mul (psModEq_symm (psModEq_qEuler_two 3 (by decide)))
        (psModEq_refl 2 (𝔣 6 ^ 2))
      refine psModEq_trans (psModEq_of_eq ?_) h; ring
    have h19 : psModEq 2 (𝔣 1 ^ 9 * 𝔣 3 ^ 3) (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) := by
      have h := psModEq_mul (psModEq_refl 2 (𝔣 1 * 𝔣 3 ^ 3)) hf1_8_mod2
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h (psModEq_of_eq ?_)) <;> ring
    exact psModEq_trans hstep (psModEq_add h63 h19)
  -- Now extract `mod3Part 0` from `h18`, then `mod3Part 2`!
  have hstep1 : psModEq 16
      (mod3Part 0 (mod3Part 2 (mod3Part 0 (oddPart (overpartitionPairEvenDistinctGF 3 3)))))
      (10 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 + 8 * (𝔣 1 ^ 6 + X * 𝔣 1 ^ 3 * 𝔣 3 ^ 9)) := by
    intro n
    rw [coeff_mod3Part, Nat.add_zero]
    have h := h18 (3 * n)
    rw [map_add, show (10 : ℤ⟦X⟧) * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 = C 10 * (𝔣 3 ^ 2 * 𝔣 6 ^ 2) by
      rw [map_ofNat C 10]; ring,
      show (8 : ℤ⟦X⟧) * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8 = C 8 * (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) by
      rw [map_ofNat C 8]; ring, coeff_C_mul, coeff_C_mul] at h
    have h10 : coeff (3 * n) (𝔣 3 ^ 2 * 𝔣 6 ^ 2) = coeff n (𝔣 1 ^ 2 * 𝔣 2 ^ 2) := by
      have hexp : 𝔣 3 ^ 2 * 𝔣 6 ^ 2 = expand 3 (by decide) (𝔣 1 ^ 2 * 𝔣 2 ^ 2) := by
        simp only [map_mul, map_pow, expand_qEulerProduct 3 1 (by decide) one_ne_zero,
          expand_qEulerProduct 3 2 (by decide) two_ne_zero]
      rw [hexp, coeff_expand_mul]
    have h8 : 8 * coeff (3 * n) (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) ≡
        8 * coeff n (𝔣 1 ^ 6 + X * 𝔣 1 ^ 3 * 𝔣 3 ^ 9) [ZMOD 16] := by
      have := psModEq_intCast_mul 8 hmod2_A n
      rw [show (8 : ℤ) * 2 = 16 by rfl, Int.cast_ofNat, (map_ofNat C 8).symm,
        coeff_C_mul, coeff_C_mul, coeff_mod3Part, Nat.add_zero] at this
      exact this
    rw [map_add, show (10 : ℤ⟦X⟧) * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 = C 10 * (𝔣 1 ^ 2 * 𝔣 2 ^ 2) by
      rw [map_ofNat C 10]; ring,
      (map_ofNat C 8).symm, coeff_C_mul, coeff_C_mul]
    rw [h10] at h
    exact h.trans (Int.ModEq.add Int.ModEq.rfl h8)
  -- For `mod3Part 2 (10 * f₁² * f₂²) = -30 * f₃² * f₆² ≡ 2 * f₃² * f₆² (mod 16)`!
  have h10_mod2 : psModEq 16 (mod3Part 2 (10 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2)) (2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2) := by
    -- From `G33_18m13_mod16` proof's `h1`, `mod3Part 2 (2 * f₁² * f₂²) = -6 * f₃² * f₆²`!
    -- Even faster: `2 * f₁² * f₂²` has `mod3Part 2` equal to `-6 * f₃² * f₆²` over `ℤ`:
    have h2_mod2 : mod3Part 2 (2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2) = -6 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 := by
      have hU : IsUnit (𝔣 2 * 𝔣 3 * 𝔣 6) :=
        ((isUnit_qEulerProduct (by decide)).mul (isUnit_qEulerProduct (by decide))).mul
          (isUnit_qEulerProduct (by decide))
      apply hU.mul_right_cancel
      have hphi := qEulerProduct_sq_div_three_dissection
      have hf2_cube : 𝔣 2 ^ 3 = expand 3 (by decide) (expand 2 two_ne_zero C1Series) -
          3 * X ^ 2 * 𝔣 18 ^ 3 := by
        have h := congrArg (expand 2 two_ne_zero) f1_cube_three_dissection
        simp only [map_sub, map_mul, map_pow, map_ofNat, expand_X,
          expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
          expand_qEulerProduct 2 9 two_ne_zero (by decide)] at h
        have hexp_comm : expand 2 two_ne_zero (expand 3 (by decide) C1Series) =
            expand 3 (by decide) (expand 2 two_ne_zero C1Series) := by
          ext n
          by_cases h6 : 6 ∣ n
          · obtain ⟨r, rfl⟩ := h6
            rw [show 6 * r = 2 * (3 * r) by ring, coeff_expand_mul, coeff_expand_mul,
              show 2 * (3 * r) = 3 * (2 * r) by ring, coeff_expand_mul, coeff_expand_mul]
          · have hL : coeff n (expand 2 two_ne_zero (expand 3 (by decide) C1Series)) = 0 := by
              by_cases h2 : 2 ∣ n
              · obtain ⟨q, rfl⟩ := h2
                rw [coeff_expand_mul]
                exact coeff_expand_of_not_dvd 3 (by decide) _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
              · exact coeff_expand_of_not_dvd 2 two_ne_zero _ h2
            have hR : coeff n (expand 3 (by decide) (expand 2 two_ne_zero C1Series)) = 0 := by
              by_cases h3 : 3 ∣ n
              · obtain ⟨q, rfl⟩ := h3
                rw [coeff_expand_mul]
                exact coeff_expand_of_not_dvd 2 two_ne_zero _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
              · exact coeff_expand_of_not_dvd 3 (by decide) _ h3
            rw [hL, hR]
        rwa [hexp_comm] at h
      have h1 : 2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6) =
          expand 3 (by decide) (2 * 𝔣 2 * 𝔣 3 ^ 3 * expand 2 two_ne_zero C1Series +
            12 * X * 𝔣 1 * 𝔣 6 ^ 6) +
          X * expand 3 (by decide) (-4 * 𝔣 1 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series) +
          X ^ 2 * expand 3 (by decide) (-6 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 * (𝔣 2 * 𝔣 3 * 𝔣 6)) := by
        have hexp_eq : expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6) = 𝔣 6 * 𝔣 9 * 𝔣 18 := by
          simp only [map_mul, expand_qEulerProduct 3 2 (by decide) two_ne_zero,
            expand_qEulerProduct 3 3 (by decide) (by decide),
            expand_qEulerProduct 3 6 (by decide) (by decide)]
        rw [hexp_eq]
        calc
          2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * (𝔣 6 * 𝔣 9 * 𝔣 18)
            = 2 * (𝔣 1 ^ 2 * 𝔣 6 * 𝔣 9 * 𝔣 18) * 𝔣 2 ^ 2 := by ring
          _ = 2 * (𝔣 2 * 𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 2 * 𝔣 3 * 𝔣 18 ^ 3) * 𝔣 2 ^ 2 := by rw [hphi]
          _ = 2 * (𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 3 * 𝔣 18 ^ 3) * 𝔣 2 ^ 3 := by ring
          _ = 2 * (𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 3 * 𝔣 18 ^ 3) *
                (expand 3 (by decide) (expand 2 two_ne_zero C1Series) - 3 * X ^ 2 * 𝔣 18 ^ 3) := by
                rw [hf2_cube]
          _ = _ := by
                simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, expand_X,
                  expand_qEulerProduct 3 1 (by decide) one_ne_zero,
                  expand_qEulerProduct 3 2 (by decide) two_ne_zero,
                  expand_qEulerProduct 3 3 (by decide) (by decide),
                  expand_qEulerProduct 3 6 (by decide) (by decide)]
                ring
      have hL : mod3Part 2 (2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) =
          mod3Part 2 (2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2) * (𝔣 2 * 𝔣 3 * 𝔣 6) := by
        ext n
        rw [coeff_mod3Part, coeff_mul, coeff_mul]
        have hsupp : ∀ p ∈ Finset.antidiagonal (3 * n + 2),
            coeff p.1 (2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2) *
              coeff p.2 (expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) ≠ 0 →
            p ∈ (Finset.antidiagonal n).image (fun q => (3 * q.1 + 2, 3 * q.2)) := by
          intro p hp hne
          have h2 : coeff p.2 (expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) ≠ 0 :=
            right_ne_zero_of_mul hne
          have hd : 3 ∣ p.2 := by
            by_contra hnd; exact h2 (coeff_expand_of_not_dvd 3 (by decide) _ hnd)
          obtain ⟨b, hb⟩ := hd
          have hsum := Finset.mem_antidiagonal.mp hp
          refine Finset.mem_image.mpr ⟨(n - b, b), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
          ext <;> dsimp <;> omega
        rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal n).image
          (fun q : ℕ × ℕ => (3 * q.1 + 2, 3 * q.2))) (fun p hp => by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
            have := Finset.mem_antidiagonal.mp hq
            exact Finset.mem_antidiagonal.mpr (by omega)) (fun p hp hnot => by
              by_contra hne; exact hnot (hsupp p hp hne))]
        rw [Finset.sum_image (fun a _ b _ h => by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          ext <;> omega)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [coeff_mod3Part, coeff_expand_mul]
      ext n
      have h0 := psModEq_mod3Part_2 (M := 0) (psModEq_of_eq h1) n
      rw [hL] at h0
      exact Int.modEq_zero_iff.mp h0
    intro n
    have hmul5 : coeff (3 * n + 2) (10 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2) =
        5 * coeff n (mod3Part 2 (2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2)) := by
      rw [coeff_mod3Part, show (10 : ℤ⟦X⟧) * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 =
        C 5 * (2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2) by rw [map_ofNat C 5]; ring,
        coeff_C_mul]
    rw [coeff_mod3Part, hmul5, h2_mod2]
    rw [show (-6 : ℤ⟦X⟧) * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 = C (-6) * (𝔣 3 ^ 2 * 𝔣 6 ^ 2) by
      simp only [map_neg, map_ofNat]; ring,
      show (2 : ℤ⟦X⟧) * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 = C 2 * (𝔣 3 ^ 2 * 𝔣 6 ^ 2) by
      rw [map_ofNat C 2]; ring,
      coeff_C_mul, coeff_C_mul]
    rw [Int.modEq_iff_dvd]
    exact ⟨2 * coeff n (𝔣 3 ^ 2 * 𝔣 6 ^ 2), by ring⟩
  have hm1 := hstep1 (3 * m + 2)
  rw [coeff_mod3Part, coeff_mod3Part, coeff_mod3Part, coeff_oddPart] at hm1
  have hidx : 2 * (3 * (3 * (3 * (3 * m + 2) + 0) + 2) + 0) + 1 = 162 * m + 121 := by ring
  rw [hidx] at hm1
  have hm2 : coeff (3 * m + 2) (10 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 + 8 * (𝔣 1 ^ 6 + X * 𝔣 1 ^ 3 * 𝔣 3 ^ 9)) ≡
      coeff m (10 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 + 8 * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) [ZMOD 16] := by
    rw [map_add, map_add]
    have ha := h10_mod2 m
    rw [coeff_mod3Part] at ha
    have hb : coeff (3 * m + 2) (8 * (𝔣 1 ^ 6 + X * 𝔣 1 ^ 3 * 𝔣 3 ^ 9)) ≡
        8 * coeff m (𝔣 3 ^ 2 * 𝔣 6 ^ 2 + 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) [ZMOD 16] := by
      rw [(map_ofNat C 8).symm, coeff_C_mul]
      have := psModEq_intCast_mul 8 hmod2_B m
      rw [show (8 : ℤ) * 2 = 16 by rfl, Int.cast_ofNat, (map_ofNat C 8).symm,
        coeff_C_mul, coeff_C_mul, coeff_mod3Part] at this
      exact this
    refine (ha.add hb).trans ?_
    rw [map_add, mul_add, show (2 : ℤ⟦X⟧) * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 = C 2 * (𝔣 3 ^ 2 * 𝔣 6 ^ 2) by
      rw [map_ofNat C 2]; ring,
      show (10 : ℤ⟦X⟧) * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 = C 10 * (𝔣 3 ^ 2 * 𝔣 6 ^ 2) by
      rw [map_ofNat C 10]; ring,
      show (8 : ℤ⟦X⟧) * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8 = C 8 * (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) by
      rw [map_ofNat C 8]; ring,
      coeff_C_mul, coeff_C_mul, coeff_C_mul]
    rw [Int.modEq_iff_dvd]
    exact ⟨0, by ring⟩
  have hm3 := (h18 m).symm
  rw [coeff_mod3Part, coeff_mod3Part, coeff_oddPart,
    show 2 * (3 * (3 * m + 2) + 0) + 1 = 18 * m + 13 by ring] at hm3
  exact (hm1.trans hm2).trans hm3

/-- Master 7a: `bped_{3,3}(12n + 5) ≡ 2 * coeff n (f₂ * f₃³) (mod 4)`. -/
private lemma G33_12n5_mod4 (n : ℕ) :
    overpartitionPairEvenDistinct 3 3 (12 * n + 5) ≡ 2 * coeff n (𝔣 2 * 𝔣 3 ^ 3) [ZMOD 4] := by
  have hodd := G33_odd_mod16
  have hmod4 : psModEq 4 (oddPart (overpartitionPairEvenDistinctGF 3 3))
      (2 * expand 2 two_ne_zero (𝔣 1 ^ 3 * 𝔣 6)) := by
    have h2 : psModEq 2 (𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4) (𝔣 2 ^ 3 * 𝔣 12) := by
      have ha := psModEq_qEuler_two 1 le_rfl
      have hb : psModEq 2 (𝔣 3 ^ 4) (𝔣 12) := by
        have h36 := psModEq_pow (psModEq_qEuler_two 3 (by decide)) 2
        have h612 := psModEq_qEuler_two 6 (by decide)
        refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h36 h612); ring
      have hmul := psModEq_mul (psModEq_mul ha (psModEq_refl 2 (𝔣 2 ^ 2))) hb
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hmul (psModEq_of_eq ?_)) <;> ring
    have h4 := psModEq_intCast_mul 2 h2
    refine psModEq_trans (psModEq_of_dvd (by decide : (4 : ℤ) ∣ 16) hodd)
      (psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h4 (psModEq_of_eq ?_)))
    · ring
    · simp only [map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
        expand_qEulerProduct 2 6 two_ne_zero (by decide)]
      norm_num
  have h := hmod4 (2 * (3 * n + 1))
  rw [coeff_oddPart, show 2 * (2 * (3 * n + 1)) + 1 = 12 * n + 5 by ring,
    (map_ofNat C 2).symm, coeff_C_mul, coeff_expand_mul] at h
  -- Extract `coeff (3*n+1) (f₁³ * f₆) = -3 * coeff n (f₃³ * f₂) ≡ coeff n (f₂ * f₃³) (mod 2)`!
  have h3n1 : coeff (3 * n + 1) (𝔣 1 ^ 3 * 𝔣 6) = -3 * coeff n (𝔣 2 * 𝔣 3 ^ 3) := by
    have hdecomp : 𝔣 1 ^ 3 * 𝔣 6 =
        expand 3 (by decide) (C1Series * 𝔣 2) +
        X * expand 3 (by decide) (-3 * 𝔣 2 * 𝔣 3 ^ 3) +
        X ^ 2 * expand 3 (by decide) 0 := by
      rw [f1_cube_three_dissection]
      simp only [map_zero, mul_zero, add_zero, map_mul, map_pow, map_neg, map_ofNat,
        expand_qEulerProduct 3 2 (by decide) two_ne_zero,
        expand_qEulerProduct 3 3 (by decide) (by decide)]
      ring
    have h1 := psModEq_mod3Part_1 (M := 0) (psModEq_of_eq hdecomp) n
    rw [coeff_mod3Part] at h1
    have heq := Int.modEq_zero_iff.mp h1
    rw [show (-3 : ℤ⟦X⟧) * 𝔣 2 * 𝔣 3 ^ 3 = C (-3) * (𝔣 2 * 𝔣 3 ^ 3) by
      simp only [map_neg, map_ofNat]; ring, coeff_C_mul] at heq
    exact heq
  rw [h3n1] at h
  refine h.trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨2 * coeff n (𝔣 2 * 𝔣 3 ^ 3), by ring⟩

/-- Master 7b: `bped_{3,3}(12n + 3) ≡ 4 * coeff n (f₁ * f₂³) (mod 8)` and
`bped_{3,3}(12n + 9) ≡ 4 * coeff n (f₁ * f₆³) (mod 8)`. -/
private lemma G33_12n3_and_12n9_mod8 (n : ℕ) :
    overpartitionPairEvenDistinct 3 3 (12 * n + 3) ≡ 4 * coeff n (𝔣 1 * 𝔣 2 ^ 3) [ZMOD 8] ∧
    overpartitionPairEvenDistinct 3 3 (12 * n + 9) ≡ 4 * coeff n (𝔣 1 * 𝔣 6 ^ 3) [ZMOD 8] := by
  have hodd := G33_odd_mod16
  have hphi := qEulerProduct_sq_div_three_dissection
  have hf2_cube : 𝔣 2 ^ 3 = expand 3 (by decide) (expand 2 two_ne_zero C1Series) -
      3 * X ^ 2 * 𝔣 18 ^ 3 := by
    have h := congrArg (expand 2 two_ne_zero) f1_cube_three_dissection
    simp only [map_sub, map_mul, map_pow, map_ofNat, expand_X,
      expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 9 two_ne_zero (by decide)] at h
    have hexp_comm : expand 2 two_ne_zero (expand 3 (by decide) C1Series) =
        expand 3 (by decide) (expand 2 two_ne_zero C1Series) := by
      ext m
      by_cases h6 : 6 ∣ m
      · obtain ⟨r, rfl⟩ := h6
        rw [show 6 * r = 2 * (3 * r) by ring, coeff_expand_mul, coeff_expand_mul,
          show 2 * (3 * r) = 3 * (2 * r) by ring, coeff_expand_mul, coeff_expand_mul]
      · have hL : coeff m (expand 2 two_ne_zero (expand 3 (by decide) C1Series)) = 0 := by
          by_cases h2 : 2 ∣ m
          · obtain ⟨q, rfl⟩ := h2
            rw [coeff_expand_mul]
            exact coeff_expand_of_not_dvd 3 (by decide) _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
          · exact coeff_expand_of_not_dvd 2 two_ne_zero _ h2
        have hR : coeff m (expand 3 (by decide) (expand 2 two_ne_zero C1Series)) = 0 := by
          by_cases h3 : 3 ∣ m
          · obtain ⟨q, rfl⟩ := h3
            rw [coeff_expand_mul]
            exact coeff_expand_of_not_dvd 2 two_ne_zero _ fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
          · exact coeff_expand_of_not_dvd 3 (by decide) _ h3
        rw [hL, hR]
    rwa [hexp_comm] at h
  -- Extract `mod3Part 1` from `oddPart G33 * expand 3 (f₂ f₃ f₆) ≡ ... (mod 8)`:
  -- `mod3Part 1 (oddPart G33) * (f₂ f₃ f₆) ≡ -4 * f₁⁵ f₆³ * C1(X²) (mod 8)`!
  have hmod1 : psModEq 8
      (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3)) * (𝔣 2 * 𝔣 3 * 𝔣 6))
      (4 * (𝔣 1 ^ 5 * 𝔣 2 * 𝔣 6 ^ 3)) := by
    have hmul := psModEq_mul (psModEq_of_dvd (by decide : (8 : ℤ) ∣ 16) hodd)
      (psModEq_refl 8 (expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)))
    have hdecomp : 2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 * expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6) =
        expand 3 (by decide) (2 * 𝔣 1 ^ 4 * 𝔣 2 * 𝔣 3 ^ 3 * expand 2 two_ne_zero C1Series +
          12 * X * 𝔣 1 ^ 5 * 𝔣 6 ^ 6) +
        X * expand 3 (by decide) (-4 * 𝔣 1 ^ 5 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series) +
        X ^ 2 * expand 3 (by decide) (-6 * 𝔣 1 ^ 4 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3) := by
      have hexp_eq : expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6) = 𝔣 6 * 𝔣 9 * 𝔣 18 := by
        simp only [map_mul, expand_qEulerProduct 3 2 (by decide) two_ne_zero,
          expand_qEulerProduct 3 3 (by decide) (by decide),
          expand_qEulerProduct 3 6 (by decide) (by decide)]
      rw [hexp_eq]
      calc
        2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 * (𝔣 6 * 𝔣 9 * 𝔣 18)
          = 2 * (𝔣 1 ^ 2 * 𝔣 6 * 𝔣 9 * 𝔣 18) * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 := by ring
        _ = 2 * (𝔣 2 * 𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 2 * 𝔣 3 * 𝔣 18 ^ 3) * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 := by
              rw [hphi]
        _ = 2 * (𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 3 * 𝔣 18 ^ 3) * 𝔣 2 ^ 3 * 𝔣 3 ^ 4 := by ring
        _ = 2 * (𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 3 * 𝔣 18 ^ 3) *
              (expand 3 (by decide) (expand 2 two_ne_zero C1Series) - 3 * X ^ 2 * 𝔣 18 ^ 3) *
              𝔣 3 ^ 4 := by rw [hf2_cube]
        _ = _ := by
              simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, expand_X,
                expand_qEulerProduct 3 1 (by decide) one_ne_zero,
                expand_qEulerProduct 3 2 (by decide) two_ne_zero,
                expand_qEulerProduct 3 3 (by decide) (by decide),
                expand_qEulerProduct 3 6 (by decide) (by decide)]
              ring
    have hL : mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3) *
        expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) =
        mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3)) * (𝔣 2 * 𝔣 3 * 𝔣 6) := by
      ext m
      rw [coeff_mod3Part, coeff_mul, coeff_mul]
      have hsupp : ∀ p ∈ Finset.antidiagonal (3 * m + 1),
          coeff p.1 (oddPart (overpartitionPairEvenDistinctGF 3 3)) *
            coeff p.2 (expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) ≠ 0 →
          p ∈ (Finset.antidiagonal m).image (fun q => (3 * q.1 + 1, 3 * q.2)) := by
        intro p hp hne
        have h2 : coeff p.2 (expand 3 (by decide) (𝔣 2 * 𝔣 3 * 𝔣 6)) ≠ 0 :=
          right_ne_zero_of_mul hne
        have hd : 3 ∣ p.2 := by
          by_contra hnd; exact h2 (coeff_expand_of_not_dvd 3 (by decide) _ hnd)
        obtain ⟨b, hb⟩ := hd
        have hsum := Finset.mem_antidiagonal.mp hp
        refine Finset.mem_image.mpr ⟨(m - b, b), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
        ext <;> dsimp <;> omega
      rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal m).image
        (fun q : ℕ × ℕ => (3 * q.1 + 1, 3 * q.2))) (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          have := Finset.mem_antidiagonal.mp hq
          exact Finset.mem_antidiagonal.mpr (by omega)) (fun p hp hnot => by
            by_contra hne; exact hnot (hsupp p hp hne))]
      rw [Finset.sum_image (fun a _ b _ h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        ext <;> omega)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [coeff_mod3Part, coeff_expand_mul]
    have hstep := psModEq_mod3Part_1 (psModEq_trans hmul (psModEq_of_eq hdecomp))
    rw [hL] at hstep
    have hC2 : psModEq 2 (expand 2 two_ne_zero C1Series) (𝔣 2) := by
      have h := psModEq_expand 2 two_ne_zero C1Series_mod2
      rwa [expand_qEulerProduct 2 1 two_ne_zero one_ne_zero] at h
    have hneg : psModEq 8 (-4 * 𝔣 1 ^ 5 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series)
        (4 * (𝔣 1 ^ 5 * 𝔣 2 * 𝔣 6 ^ 3)) := by
      have h1 : psModEq 8 (4 * (𝔣 1 ^ 5 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series))
          (4 * (𝔣 1 ^ 5 * 𝔣 6 ^ 3 * 𝔣 2)) := by
        have h := psModEq_intCast_mul 4 (psModEq_mul (psModEq_refl 2 (𝔣 1 ^ 5 * 𝔣 6 ^ 3)) hC2)
        rw [show (4 : ℤ) * 2 = 8 by rfl, Int.cast_ofNat] at h
        exact h
      have h2 : psModEq 8 (-4 * 𝔣 1 ^ 5 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series)
          (4 * (𝔣 1 ^ 5 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series)) := by
        have hd : -4 * 𝔣 1 ^ 5 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series -
            4 * (𝔣 1 ^ 5 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series) =
            C 8 * (-(𝔣 1 ^ 5 * 𝔣 6 ^ 3 * expand 2 two_ne_zero C1Series)) := by
          rw [map_ofNat C 8]; ring
        intro m
        rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← map_sub, hd, coeff_C_mul]; omega
      exact psModEq_trans h2 (psModEq_trans h1 (psModEq_of_eq (by ring)))
    exact psModEq_trans hstep hneg
  -- Cancel `f₂ f₃ f₆`: mod 2, `f₁⁵ f₂ f₆³ ≡ (f₁ f₄ f₃ f₆) * (f₂ f₃ f₆)`!
  have h6k3 : psModEq 8 (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3)))
      (4 * (𝔣 1 * 𝔣 3 * 𝔣 4 * 𝔣 6)) := by
    have hU : IsUnit (𝔣 2 * 𝔣 3 * 𝔣 6) :=
      ((isUnit_qEulerProduct (by decide)).mul (isUnit_qEulerProduct (by decide))).mul
        (isUnit_qEulerProduct (by decide))
    apply psModEq_cancel_unit_right hU
    have hmod2 : psModEq 2 (𝔣 1 ^ 5 * 𝔣 2 * 𝔣 6 ^ 3)
        (𝔣 1 * 𝔣 3 * 𝔣 4 * 𝔣 6 * (𝔣 2 * 𝔣 3 * 𝔣 6)) := by
      have h14 : psModEq 2 (𝔣 1 ^ 4) (𝔣 4) := by
        have h1 := psModEq_pow (psModEq_qEuler_two 1 le_rfl) 2
        have h2 := psModEq_qEuler_two 2 (by decide)
        refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans h1 h2); ring
      have h36 := psModEq_qEuler_two 3 (by decide)
      have hm := psModEq_mul (psModEq_mul (psModEq_refl 2 (𝔣 1 * 𝔣 2 * 𝔣 6 ^ 2)) h14)
        (psModEq_symm h36)
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hm (psModEq_of_eq ?_)) <;> ring
    have h4 := psModEq_intCast_mul 4 hmod2
    refine psModEq_trans hmod1 (psModEq_trans (psModEq_of_eq ?_)
      (psModEq_trans h4 (psModEq_of_eq ?_)))
    · norm_num
    · norm_num; ring
  -- Now 2-dissect `4 * (f₁ f₃ f₄ f₆)` via `f1_mul_f3_two_dissection`!
  -- Multiply by `M0 = f₂ f₄² f₆ f₈² f₁₂² f₂₄² = expand 2 M1`:
  -- `4 * (f₁ f₃ f₄ f₆) * M0 = 4 * f₄ f₆ * (f₂² f₈⁴ f₁₂⁶ - X f₄⁶ f₆² f₂₄⁴)`
  -- Mod 8 (i.e. inside `4 * ...` mod 2):
  -- Even part: `f₂ f₃ * f₁² f₄⁴ f₆⁶ ≡ (f₁ f₂³) * M1 (mod 2)`!
  -- Odd part:  `f₂ f₃ * f₂⁶ f₃² f₁₂⁴ ≡ (f₁ f₆³) * M1 (mod 2)`!
  set M0 := 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 8 ^ 2 * 𝔣 12 ^ 2 * 𝔣 24 ^ 2
  set M1 := 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 3 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 12 ^ 2
  have hM0 : expand 2 two_ne_zero M1 = M0 := by
    simp only [M0, M1, map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero (by decide),
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_qEulerProduct 2 6 two_ne_zero (by decide),
      expand_qEulerProduct 2 12 two_ne_zero (by decide)]
  have h2dis : psModEq 8 (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3)) * M0)
      (expand 2 two_ne_zero (4 * 𝔣 2 * 𝔣 3 * 𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 ^ 6) +
        X * expand 2 two_ne_zero (4 * 𝔣 2 * 𝔣 3 * 𝔣 2 ^ 6 * 𝔣 3 ^ 2 * 𝔣 12 ^ 4)) := by
    have hmul := psModEq_mul h6k3 (psModEq_refl 8 M0)
    have hf13 := f1_mul_f3_two_dissection
    have hneg : psModEq 8 (-(4 * 𝔣 4 * 𝔣 6 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4))
        (4 * 𝔣 4 * 𝔣 6 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) := by
      have hd : -(4 * 𝔣 4 * 𝔣 6 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) -
          4 * 𝔣 4 * 𝔣 6 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4 =
          C 8 * (-(𝔣 4 * 𝔣 6 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4)) := by
        rw [map_ofNat C 8]; ring
      intro m
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← map_sub, hd, coeff_C_mul]; omega
    refine psModEq_trans hmul (psModEq_trans (psModEq_of_eq ?_)
      (psModEq_trans (psModEq_add
        (psModEq_refl 8 (4 * 𝔣 4 * 𝔣 6 * 𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6)) hneg)
        (psModEq_of_eq ?_)))
    · calc
        4 * (𝔣 1 * 𝔣 3 * 𝔣 4 * 𝔣 6) * M0
          = 4 * 𝔣 4 * 𝔣 6 * (𝔣 1 * 𝔣 3 * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 8 ^ 2 * 𝔣 12 ^ 2 * 𝔣 24 ^ 2) := by
              dsimp [M0]; ring
        _ = 4 * 𝔣 4 * 𝔣 6 * (𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 - X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) := by
              rw [hf13]
        _ = 4 * 𝔣 4 * 𝔣 6 * 𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 +
              (-(4 * 𝔣 4 * 𝔣 6 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4)) := by ring
    · simp only [map_mul, map_pow, map_ofNat,
        expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
        expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
        expand_qEulerProduct 2 3 two_ne_zero (by decide),
        expand_qEulerProduct 2 4 two_ne_zero (by decide),
        expand_qEulerProduct 2 6 two_ne_zero (by decide),
        expand_qEulerProduct 2 12 two_ne_zero (by decide)]
      ring
  have hUM1 : IsUnit M1 :=
    (((((isUnit_qEulerProduct le_rfl).mul ((isUnit_qEulerProduct (by decide)).pow 2)).mul
      (isUnit_qEulerProduct (by decide))).mul ((isUnit_qEulerProduct (by decide)).pow 2)).mul
      ((isUnit_qEulerProduct (by decide)).pow 2)).mul ((isUnit_qEulerProduct (by decide)).pow 2)
  have hev_M1 : psModEq 2 (𝔣 2 * 𝔣 3 * 𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 ^ 6) ((𝔣 1 * 𝔣 2 ^ 3) * M1) := by
    have h12 := psModEq_qEuler_two 1 le_rfl
    have h24 := psModEq_qEuler_two 2 (by decide)
    have h612 := psModEq_pow (psModEq_qEuler_two 6 (by decide)) 2
    have hmul := psModEq_mul (psModEq_mul (psModEq_refl 2 (𝔣 1 ^ 2 * 𝔣 2 * 𝔣 3 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2))
      (psModEq_pow (psModEq_symm h24) 2)) h612
    --Wait: LHS = f₁² f₂ f₃ f₄⁴ f₆⁶, RHS = f₁² f₂⁵ f₃ f₄² f₆² f₁₂²!
    -- Since f₄² ≡ f₂⁴ and f₆⁴ ≡ f₁₂² (mod 2), LHS ≡ f₁² f₂⁵ f₃ f₄² f₆² f₁₂² = RHS!
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hmul (psModEq_of_eq ?_)) <;>
      (dsimp [M1]; ring)
  have hodd_M1 : psModEq 2 (𝔣 2 * 𝔣 3 * 𝔣 2 ^ 6 * 𝔣 3 ^ 2 * 𝔣 12 ^ 4) ((𝔣 1 * 𝔣 6 ^ 3) * M1) := by
    -- LHS = f₂⁷ f₃³ f₁₂⁴, RHS = f₁² f₂² f₃ f₄² f₆⁵ f₁₂²!
    -- Mod 2: `f₂⁷ ≡ f₁² f₂² f₄²`, `f₃³ ≡ f₃ f₆`, `f₁₂⁴ ≡ f₆⁴ f₁₂²`!
    have h12 := psModEq_symm (psModEq_qEuler_two 1 le_rfl)
    have h24 := psModEq_pow (psModEq_qEuler_two 2 (by decide)) 2
    have h36 := psModEq_qEuler_two 3 (by decide)
    have h612 := psModEq_pow (psModEq_symm (psModEq_qEuler_two 6 (by decide))) 2
    have hmul := psModEq_mul (psModEq_mul
      (psModEq_mul (psModEq_refl 2 (𝔣 2 ^ 2 * 𝔣 3 * 𝔣 12 ^ 2)) h12)
      h24) (psModEq_mul h36 h612)
    refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hmul (psModEq_of_eq ?_)) <;>
      (dsimp [M1]; ring)
  constructor
  · have hE : psModEq 8 (evenPart (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3))) * M1)
        (4 * (𝔣 1 * 𝔣 2 ^ 3) * M1) := by
      have hL : evenPart (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3)) * M0) =
          evenPart (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3))) * M1 := by
        rw [← hM0]; exact evenPart_mul_expand2 _ _
      rw [← hL]
      have hstep := psModEq_evenPart_of_decomp h2dis
      have h4 := psModEq_intCast_mul 4 hev_M1
      refine psModEq_trans hstep (psModEq_trans (psModEq_of_eq ?_)
        (psModEq_trans h4 (psModEq_of_eq ?_))) <;> norm_num <;> ring
    have h := psModEq_cancel_unit_right hUM1 hE n
    rw [coeff_evenPart, coeff_mod3Part, coeff_oddPart,
      show 2 * (3 * (2 * n) + 1) + 1 = 12 * n + 3 by ring,
      (map_ofNat C 4).symm, coeff_C_mul] at h
    exact h
  · have hO : psModEq 8 (oddPart (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3))) * M1)
        (4 * (𝔣 1 * 𝔣 6 ^ 3) * M1) := by
      have hL : oddPart (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3)) * M0) =
          oddPart (mod3Part 1 (oddPart (overpartitionPairEvenDistinctGF 3 3))) * M1 := by
        rw [← hM0]; exact oddPart_mul_expand2 _ _
      rw [← hL]
      have hstep := psModEq_oddPart_of_decomp h2dis
      have h4 := psModEq_intCast_mul 4 hodd_M1
      refine psModEq_trans hstep (psModEq_trans (psModEq_of_eq ?_)
        (psModEq_trans h4 (psModEq_of_eq ?_))) <;> norm_num <;> ring
    have h := psModEq_cancel_unit_right hUM1 hO n
    rw [coeff_oddPart, coeff_mod3Part, coeff_oddPart,
      show 2 * (3 * (2 * n + 1) + 1) + 1 = 12 * n + 9 by ring,
      (map_ofNat C 4).symm, coeff_C_mul] at h
    exact h

/-! ### Section 5: Elementary number theory (divisor-sum congruences & quadratic forms) -/

private lemma factorization_odd_of_form {p : ℕ} (hp_prime : p.Prime)
    {c q e k m A B : ℕ} (hc : ¬ p ∣ c) (hq_pos : q ≠ 0) (hA : ¬ p ∣ A) (hm : ¬ p ∣ m) :
    Odd ((c * q ^ (2 * e) * p ^ (2 * k + 1) * (A * m + B * p)).factorization p) := by
  have hp_pos : p ≠ 0 := hp_prime.ne_zero
  have hc_pos : c ≠ 0 := fun h => hc (h ▸ dvd_zero p)
  have hlin_ndvd : ¬ p ∣ (A * m + B * p) := by
    intro h
    have h1 : p ∣ A * m := (Nat.dvd_add_left (dvd_mul_left p B)).mp h
    rcases hp_prime.dvd_mul.mp h1 with h2 | h2
    · exact hA h2
    · exact hm h2
  have hlin_pos : A * m + B * p ≠ 0 := fun h => hlin_ndvd (h ▸ dvd_zero p)
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hc_pos (pow_ne_zero _ hq_pos))
      (pow_ne_zero _ hp_pos)) hlin_pos,
    Nat.factorization_mul (mul_ne_zero hc_pos (pow_ne_zero _ hq_pos)) (pow_ne_zero _ hp_pos),
    Nat.factorization_mul hc_pos (pow_ne_zero _ hq_pos),
    Finsupp.coe_add, Finsupp.coe_add, Finsupp.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hc, Nat.factorization_eq_zero_of_not_dvd hlin_ndvd,
    Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    hp_prime.factorization_pow, Finsupp.single_eq_same]
  refine ⟨e * q.factorization p + k, ?_⟩
  ring

private lemma not_isSquare_of_odd_factorization {p n : ℕ} (hn : n ≠ 0)
    (hodd : Odd (n.factorization p)) : ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hr : r ≠ 0 := fun h => hn (by rw [h, mul_zero])
  rw [Nat.factorization_mul hr hr, Finsupp.coe_add, Pi.add_apply] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega

/-- For an odd number `N`, `σ₁(N)` is even iff `N` is not a square;
moreover if `N ≡ 7 (mod 8)` then `8 ∣ σ₁(N)`. -/
private lemma eight_dvd_sum_divisors_of_mod_eight_eq_seven {N : ℕ} (hN : N % 8 = 7) :
    8 ∣ ∑ d ∈ Nat.divisors N, d := by
  have hNpos : 0 < N := by omega
  have hnsq : ∀ d ∈ Nat.divisors N, d ≠ N / d := by
    intro d hd heq
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hmul : d * d = N := by
      have := Nat.mul_div_cancel' hdvd
      rwa [← heq] at this
    have hmod : (d * d) % 8 = (d % 8) * (d % 8) % 8 := Nat.mul_mod d d 8
    have : d % 8 < 8 := Nat.mod_lt d (by decide)
    have hcases : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
        d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] at hmod <;> omega
  have hpair : ∑ d ∈ Nat.divisors N, d =
      ∑ d ∈ (Nat.divisors N).filter (fun d => d < N / d), (d + N / d) := by
    have hsplit : (Nat.divisors N) =
        (Nat.divisors N).filter (fun d => d < N / d) ∪
        (Nat.divisors N).filter (fun d => N / d < d) := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        have hne := hnsq d hd
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hd, h⟩
        · exact Or.inr ⟨hd, h⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint ((Nat.divisors N).filter (fun d => d < N / d))
        ((Nat.divisors N).filter (fun d => N / d < d)) := by
      rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun d _ => N / d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      have hdvd := Nat.dvd_of_mem_divisors hd.1
      have hdiv_dvd : N / d ∣ N := Nat.div_dvd_of_dvd hdvd
      have hinv : N / (N / d) = d := Nat.div_div_self hdvd hNpos.ne'
      exact ⟨Nat.mem_divisors.mpr ⟨hdiv_dvd, hNpos.ne'⟩, by rw [hinv]; exact hd.2⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      have ha_dvd := Nat.dvd_of_mem_divisors ha.1
      have hb_dvd := Nat.dvd_of_mem_divisors hb.1
      rw [← Nat.div_div_self ha_dvd hNpos.ne', ← Nat.div_div_self hb_dvd hNpos.ne', hab]
    · intro d hd
      rw [Finset.mem_filter] at hd
      have hdvd := Nat.dvd_of_mem_divisors hd.1
      have hdiv_dvd : N / d ∣ N := Nat.div_dvd_of_dvd hdvd
      have hinv : N / (N / d) = d := Nat.div_div_self hdvd hNpos.ne'
      exact ⟨N / d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv_dvd, hNpos.ne'⟩,
        by rw [hinv]; exact hd.2⟩, hinv⟩
    · intro d hd
      have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      exact (Nat.div_div_self hdvd hNpos.ne').symm
  rw [hpair]
  refine Finset.dvd_sum fun d hd => ?_
  have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  have hmod : (d % 8) * ((N / d) % 8) % 8 = 7 := by
    rw [← Nat.mul_mod, hmul, hN]
  have h1 : d % 8 < 8 := Nat.mod_lt d (by decide)
  have h2 : (N / d) % 8 < 8 := Nat.mod_lt (N / d) (by decide)
  have h8 : (d + N / d) % 8 = (d % 8 + (N / d) % 8) % 8 := Nat.add_mod d (N / d) 8
  have hc1 : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
      d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7 := by omega
  rcases hc1 with h | h | h | h | h | h | h | h <;> rw [h] at hmod h8 <;> omega

private lemma two_dvd_sum_divisors_of_not_isSquare {N : ℕ} (hN : Odd N) (hnsq : ¬ IsSquare N) :
    2 ∣ ∑ d ∈ Nat.divisors N, d := by
  have hNpos : 0 < N := by obtain ⟨k, rfl⟩ := hN; omega
  have hnsq' : ∀ d ∈ Nat.divisors N, d ≠ N / d := by
    intro d hd heq
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hmul : d * d = N := by
      have := Nat.mul_div_cancel' hdvd
      rwa [← heq] at this
    exact hnsq ⟨d, hmul.symm⟩
  have hpair : ∑ d ∈ Nat.divisors N, d =
      ∑ d ∈ (Nat.divisors N).filter (fun d => d < N / d), (d + N / d) := by
    have hsplit : (Nat.divisors N) =
        (Nat.divisors N).filter (fun d => d < N / d) ∪
        (Nat.divisors N).filter (fun d => N / d < d) := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        rcases lt_or_gt_of_ne (hnsq' d hd) with h | h
        · exact Or.inl ⟨hd, h⟩
        · exact Or.inr ⟨hd, h⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint ((Nat.divisors N).filter (fun d => d < N / d))
        ((Nat.divisors N).filter (fun d => N / d < d)) := by
      rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun d _ => N / d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      have hdvd := Nat.dvd_of_mem_divisors hd.1
      have hinv : N / (N / d) = d := Nat.div_div_self hdvd hNpos.ne'
      exact ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hNpos.ne'⟩, by rw [hinv]; exact hd.2⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors ha.1) hNpos.ne',
        ← Nat.div_div_self (Nat.dvd_of_mem_divisors hb.1) hNpos.ne', hab]
    · intro d hd
      rw [Finset.mem_filter] at hd
      have hdvd := Nat.dvd_of_mem_divisors hd.1
      have hinv : N / (N / d) = d := Nat.div_div_self hdvd hNpos.ne'
      exact ⟨N / d, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hNpos.ne'⟩,
        by rw [hinv]; exact hd.2⟩, hinv⟩
    · intro d hd
      have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      exact (Nat.div_div_self hdvd hNpos.ne').symm
  rw [hpair]
  refine Finset.dvd_sum fun d hd => ?_
  have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  obtain ⟨r, hr⟩ := hN
  have h1 : d % 2 = 1 := by
    by_contra h0; have : 2 ∣ d := by omega
    have : 2 ∣ N := this.trans hdvd; omega
  have h2 : (N / d) % 2 = 1 := by
    by_contra h0; have : 2 ∣ (N / d) := by omega
    have : 2 ∣ N := this.trans (Nat.div_dvd_of_dvd hdvd); omega
  omega

private lemma dvd_sum_divisors_prime_pow_odd {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (p + 1) ∣ ∑ d ∈ Nat.divisors (p ^ (2 * j + 1)), d := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  change (p + 1) ∣ ∑ i ∈ Finset.range (2 * j + 2), p ^ i
  induction j with
  | zero => simp [Finset.sum_range_succ, add_comm]
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast : (p + 1) ∣ (p ^ (2 * j + 2) + p ^ (2 * j + 2 + 1)) := by
      refine ⟨p ^ (2 * j + 2), ?_⟩; rw [pow_succ]; ring
    rw [add_assoc]
    exact dvd_add ih hlast

private lemma sigmaNo3_mul_three_pow (r N : ℕ) (h3 : ¬ 3 ∣ N) :
    sigmaNo3 (3 ^ r * N) = ∑ d ∈ Nat.divisors N, d := by
  have hN : N ≠ 0 := fun h => h3 (h ▸ dvd_zero 3)
  rw [sigmaNo3, Nat.factorization_mul (pow_ne_zero r (by decide)) hN,
    Finsupp.coe_add, Pi.add_apply, Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd h3, add_zero,
    Nat.mul_div_cancel_left N (pow_pos (by decide) r)]

/-- Quadratic form non-representability: if `(-a*b / p) = -1` and `v_p(N)` is odd,
then `a * x^2 + b * y^2 ≠ N`. -/
private lemma quad_form_ne_of_odd_factorization {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (_ha : 0 < a) (_hb : 0 < b) (hleg : legendreSym p (-(a * b : ℤ)) = -1)
    {N : ℕ} (hN : N ≠ 0) (hodd : Odd (N.factorization p)) (x y : ℤ) :
    (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 ≠ (N : ℤ) := by
  have hp : p.Prime := Fact.out
  -- Strong induction on `N`!
  induction N using Nat.strong_induction_on generalizing x y with
  | ind N ih =>
    intro heq
    have hp_dvd_N : p ∣ N := by
      have hpos : 1 ≤ N.factorization p := by obtain ⟨k, hk⟩ := hodd; omega
      simpa using (hp.pow_dvd_iff_le_factorization hN).mpr hpos
    have hmod : ((a : ZMod p) * (x : ZMod p) ^ 2 + (b : ZMod p) * (y : ZMod p) ^ 2) = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ZMod p) heq
      push_cast at hcast
      rw [hcast, (ZMod.natCast_eq_zero_iff N p).mpr hp_dvd_N]
    have ha_ndvd : ¬ p ∣ a := by
      intro h
      have hz : (((-(a * b : ℤ)) : ℤ) : ZMod p) = 0 := by
        push_cast; rw [(ZMod.natCast_eq_zero_iff a p).mpr h]; ring
      rw [(legendreSym.eq_zero_iff p _).mpr hz] at hleg
      omega
    have hy0 : (y : ZMod p) = 0 := by
      by_contra hynz
      have hsq : ((a : ZMod p) * (x : ZMod p) * (y : ZMod p)⁻¹) ^ 2 =
          (((-(a * b : ℤ)) : ℤ) : ZMod p) := by
        have h1 : (a : ZMod p) * (x : ZMod p) ^ 2 = -((b : ZMod p) * (y : ZMod p) ^ 2) :=
          eq_neg_of_add_eq_zero_left hmod
        have h2 : ((a : ZMod p) * (x : ZMod p)) ^ 2 =
            -(a : ZMod p) * (b : ZMod p) * (y : ZMod p) ^ 2 := by
          calc
            ((a : ZMod p) * (x : ZMod p)) ^ 2 =
              (a : ZMod p) * ((a : ZMod p) * (x : ZMod p) ^ 2) := by
              ring
            _ = (a : ZMod p) * -((b : ZMod p) * (y : ZMod p) ^ 2) := by rw [h1]
            _ = -(a : ZMod p) * (b : ZMod p) * (y : ZMod p) ^ 2 := by ring
        rw [mul_pow, h2]
        have hyinv : (y : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hynz, one_pow]
        calc
          -(a : ZMod p) * (b : ZMod p) * (y : ZMod p) ^ 2 * (y : ZMod p)⁻¹ ^ 2
            = -(a : ZMod p) * (b : ZMod p) * ((y : ZMod p) ^ 2 * (y : ZMod p)⁻¹ ^ 2) := by ring
          _ = -(a : ZMod p) * (b : ZMod p) := by rw [hyinv, mul_one]
          _ = (((-(a * b : ℤ)) : ℤ) : ZMod p) := by push_cast; ring
      have hisSq : IsSquare (((-(a * b : ℤ)) : ℤ) : ZMod p) := ⟨_, by rw [← sq, hsq]⟩
      have hge := legendreSym.eq_one_iff p (by
        intro hz; rw [(legendreSym.eq_zero_iff p _).mpr hz] at hleg; omega)
      rw [hge.mpr hisSq] at hleg
      omega
    have hx0 : (x : ZMod p) = 0 := by
      rw [hy0] at hmod; simp only [zero_pow two_ne_zero, mul_zero, add_zero] at hmod
      rcases mul_eq_zero.mp hmod with ha0 | hx2
      · exact absurd ((ZMod.natCast_eq_zero_iff a p).mp ha0) ha_ndvd
      · exact eq_zero_of_pow_eq_zero hx2
    have hpx : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
    have hpy : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0
    obtain ⟨x', rfl⟩ := hpx
    obtain ⟨y', rfl⟩ := hpy
    have hp2_dvd : p ^ 2 ∣ N := by
      have hz : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) := by
        refine ⟨(a : ℤ) * x' ^ 2 + (b : ℤ) * y' ^ 2, ?_⟩
        push_cast; linarith
      exact Int.natCast_dvd_natCast.mp hz
    set N' := N / p ^ 2
    have hN_eq : N = p ^ 2 * N' := (Nat.mul_div_cancel' hp2_dvd).symm
    have hN'_pos : N' ≠ 0 := fun h => hN (by rw [hN_eq, h, mul_zero])
    have hN'_lt : N' < N := by
      have hp2_gt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt two_ne_zero
      nlinarith [Nat.pos_of_ne_zero hN'_pos]
    have hodd' : Odd (N'.factorization p) := by
      rw [hN_eq, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hN'_pos,
        Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same] at hodd
      obtain ⟨r, hr⟩ := hodd
      exact ⟨r - 1, by omega⟩
    have heq' : (a : ℤ) * x' ^ 2 + (b : ℤ) * y' ^ 2 = (N' : ℤ) := by
      have hp2_ne : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
      apply mul_left_cancel₀ hp2_ne
      calc
        (p : ℤ) ^ 2 * ((a : ℤ) * x' ^ 2 + (b : ℤ) * y' ^ 2)
          = (a : ℤ) * ((p : ℤ) * x') ^ 2 + (b : ℤ) * ((p : ℤ) * y') ^ 2 := by ring
        _ = (N : ℤ) := heq
        _ = (p : ℤ) ^ 2 * (N' : ℤ) := by rw [hN_eq]; push_cast; ring
    exact ih N' hN'_lt hN'_pos hodd' x' y' heq'

/-- Vanishing of `coeff n (f_a * f_b³)` when `a*(6x-1)² + 3*b*(2y+1)² ≠ 24n + a + 3b`. -/
private lemma coeff_f_mul_f_cube_eq_zero {p a b n : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hleg : legendreSym p (-(a * (3 * b) : ℤ)) = -1)
    (hodd : Odd ((24 * n + a + 3 * b).factorization p)) :
    coeff n (𝔣 a * 𝔣 b ^ 3) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  by_contra hne
  have h1 : coeff q.1 (𝔣 a) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : coeff q.2 (𝔣 b ^ 3) ≠ 0 := right_ne_zero_of_mul hne
  rw [qEulerProduct_eq_expand a ha.ne'] at h1
  have ha_dvd : a ∣ q.1 := by
    by_contra hnd; exact h1 (coeff_expand_of_not_dvd a ha.ne' _ hnd)
  obtain ⟨u, hu⟩ := ha_dvd
  rw [hu, coeff_expand_mul] at h1
  have hu_pent : u ∈ Set.range pentagonal := by
    by_contra hnot; exact h1 (coeff_pentagonalSeries_eq_zero _ hnot)
  obtain ⟨x, hx⟩ := hu_pent
  have hq1 : 24 * (q.1 : ℤ) + (a : ℤ) = (a : ℤ) * (6 * x - 1) ^ 2 := by
    have hpm := two_mul_natCast_pentagonal x
    rw [hx] at hpm
    rw [hu]; push_cast; nlinarith
  rw [show 𝔣 b ^ 3 = expand b hb.ne' (𝔣 1 ^ 3) by
    rw [map_pow, expand_qEulerProduct b 1 hb.ne' one_ne_zero, mul_one]] at h2
  have hb_dvd : b ∣ q.2 := by
    by_contra hnd; exact h2 (coeff_expand_of_not_dvd b hb.ne' _ hnd)
  obtain ⟨v, hv⟩ := hb_dvd
  rw [hv, coeff_expand_mul, coeff_f1_cube] at h2
  have hv_tri : ∃ t : ℕ, t * (t + 1) / 2 = v := by
    by_contra hnot
    push Not at hnot
    exact h2 (Finset.sum_eq_zero fun t _ => ite_eq_right (hnot t))
  obtain ⟨t, ht⟩ := hv_tri
  have hq2 : 24 * (q.2 : ℤ) + 3 * (b : ℤ) = (3 * b : ℕ) * (2 * (t : ℤ) + 1) ^ 2 := by
    have htri := two_mul_tri t
    rw [ht] at htri
    zify at htri
    rw [hv]; push_cast; nlinarith
  have hsum := Finset.mem_antidiagonal.mp hq
  have htot : (a : ℤ) * (6 * x - 1) ^ 2 + ((3 * b : ℕ) : ℤ) * (2 * (t : ℤ) + 1) ^ 2 =
      ((24 * n + a + 3 * b : ℕ) : ℤ) := by
    zify at hsum; push_cast at hq2 ⊢; linarith
  exact quad_form_ne_of_odd_factorization ha (by positivity) hleg (by omega) hodd
    (6 * x - 1) (2 * (t : ℤ) + 1) htot

/-- Vanishing of `coeff n (f_a * f_b)` when `a*(6x-1)² + b*(6y-1)² ≠ 24n + a + b`. -/
private lemma coeff_f_mul_f_eq_zero {p a b n : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hleg : legendreSym p (-(a * b : ℤ)) = -1)
    (hodd : Odd ((24 * n + a + b).factorization p)) :
    coeff n (𝔣 a * 𝔣 b) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  by_contra hne
  have h1 : coeff q.1 (𝔣 a) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : coeff q.2 (𝔣 b) ≠ 0 := right_ne_zero_of_mul hne
  rw [qEulerProduct_eq_expand a ha.ne'] at h1
  have ha_dvd : a ∣ q.1 := by
    by_contra hnd; exact h1 (coeff_expand_of_not_dvd a ha.ne' _ hnd)
  obtain ⟨u, hu⟩ := ha_dvd
  rw [hu, coeff_expand_mul] at h1
  obtain ⟨x, hx⟩ : u ∈ Set.range pentagonal := by
    by_contra hnot; exact h1 (coeff_pentagonalSeries_eq_zero _ hnot)
  have hq1 : 24 * (q.1 : ℤ) + (a : ℤ) = (a : ℤ) * (6 * x - 1) ^ 2 := by
    have hpm := two_mul_natCast_pentagonal x
    rw [hx] at hpm
    rw [hu]; push_cast; nlinarith
  rw [qEulerProduct_eq_expand b hb.ne'] at h2
  have hb_dvd : b ∣ q.2 := by
    by_contra hnd; exact h2 (coeff_expand_of_not_dvd b hb.ne' _ hnd)
  obtain ⟨v, hv⟩ := hb_dvd
  rw [hv, coeff_expand_mul] at h2
  obtain ⟨y, hy⟩ : v ∈ Set.range pentagonal := by
    by_contra hnot; exact h2 (coeff_pentagonalSeries_eq_zero _ hnot)
  have hq2 : 24 * (q.2 : ℤ) + (b : ℤ) = (b : ℤ) * (6 * y - 1) ^ 2 := by
    have hpm := two_mul_natCast_pentagonal y
    rw [hy] at hpm
    rw [hv]; push_cast; nlinarith
  have hsum := Finset.mem_antidiagonal.mp hq
  have htot : (a : ℤ) * (6 * x - 1) ^ 2 + (b : ℤ) * (6 * y - 1) ^ 2 =
      ((24 * n + a + b : ℕ) : ℤ) := by
    zify at hsum; push_cast; linarith
  exact quad_form_ne_of_odd_factorization ha hb hleg (by omega) hodd (6 * x - 1) (6 * y - 1) htot

/-- Vanishing of `coeff n (f_a³ * f_b³)` when `a*(2x+1)² + b*(2y+1)² ≠ 8n + a + b`. -/
private lemma coeff_f_cube_mul_f_cube_eq_zero {p a b n : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hleg : legendreSym p (-(a * b : ℤ)) = -1)
    (hodd : Odd ((8 * n + a + b).factorization p)) :
    coeff n (𝔣 a ^ 3 * 𝔣 b ^ 3) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  by_contra hne
  have h1 : coeff q.1 (𝔣 a ^ 3) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : coeff q.2 (𝔣 b ^ 3) ≠ 0 := right_ne_zero_of_mul hne
  rw [show 𝔣 a ^ 3 = expand a ha.ne' (𝔣 1 ^ 3) by
    rw [map_pow, expand_qEulerProduct a 1 ha.ne' one_ne_zero, mul_one]] at h1
  have ha_dvd : a ∣ q.1 := by
    by_contra hnd; exact h1 (coeff_expand_of_not_dvd a ha.ne' _ hnd)
  obtain ⟨u, hu⟩ := ha_dvd
  rw [hu, coeff_expand_mul, coeff_f1_cube] at h1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s * (s + 1) / 2 = u := by
    by_contra hnot; push Not at hnot
    exact h1 (Finset.sum_eq_zero fun s _ => ite_eq_right (hnot s))
  have hq1 : 8 * (q.1 : ℤ) + (a : ℤ) = (a : ℤ) * (2 * (s : ℤ) + 1) ^ 2 := by
    have htri := two_mul_tri s
    rw [hs] at htri
    zify at htri
    rw [hu]; push_cast; nlinarith
  rw [show 𝔣 b ^ 3 = expand b hb.ne' (𝔣 1 ^ 3) by
    rw [map_pow, expand_qEulerProduct b 1 hb.ne' one_ne_zero, mul_one]] at h2
  have hb_dvd : b ∣ q.2 := by
    by_contra hnd; exact h2 (coeff_expand_of_not_dvd b hb.ne' _ hnd)
  obtain ⟨v, hv⟩ := hb_dvd
  rw [hv, coeff_expand_mul, coeff_f1_cube] at h2
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t * (t + 1) / 2 = v := by
    by_contra hnot; push Not at hnot
    exact h2 (Finset.sum_eq_zero fun t _ => ite_eq_right (hnot t))
  have hq2 : 8 * (q.2 : ℤ) + (b : ℤ) = (b : ℤ) * (2 * (t : ℤ) + 1) ^ 2 := by
    have htri := two_mul_tri t
    rw [ht] at htri
    zify at htri
    rw [hv]; push_cast; nlinarith
  have hsum := Finset.mem_antidiagonal.mp hq
  have htot : (a : ℤ) * (2 * (s : ℤ) + 1) ^ 2 + (b : ℤ) * (2 * (t : ℤ) + 1) ^ 2 =
      ((8 * n + a + b : ℕ) : ℤ) := by
    zify at hsum; push_cast; linarith
  exact quad_form_ne_of_odd_factorization ha hb hleg (by omega) hodd
    (2 * (s : ℤ) + 1) (2 * (t : ℤ) + 1) htot

/-- 2-dissection of `f₁ * f₃³ * f₈` mod 2:
`evenPart (f₁ f₃³ f₈) ≡ f₁ f₈ (mod 2)` and `oddPart (f₁ f₃³ f₈) ≡ f₁³ f₆³ (mod 2)`. -/
private lemma f1_f3_cube_f8_two_dissection_mod2 :
    psModEq 2 (evenPart (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8)) (𝔣 1 * 𝔣 8) ∧
    psModEq 2 (oddPart (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8)) (𝔣 1 ^ 3 * 𝔣 6 ^ 3) := by
  set M0 := 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 8 ^ 2 * 𝔣 12 ^ 2 * 𝔣 24 ^ 2
  set M1 := 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 3 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 12 ^ 2
  have hM0 : expand 2 two_ne_zero M1 = M0 := by
    simp only [M0, M1, map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero (by decide),
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_qEulerProduct 2 6 two_ne_zero (by decide),
      expand_qEulerProduct 2 12 two_ne_zero (by decide)]
  have h2dis : psModEq 2 (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8 * M0)
      (expand 2 two_ne_zero (𝔣 3 * 𝔣 4 * 𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 ^ 6) +
        X * expand 2 two_ne_zero (𝔣 3 * 𝔣 4 * 𝔣 2 ^ 6 * 𝔣 3 ^ 2 * 𝔣 12 ^ 4)) := by
    have h36 := psModEq_qEuler_two 3 (by decide)
    have h1 : psModEq 2 (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8 * M0) (𝔣 1 * 𝔣 3 * 𝔣 6 * 𝔣 8 * M0) := by
      have hm := psModEq_mul (psModEq_refl 2 (𝔣 1 * 𝔣 3 * 𝔣 8 * M0)) h36
      refine psModEq_trans (psModEq_of_eq ?_) (psModEq_trans hm (psModEq_of_eq ?_)) <;> ring
    have hf13 := f1_mul_f3_two_dissection
    have hneg : psModEq 2 (-(𝔣 6 * 𝔣 8 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4))
        (𝔣 6 * 𝔣 8 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) := by
      have hd : -(𝔣 6 * 𝔣 8 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) -
          𝔣 6 * 𝔣 8 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4 =
          C 2 * (-(𝔣 6 * 𝔣 8 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4)) := by
        rw [map_ofNat C 2]; ring
      intro m
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← map_sub, hd, coeff_C_mul]; omega
    refine psModEq_trans h1 (psModEq_trans (psModEq_of_eq ?_)
      (psModEq_trans (psModEq_add (psModEq_refl 2 (𝔣 6 * 𝔣 8 * 𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6)) hneg)
        (psModEq_of_eq ?_)))
    · calc
        𝔣 1 * 𝔣 3 * 𝔣 6 * 𝔣 8 * M0
          = 𝔣 6 * 𝔣 8 * (𝔣 1 * 𝔣 3 * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 8 ^ 2 * 𝔣 12 ^ 2 * 𝔣 24 ^ 2) := by
              dsimp [M0]; ring
        _ = 𝔣 6 * 𝔣 8 * (𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 - X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) := by
              rw [hf13]
        _ = 𝔣 6 * 𝔣 8 * 𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 +
              (-(𝔣 6 * 𝔣 8 * X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4)) := by ring
    · simp only [map_mul, map_pow,
        expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
        expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
        expand_qEulerProduct 2 3 two_ne_zero (by decide),
        expand_qEulerProduct 2 4 two_ne_zero (by decide),
        expand_qEulerProduct 2 6 two_ne_zero (by decide),
        expand_qEulerProduct 2 12 two_ne_zero (by decide)]
      ring
  have hUM1 : IsUnit M1 :=
    (((((isUnit_qEulerProduct le_rfl).mul ((isUnit_qEulerProduct (by decide)).pow 2)).mul
      (isUnit_qEulerProduct (by decide))).mul ((isUnit_qEulerProduct (by decide)).pow 2)).mul
      ((isUnit_qEulerProduct (by decide)).pow 2)).mul ((isUnit_qEulerProduct (by decide)).pow 2)
  constructor
  · apply psModEq_cancel_unit_right hUM1
    have hL : evenPart (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8 * M0) = evenPart (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) * M1 := by
      rw [← hM0]; exact evenPart_mul_expand2 _ _
    rw [← hL]
    have hstep := psModEq_evenPart_of_decomp h2dis
    -- Mod 2: `f₁² f₃ f₄⁵ f₆⁶ ≡ (f₁ f₈) * M1`!
    -- Since `f₄² ≡ f₈` and `f₄ ≡ f₂²` and `f₆⁴ ≡ f₁₂²`, exact match!
    have h24 := psModEq_symm (psModEq_qEuler_two 2 (by decide))
    have h48 := psModEq_qEuler_two 4 (by decide)
    have h612 := psModEq_pow (psModEq_qEuler_two 6 (by decide)) 2
    have hm := psModEq_mul (psModEq_mul (psModEq_refl 2 (𝔣 1 ^ 2 * 𝔣 3 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2)) h24)
      (psModEq_mul h48 h612)
    refine psModEq_trans hstep (psModEq_trans (psModEq_of_eq ?_)
      (psModEq_trans hm (psModEq_of_eq ?_))) <;> (dsimp [M1]; ring)
  · apply psModEq_cancel_unit_right hUM1
    have hL : oddPart (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8 * M0) = oddPart (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) * M1 := by
      rw [← hM0]; exact oddPart_mul_expand2 _ _
    rw [← hL]
    have hstep := psModEq_oddPart_of_decomp h2dis
    -- Mod 2: `f₂⁶ f₃³ f₄ f₁₂⁴ ≡ (f₁³ f₆³) * M1`!
    -- Since `f₂⁴ = f₂² * f₂² ≡ f₁⁴ * f₄`, `f₃² ≡ f₆`, `f₁₂² ≡ f₆⁴`:
    -- LHS = f₂² * f₂² * f₂² * f₃ * f₃² * f₄ * f₁₂² * f₁₂² ≡ f₁⁴ * f₂² * f₃ * f₄² * f₆⁵ * f₁₂²!
    have h12 := psModEq_pow (psModEq_symm (psModEq_qEuler_two 1 le_rfl)) 2
    have h24 := psModEq_qEuler_two 2 (by decide)
    have h36 := psModEq_qEuler_two 3 (by decide)
    have h612 := psModEq_pow (psModEq_symm (psModEq_qEuler_two 6 (by decide))) 2
    have hm := psModEq_mul (psModEq_mul
      (psModEq_mul (psModEq_refl 2 (𝔣 2 ^ 2 * 𝔣 3 * 𝔣 4 * 𝔣 12 ^ 2)) h12)
      h24) (psModEq_mul h36 h612)
    refine psModEq_trans hstep (psModEq_trans (psModEq_of_eq ?_)
      (psModEq_trans hm (psModEq_of_eq ?_))) <;> (dsimp [M1]; ring)

/-- Iterating `G33_162m121_mod16` gives
`bped_{3,3}(81^α*(18m+13)+(81^α-1)/2) ≡ bped_{3,3}(18m+13)` mod 16. -/
private lemma G33_18m13_iter_81 (m α : ℕ) :
    overpartitionPairEvenDistinct 3 3 (81 ^ α * (18 * m + 13) + (81 ^ α - 1) / 2) ≡
      overpartitionPairEvenDistinct 3 3 (18 * m + 13) [ZMOD 16] := by
  induction α generalizing m with
  | zero => simp
  | succ α ih =>
    have h1 := G33_162m121_mod16 m
    have h2 := G33_162m121_mod16 (9 * m + 6)
    have hstep : overpartitionPairEvenDistinct 3 3 (18 * (81 * m + 60) + 13) ≡
        overpartitionPairEvenDistinct 3 3 (18 * m + 13) [ZMOD 16] := by
      have e1 : 162 * (9 * m + 6) + 121 = 18 * (81 * m + 60) + 13 := by ring
      have e2 : 18 * (9 * m + 6) + 13 = 162 * m + 121 := by ring
      rw [e1, e2] at h2
      exact h2.trans h1
    have hih := ih (81 * m + 60)
    have harg : 81 ^ (α + 1) * (18 * m + 13) + (81 ^ (α + 1) - 1) / 2 =
        81 ^ α * (18 * (81 * m + 60) + 13) + (81 ^ α - 1) / 2 := by
      have hodd1 : 2 ∣ (81 ^ α - 1) := by
        have h : 81 ^ α % 2 = 1 := by
          rw [Nat.pow_mod]; norm_num
        have hpos : 1 ≤ 81 ^ α := Nat.one_le_pow α 81 (by decide)
        omega
      have hodd2 : 2 ∣ (81 ^ (α + 1) - 1) := by
        have h : 81 ^ (α + 1) % 2 = 1 := by
          rw [Nat.pow_mod]; norm_num
        have hpos : 1 ≤ 81 ^ (α + 1) := Nat.one_le_pow (α + 1) 81 (by decide)
        omega
      obtain ⟨c1, hc1⟩ := hodd1
      obtain ⟨c2, hc2⟩ := hodd2
      have hpos1 : 1 ≤ 81 ^ α := Nat.one_le_pow α 81 (by decide)
      have hpos2 : 1 ≤ 81 ^ (α + 1) := Nat.one_le_pow (α + 1) 81 (by decide)
      have hpow : 81 ^ (α + 1) = 81 ^ α * 81 := pow_succ 81 α
      have hdiv1 : (81 ^ α - 1) / 2 = c1 := by omega
      have hdiv2 : (81 ^ (α + 1) - 1) / 2 = c2 := by omega
      rw [hdiv1, hdiv2]
      have h81 : 81 ^ α = 2 * c1 + 1 := by omega
      have hc2_eq : c2 = 81 * c1 + 40 := by omega
      rw [hc2_eq, hpow, h81]
      ring
    rw [harg]
    exact hih.trans hstep

private lemma sq_mod_24_eq_one {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p ^ 2 % 24 = 1 := by
  have h2 : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hmod : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  rcases hmod with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]

private lemma even_pow_mod_24_eq_one {a : ℕ} (ha : a ^ 2 % 24 = 1) (k : ℕ) :
    a ^ (2 * k) % 24 = 1 := by
  rw [pow_mul, Nat.pow_mod, ha]; norm_num

private lemma odd_pow_mod_two {a : ℕ} (ha : a % 2 = 1) (k : ℕ) : a ^ k % 2 = 1 := by
  rw [Nat.pow_mod, ha]; norm_num

private lemma odd_mul_mod_two {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

private lemma eight_mul_mod16_zero_of_mod2_zero {x : ℤ} (h : x ≡ 0 [ZMOD 2]) :
    (8 : ℤ) * x ≡ 0 [ZMOD 16] := by
  obtain ⟨c, hc⟩ := Int.modEq_zero_iff_dvd.mp h
  exact Int.modEq_zero_iff_dvd.mpr ⟨c, by linarith⟩

private lemma legendre_mul_sq_eq {p : ℕ} [Fact p.Prime] {a b : ℤ} (hb : (b : ZMod p) ≠ 0) :
    legendreSym p (a * b ^ 2) = legendreSym p a := by
  rw [legendreSym.mul, sq, legendreSym.mul, ← sq, legendreSym.sq_one p hb, mul_one]

private lemma mod_eight_of_legendre_neg_two {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-2) = -1) : p % 8 = 5 ∨ p % 8 = 7 := by
  have hχ := legendreSym.at_neg_two (p := p) (by omega)
  rw [hleg] at hχ
  have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have := (Fact.out : p.Prime).eq_two_or_odd; omega
  rcases hmod with h | h | h | h
  · exfalso; have hz : (p : ZMod 8) = 1 := by rw [← ZMod.natCast_mod, h]; rfl
    rw [hz] at hχ; revert hχ; decide
  · exfalso; have hz : (p : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, h]; rfl
    rw [hz] at hχ; revert hχ; decide
  · exact Or.inl h
  · exact Or.inr h

private lemma mod_four_of_legendre_neg_one {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-1) = -1) : p % 4 = 3 := by
  have hχ := legendreSym.at_neg_one (p := p) (by omega)
  rw [hleg] at hχ
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have := (Fact.out : p.Prime).eq_two_or_odd; omega
  rcases hmod with h | h
  · exfalso; have hz : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h]; rfl
    rw [hz] at hχ; revert hχ; decide
  · exact h

private lemma mod_three_of_legendre_neg_three {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) : p % 3 = 2 := by
  have hp_prime : p.Prime := Fact.out
  have h3 : ¬ 3 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp_prime).mp h with h1 | h1 <;> omega
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod3 with h1 | h2
  · exfalso
    have hrec := legendreSym.quadratic_reciprocity (p := p) (q := 3) (by omega) (by decide)
    have hneg := legendreSym.at_neg_one (p := p) (by omega)
    have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
      rw [show (-3 : ℤ) = (-1) * 3 by norm_num, legendreSym.mul]
    have h3p : legendreSym 3 p = 1 := by
      have hcast : (p : ZMod 3) = (1 : ZMod 3) := by
        rw [← ZMod.natCast_mod, h1]; rfl
      rw [legendreSym.eq_one_iff 3 (by rw [Int.cast_natCast, hcast]; decide)]
      exact ⟨1, by rw [Int.cast_natCast, hcast]; ring⟩
    rw [hmul, hneg] at hleg
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by have := hp_prime.eq_two_or_odd; omega
    rcases hmod4 with h4 | h4
    · have hz : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h4]; rfl
      have hev : Even (p / 2) := ⟨p / 4, by omega⟩
      rw [hz] at hleg
      have hχ1 : ZMod.χ₄ 1 = 1 := by decide
      rw [hχ1, one_mul] at hleg
      have hrec' := hrec (by omega)
      rw [h3p, one_mul, show p / 2 * (3 / 2) = p / 2 by omega, hev.neg_one_pow,
        Nat.cast_ofNat] at hrec'
      omega
    · have hz : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h4]; rfl
      have hodd : Odd (p / 2) := ⟨p / 4, by omega⟩
      rw [hz] at hleg
      have hχ3 : ZMod.χ₄ 3 = -1 := by decide
      rw [hχ3] at hleg
      have hrec' := hrec (by omega)
      rw [h3p, one_mul, show p / 2 * (3 / 2) = p / 2 by omega, hodd.neg_one_pow,
        Nat.cast_ofNat] at hrec'
      omega
  · exact h2

private lemma coeff_X_f12_cube_eq_zero_of_odd_factorization {p K : ℕ} (hp5 : 5 ≤ p)
    (hodd : Odd ((2 * K + 1).factorization p)) :
    coeff K (X * 𝔣 12 ^ 3) = 0 := by
  cases K with
  | zero => simp
  | succ r =>
    rw [coeff_succ_X_mul, show 𝔣 12 ^ 3 = expand 12 (by decide) (𝔣 1 ^ 3) by
      rw [map_pow, expand_qEulerProduct 12 1 (by decide) one_ne_zero, mul_one]]
    by_cases h12 : 12 ∣ r
    · obtain ⟨s, rfl⟩ := h12
      rw [coeff_expand_mul, coeff_f1_cube]
      refine Finset.sum_eq_zero fun t _ => ite_eq_right fun ht => ?_
      have htri := two_mul_tri t
      have hsq : 2 * (12 * s + 1) + 1 = 3 * (2 * t + 1) ^ 2 := by
        rw [ht] at htri; nlinarith
      rw [hsq, Nat.factorization_mul (by decide) (by positivity),
        Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun h => by
          have := Nat.le_of_dvd (by decide) h; omega), zero_add,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hodd
      obtain ⟨j, hj⟩ := hodd; omega
    · exact coeff_expand_of_not_dvd 12 (by decide) _ h12

end OverpartitionPairsEvenPartsDistinct

/-! ### Section 6: The 6 main theorems (Paksok–Saikia Theorems 1–6) -/

open OverpartitionPairsEvenPartsDistinct

local notation "𝔣" => qEulerProduct

/-- **Paksok–Saikia congruences for $[3, 3]$-overpartition pairs (Theorem 1).** Let
$\mathrm{bped}_{j,k}(n)$ be the number of $[j, k]$-overpartition pairs of $n$ with even parts
distinct. Let $p > 5$ be a prime with Legendre symbol $\left(\frac{-6}{p}\right) = -1$, and let
$k, m, \alpha, \beta$ be natural numbers with $p \nmid m$. Then
$\mathrm{bped}_{3,3}\bigl(4 \cdot 3^{4\alpha+3} \cdot 5^{2\beta} p^{2k+1} m +
(7 \cdot 3^{4\alpha+2} \cdot 5^{2\beta} p^{2k+2} - 1)/2\bigr) \equiv 0 \pmod{16}$ and
$\mathrm{bped}_{3,3}\bigl(12 \cdot 5^{2\beta} p^{2k+1} m +
(7 \cdot 5^{2\beta} p^{2k+2} - 1)/2\bigr) \equiv 0 \pmod{8}$.

The paper prints $p^{2\alpha+2}$ in place of $p^{2k+2}$ in both congruences (its (6) and (7)); its
proof substitutes $n = p^{2k+1} m + 7(p^{2k+2} - 1)/24$, which gives $p^{2k+2}$, and the printed
exponent fails: at $p = 13$, $k = 1$, $\alpha = \beta = 0$, $m = 2$ the printed argument of the
second congruence is $53319$, and $\mathrm{bped}_{3,3}(53319) \equiv 4 \pmod{8}$.

Source: Adam Paksok and Nipen Saikia, *New Congruences for `[j, k]`-Overpartition Pairs with Even
Parts Distinct*, INTEGERS 26 (2026), Article A118, Theorem 1
(`integers-2026-A118-thm-1`). -/
public theorem overpartitionPairEvenDistinct_three_three_congr_neg_six
    (p : ℕ) [Fact p.Prime] (hp : 5 < p) (hleg : legendreSym p (-6) = -1)
    (k m α β : ℕ) (hm : ¬ p ∣ m) :
    (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 3
        (4 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
          (7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2) ∧
      (8 : ℤ) ∣ overpartitionPairEvenDistinct 3 3
        (12 * 5 ^ (2 * β) * p ^ (2 * k + 1) * m + (7 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2) := by
  have hp_prime : p.Prime := Fact.out
  have hp24 : p ^ 2 % 24 = 1 := sq_mod_24_eq_one hp_prime (by omega)
  have h5_24 : 5 ^ (2 * β) % 24 = 1 := even_pow_mod_24_eq_one (by decide) β
  have hp2k2_24 : p ^ (2 * k + 2) % 24 = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact even_pow_mod_24_eq_one hp24 (k + 1)
  have hbase_mod : (7 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 7) % 24 = 0 := by
    have h1 : 7 * 5 ^ (2 * β) * p ^ (2 * k + 2) % 24 = 7 := by
      rw [Nat.mul_mod (7 * 5 ^ (2 * β)), Nat.mul_mod 7, h5_24, hp2k2_24]
    have hge : 7 ≤ 7 * 5 ^ (2 * β) * p ^ (2 * k + 2) := by
      have hpos : 0 < 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        mul_pos (pow_pos (by decide) _) (pow_pos hp_prime.pos _)
      nlinarith
    omega
  set n0 := 5 ^ (2 * β) * p ^ (2 * k + 1) * m + (7 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 7) / 24
  have hn0_eq : 24 * n0 + 7 = 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 7 * p) := by
    have hge : 7 ≤ 7 * 5 ^ (2 * β) * p ^ (2 * k + 2) := by
      have hpos : 0 < 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        mul_pos (pow_pos (by decide) _) (pow_pos hp_prime.pos _)
      nlinarith
    have hdvd : 24 ∣ (7 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 7) := Nat.dvd_of_mod_eq_zero hbase_mod
    have hmul := Nat.mul_div_cancel' hdvd
    have hsub := Nat.sub_add_cancel hge
    have hpow : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
    dsimp [n0]
    rw [mul_add, hmul, add_assoc, hsub, hpow]
    ring
  have hodd_n0 : Odd ((24 * n0 + 7).factorization p) := by
    rw [hn0_eq, show 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 7 * p) =
      1 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 7 * p) by ring]
    exact factorization_odd_of_form hp_prime (by
      intro h; exact hp_prime.not_dvd_one h) (by decide) (by
      intro h
      have : p ∣ 2 * 2 * 2 * 3 := by simpa using h
      have h23 : p = 2 ∨ p = 3 := by
        rcases hp_prime.dvd_mul.mp this with h1 | h3
        · rcases hp_prime.dvd_mul.mp h1 with h1' | h2
          · rcases hp_prime.dvd_mul.mp h1' with h2' | h2'
            · left; exact (Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp_prime.ne_one
            · left; exact (Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp_prime.ne_one
          · left; exact (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp_prime.ne_one
        · right; exact (Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp_prime.ne_one
      omega) hm
  constructor
  · -- Part 1: `16 ∣ G33[81^α * (18*(6*n0+1)+13) + (81^α - 1)/2]`!
    have harg : 4 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
        (7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2 =
        81 ^ α * (18 * (6 * n0 + 1) + 13) + (81 ^ α - 1) / 2 := by
      have h3_1 : 3 ^ (4 * α + 3) = 27 * 81 ^ α := by
        rw [pow_add, pow_mul]; ring
      have h3_2 : 3 ^ (4 * α + 2) = 9 * 81 ^ α := by
        rw [pow_add, pow_mul]; ring
      have hoddA : 2 ∣ (7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) := by
        have hpos : 1 ≤ 7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
        have hmod : 7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) % 2 = 1 :=
          odd_mul_mod_two
            (odd_mul_mod_two (odd_mul_mod_two (by decide) (odd_pow_mod_two (by decide) _))
            (odd_pow_mod_two (by decide) _)) (odd_pow_mod_two hp2 _)
        omega
      have hoddB : 2 ∣ (81 ^ α - 1) := by
        have hpos : 1 ≤ 81 ^ α := Nat.one_le_pow α 81 (by decide)
        have hmod : 81 ^ α % 2 = 1 := odd_pow_mod_two (by decide) α
        omega
      have hposA : 1 ≤ 7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hposB : 1 ≤ 81 ^ α := Nat.one_le_pow α 81 (by decide)
      have hpow : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
      apply Nat.eq_of_mul_eq_mul_left two_pos
      rw [mul_add, mul_add, Nat.mul_div_cancel' hoddA, Nat.mul_div_cancel' hoddB]
      zify [hposA, hposB]
      have hn0Z := congrArg (Nat.cast : ℕ → ℤ) hn0_eq
      have h31Z := congrArg (Nat.cast : ℕ → ℤ) h3_1
      have h32Z := congrArg (Nat.cast : ℕ → ℤ) h3_2
      have hpowZ := congrArg (Nat.cast : ℕ → ℤ) hpow
      push_cast at hn0Z h31Z h32Z hpowZ ⊢
      rw [h31Z, h32Z, hpowZ]
      linear_combination -9 * (81 : ℤ) ^ α * hn0Z
    rw [harg]
    have h1 := G33_18m13_iter_81 (6 * n0 + 1) α
    have h2 := G33_18m13_mod16 (6 * n0 + 1)
    rw [coeff_mod3Part, coeff_mod3Part, coeff_oddPart,
      show 2 * (3 * (3 * (6 * n0 + 1) + 2) + 0) + 1 = 18 * (6 * n0 + 1) + 13 by ring] at h2
    have h3 : coeff (6 * n0 + 1)
        (10 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 + 8 * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) ≡ 0 [ZMOD 16] := by
      rw [map_add, show (10 : ℤ⟦X⟧) * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 =
          C 10 * expand 3 (by decide) (𝔣 1 ^ 2 * 𝔣 2 ^ 2) by
        rw [map_ofNat C 10]
        simp only [map_mul, map_pow, expand_qEulerProduct 3 1 (by decide) one_ne_zero,
          expand_qEulerProduct 3 2 (by decide) two_ne_zero]; ring,
        coeff_C_mul, coeff_expand_of_not_dvd 3 (by decide) _ (by omega), mul_zero, zero_add,
        show (8 : ℤ⟦X⟧) * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8 = C 8 * (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) by
        rw [map_ofNat C 8]; ring, coeff_C_mul]
      have hodd2 := f1_f3_cube_f8_two_dissection_mod2.2 (3 * n0)
      rw [coeff_oddPart, show 2 * (3 * n0) + 1 = 6 * n0 + 1 by ring] at hodd2
      have hzero : coeff (3 * n0) (𝔣 1 ^ 3 * 𝔣 6 ^ 3) = 0 := by
        refine coeff_f_cube_mul_f_cube_eq_zero (p := p) one_pos (by decide) (by simpa using hleg) ?_
        simpa [show 8 * (3 * n0) + 1 + 6 = 24 * n0 + 7 by ring] using hodd_n0
      rw [hzero] at hodd2
      exact eight_mul_mod16_zero_of_mod2_zero hodd2
    exact Int.modEq_zero_iff_dvd.mp ((h1.trans h2).trans h3)
  · -- Part 2: `8 ∣ G33[12*n0 + 3]`!
    have harg : 12 * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
        (7 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2 = 12 * n0 + 3 := by
      have hoddA : 2 ∣ (7 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) := by
        have hpos : 1 ≤ 7 * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
        have hmod : 7 * 5 ^ (2 * β) * p ^ (2 * k + 2) % 2 = 1 :=
          odd_mul_mod_two (odd_mul_mod_two (by decide) (odd_pow_mod_two (by decide) _))
            (odd_pow_mod_two hp2 _)
        omega
      have hposA : 1 ≤ 7 * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hpow : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
      apply Nat.eq_of_mul_eq_mul_left two_pos
      rw [mul_add, Nat.mul_div_cancel' hoddA]
      zify [hposA]
      have hn0Z := congrArg (Nat.cast : ℕ → ℤ) hn0_eq
      have hpowZ := congrArg (Nat.cast : ℕ → ℤ) hpow
      push_cast at hn0Z hpowZ ⊢
      rw [hpowZ]
      linear_combination -hn0Z
    rw [harg]
    have h1 := (G33_12n3_and_12n9_mod8 n0).1
    have hzero : coeff n0 (𝔣 1 * 𝔣 2 ^ 3) = 0 :=
      coeff_f_mul_f_cube_eq_zero (p := p) one_pos (by decide) (by simpa using hleg) hodd_n0
    rw [hzero, mul_zero] at h1
    exact Int.modEq_zero_iff_dvd.mp h1

/-- **Paksok–Saikia congruences for $[3, 3]$- and $[3, 6]$-overpartition pairs (Theorem 2).** Let
$\mathrm{bped}_{j,k}(n)$ be the number of $[j, k]$-overpartition pairs of $n$ with even parts
distinct. Let $p \ge 5$ be a prime with Legendre symbol $\left(\frac{-2}{p}\right) = -1$, and let
$k, m, \alpha, \beta$ be natural numbers with $p \nmid m$. Then
$\mathrm{bped}_{3,3}\bigl(4 \cdot 3^{4\alpha+3} \cdot 5^{2\beta} p^{2k+1} m +
(11 \cdot 3^{4\alpha+2} \cdot 5^{2\beta} p^{2k+2} - 1)/2\bigr) \equiv 0 \pmod{16}$,
$\mathrm{bped}_{3,3}\bigl(12 \cdot 5^{2\beta} p^{2k+1} m +
(11 \cdot 5^{2\beta} p^{2k+2} - 1)/2\bigr) \equiv 0 \pmod{4}$,
$\mathrm{bped}_{3,6}\bigl(3^{4\alpha+2} \cdot 5^{2\beta} p^{2k+1} (24m + 11p)\bigr) \equiv 0
\pmod{32}$ and
$\mathrm{bped}_{3,6}\bigl(3 \cdot 5^{2\beta} p^{2k+1} (24m + 11p)\bigr) \equiv 0 \pmod{32}$.

The paper prints $p^{2\alpha+2}$ in place of $p^{2k+2}$ in the first two congruences (its (10) and
(11)); the substitution in its proof gives $p^{2k+2}$, and the printed exponent fails: at $p = 5$,
$k = 1$, $\alpha = \beta = 0$, $m = 1$ the printed arguments are $14737$ and $1637$, and
$\mathrm{bped}_{3,3}(14737) \equiv 8 \pmod{16}$, $\mathrm{bped}_{3,3}(1637) \equiv 2 \pmod{4}$.

Source: Adam Paksok and Nipen Saikia, *New Congruences for `[j, k]`-Overpartition Pairs with Even
Parts Distinct*, INTEGERS 26 (2026), Article A118, Theorem 2
(`integers-2026-A118-thm-2`). -/
public theorem overpartitionPairEvenDistinct_congr_neg_two_eleven
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hleg : legendreSym p (-2) = -1)
    (k m α β : ℕ) (hm : ¬ p ∣ m) :
    (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 3
        (4 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
          (11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2) ∧
      (4 : ℤ) ∣ overpartitionPairEvenDistinct 3 3
        (12 * 5 ^ (2 * β) * p ^ (2 * k + 1) * m + (11 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2) ∧
      (32 : ℤ) ∣ overpartitionPairEvenDistinct 3 6
        (3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p)) ∧
      (32 : ℤ) ∣ overpartitionPairEvenDistinct 3 6
        (3 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp24 : p ^ 2 % 24 = 1 := sq_mod_24_eq_one hp_prime hp
  have h5_24 : 5 ^ (2 * β) % 24 = 1 := even_pow_mod_24_eq_one (by decide) β
  have hp2k2_24 : p ^ (2 * k + 2) % 24 = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact even_pow_mod_24_eq_one hp24 (k + 1)
  have hbase_mod : (11 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 11) % 24 = 0 := by
    have h1 : 11 * 5 ^ (2 * β) * p ^ (2 * k + 2) % 24 = 11 := by
      rw [Nat.mul_mod (11 * 5 ^ (2 * β)), Nat.mul_mod 11, h5_24, hp2k2_24]
    have hge : 11 ≤ 11 * 5 ^ (2 * β) * p ^ (2 * k + 2) := by
      have hpos : 0 < 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        mul_pos (pow_pos (by decide) _) (pow_pos hp_prime.pos _)
      nlinarith
    omega
  set n0 := 5 ^ (2 * β) * p ^ (2 * k + 1) * m + (11 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 11) / 24
  have hn0_eq : 24 * n0 + 11 = 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p) := by
    have hge : 11 ≤ 11 * 5 ^ (2 * β) * p ^ (2 * k + 2) := by
      have hpos : 0 < 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        mul_pos (pow_pos (by decide) _) (pow_pos hp_prime.pos _)
      nlinarith
    have hdvd : 24 ∣ (11 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 11) := Nat.dvd_of_mod_eq_zero hbase_mod
    have hmul := Nat.mul_div_cancel' hdvd
    have hsub := Nat.sub_add_cancel hge
    have hpow : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
    dsimp [n0]
    rw [mul_add, hmul, add_assoc, hsub, hpow]
    ring
  have hp_ndvd_24 : ¬ p ∣ 24 := by
    intro h
    have : p ∣ 2 * 2 * 2 * 3 := by simpa using h
    have h23 : p = 2 ∨ p = 3 := by
      rcases hp_prime.dvd_mul.mp this with h1 | h3
      · rcases hp_prime.dvd_mul.mp h1 with h1' | h2
        · rcases hp_prime.dvd_mul.mp h1' with h2' | h2'
          · left; exact (Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp_prime.ne_one
          · left; exact (Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp_prime.ne_one
        · left; exact (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp_prime.ne_one
      · right; exact (Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp_prime.ne_one
    omega
  have hodd_n0 : Odd ((24 * n0 + 11).factorization p) := by
    rw [hn0_eq, show 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p) =
      1 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p) by ring]
    exact factorization_odd_of_form hp_prime
      (fun h => hp_prime.not_dvd_one h) (by decide) hp_ndvd_24 hm
  have hleg8 : legendreSym p (-8) = -1 := by
    rw [show (-8 : ℤ) = (-2) * (2 : ℤ) ^ 2 by norm_num, legendre_mul_sq_eq (by
      intro h; have : p ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h |> Int.ofNat_dvd.mp
      have := Nat.le_of_dvd (by decide) this; omega)]
    exact hleg
  have hleg18 : legendreSym p (-18) = -1 := by
    rw [show (-18 : ℤ) = (-2) * (3 : ℤ) ^ 2 by norm_num, legendre_mul_sq_eq (by
      intro h; have : p ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h |> Int.ofNat_dvd.mp
      have := Nat.le_of_dvd (by decide) this; omega)]
    exact hleg
  have hp_mod8 : p % 8 = 5 ∨ p % 8 = 7 := mod_eight_of_legendre_neg_two hp hleg
  have h8_dvd_sigma : ∀ r : ℕ,
      8 ∣ sigmaNo3 (3 ^ r * (5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p))) := by
    intro r
    have h3_ndvd : ¬ 3 ∣ (5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p)) := by
      intro h
      rcases Nat.prime_three.dvd_mul.mp h with h1 | h2
      · rcases Nat.prime_three.dvd_mul.mp h1 with h5 | hp3
        · have := Nat.prime_three.dvd_of_dvd_pow h5; omega
        · have := Nat.prime_three.dvd_of_dvd_pow hp3
          rcases (Nat.dvd_prime hp_prime).mp this with h' | h' <;> omega
      · have : 3 ∣ 11 * p := (Nat.dvd_add_right ⟨8 * m, by ring⟩).mp h2
        rcases Nat.prime_three.dvd_mul.mp this with h11 | hp3
        · omega
        · rcases (Nat.dvd_prime hp_prime).mp hp3 with h' | h' <;> omega
    rw [sigmaNo3_mul_three_pow r _ h3_ndvd]
    set N := 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p)
    have hN_pos : N ≠ 0 := by
      have : 0 < 24 * m + 11 * p := by omega
      positivity
    set e := N.factorization p
    have he_odd : Odd e := by dsimp [e]; rwa [← hn0_eq]
    have hdvd : p ^ e ∣ N := Nat.ordProj_dvd N p
    set M := N / p ^ e
    have hN_eq : N = p ^ e * M := (Nat.mul_div_cancel' hdvd).symm
    have hcop : Nat.Coprime (p ^ e) M := by
      refine Nat.Coprime.pow_left e (hp_prime.coprime_iff_not_dvd.mpr ?_)
      intro hpM
      have : p ^ (e + 1) ∣ N := by
        obtain ⟨t, ht⟩ := hpM; exact ⟨t, by rw [hN_eq, ht, pow_succ]; ring⟩
      have := (hp_prime.pow_dvd_iff_le_factorization hN_pos).mp this
      omega
    rw [hN_eq, sum_divisors_mul_coprime hcop]
    rcases hp_mod8 with hp5 | hp7
    · refine dvd_mul_of_dvd_right (eight_dvd_sum_divisors_of_mod_eight_eq_seven ?_) _
      have hN_mod8 : N % 8 = 3 := by
        dsimp [N]
        have h5_8 : 5 ^ (2 * β) % 8 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
        have hp_8 : p ^ (2 * k + 1) % 8 = 5 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), Nat.pow_mod p, hp5]; norm_num
        have hlin_8 : (24 * m + 11 * p) % 8 = 7 := by
          rw [Nat.add_mod, Nat.mul_mod 24, Nat.mul_mod 11, hp5]; norm_num
        rw [Nat.mul_mod (5 ^ (2 * β) * p ^ (2 * k + 1)), Nat.mul_mod (5 ^ (2 * β)),
          h5_8, hp_8, hlin_8]
      have hpe_mod8 : p ^ e % 8 = 5 := by
        obtain ⟨j, hj⟩ := he_odd
        rw [hj, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), Nat.pow_mod p, hp5]; norm_num
      have hmul8 : (p ^ e % 8) * (M % 8) % 8 = N % 8 := by rw [← Nat.mul_mod, ← hN_eq]
      rw [hpe_mod8, hN_mod8] at hmul8
      have hM8 : M % 8 < 8 := Nat.mod_lt M (by decide)
      omega
    · obtain ⟨j, hj⟩ := he_odd
      rw [hj]
      exact dvd_mul_of_dvd_left (dvd_trans (by omega : 8 ∣ p + 1)
        (dvd_sum_divisors_prime_pow_odd hp_prime j)) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `16 ∣ G33[81^α * (18*(6*n0+2)+13) + (81^α - 1)/2]`!
    have harg : 4 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
        (11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2 =
        81 ^ α * (18 * (6 * n0 + 2) + 13) + (81 ^ α - 1) / 2 := by
      have h3_1 : 3 ^ (4 * α + 3) = 27 * 81 ^ α := by rw [pow_add, pow_mul]; ring
      have h3_2 : 3 ^ (4 * α + 2) = 9 * 81 ^ α := by rw [pow_add, pow_mul]; ring
      have hoddA : 2 ∣ (11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) := by
        have hpos : 1 ≤ 11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
        have hmod : 11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) % 2 = 1 :=
          odd_mul_mod_two
            (odd_mul_mod_two (odd_mul_mod_two (by decide) (odd_pow_mod_two (by decide) _))
            (odd_pow_mod_two (by decide) _)) (odd_pow_mod_two hp2 _)
        omega
      have hoddB : 2 ∣ (81 ^ α - 1) := by
        have hpos : 1 ≤ 81 ^ α := Nat.one_le_pow α 81 (by decide)
        have hmod : 81 ^ α % 2 = 1 := odd_pow_mod_two (by decide) α
        omega
      have hposA : 1 ≤ 11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hposB : 1 ≤ 81 ^ α := Nat.one_le_pow α 81 (by decide)
      have hpow : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
      apply Nat.eq_of_mul_eq_mul_left two_pos
      rw [mul_add, mul_add, Nat.mul_div_cancel' hoddA, Nat.mul_div_cancel' hoddB]
      zify [hposA, hposB]
      have hn0Z := congrArg (Nat.cast : ℕ → ℤ) hn0_eq
      have h31Z := congrArg (Nat.cast : ℕ → ℤ) h3_1
      have h32Z := congrArg (Nat.cast : ℕ → ℤ) h3_2
      have hpowZ := congrArg (Nat.cast : ℕ → ℤ) hpow
      push_cast at hn0Z h31Z h32Z hpowZ ⊢
      rw [h31Z, h32Z, hpowZ]
      linear_combination -9 * (81 : ℤ) ^ α * hn0Z
    rw [harg]
    have h1 := G33_18m13_iter_81 (6 * n0 + 2) α
    have h2 := G33_18m13_mod16 (6 * n0 + 2)
    rw [coeff_mod3Part, coeff_mod3Part, coeff_oddPart,
      show 2 * (3 * (3 * (6 * n0 + 2) + 2) + 0) + 1 = 18 * (6 * n0 + 2) + 13 by ring] at h2
    have h3 : coeff (6 * n0 + 2)
        (10 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 + 8 * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) ≡ 0 [ZMOD 16] := by
      rw [map_add, show (10 : ℤ⟦X⟧) * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 =
          C 10 * expand 3 (by decide) (𝔣 1 ^ 2 * 𝔣 2 ^ 2) by
        rw [map_ofNat C 10]
        simp only [map_mul, map_pow, expand_qEulerProduct 3 1 (by decide) one_ne_zero,
          expand_qEulerProduct 3 2 (by decide) two_ne_zero]; ring,
        coeff_C_mul, coeff_expand_of_not_dvd 3 (by decide) _ (by omega), mul_zero, zero_add,
        show (8 : ℤ⟦X⟧) * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8 = C 8 * (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) by
        rw [map_ofNat C 8]; ring, coeff_C_mul]
      have hev2 := f1_f3_cube_f8_two_dissection_mod2.1 (3 * n0 + 1)
      rw [coeff_evenPart, show 2 * (3 * n0 + 1) = 6 * n0 + 2 by ring] at hev2
      have hzero : coeff (3 * n0 + 1) (𝔣 1 * 𝔣 8) = 0 := by
        refine coeff_f_mul_f_eq_zero (p := p) one_pos (by decide) (by simpa using hleg8) ?_
        have h3mul : 24 * (3 * n0 + 1) + 1 + 8 = 3 * (24 * n0 + 11) := by ring
        rw [h3mul, Nat.factorization_mul (by decide) (by omega), Finsupp.coe_add, Pi.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun h => by
            have := Nat.le_of_dvd (by decide) h; omega), zero_add]
        exact hodd_n0
      rw [hzero] at hev2
      exact eight_mul_mod16_zero_of_mod2_zero hev2
    exact Int.modEq_zero_iff_dvd.mp ((h1.trans h2).trans h3)
  · -- Part 2: `4 ∣ G33[12*n0 + 5]`!
    have harg : 12 * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
        (11 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2 = 12 * n0 + 5 := by
      have hoddA : 2 ∣ (11 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) := by
        have hpos : 1 ≤ 11 * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
        have hmod : 11 * 5 ^ (2 * β) * p ^ (2 * k + 2) % 2 = 1 :=
          odd_mul_mod_two (odd_mul_mod_two (by decide) (odd_pow_mod_two (by decide) _))
            (odd_pow_mod_two hp2 _)
        omega
      have hposA : 1 ≤ 11 * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hpow : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
      apply Nat.eq_of_mul_eq_mul_left two_pos
      rw [mul_add, Nat.mul_div_cancel' hoddA]
      zify [hposA]
      have hn0Z := congrArg (Nat.cast : ℕ → ℤ) hn0_eq
      have hpowZ := congrArg (Nat.cast : ℕ → ℤ) hpow
      push_cast at hn0Z hpowZ ⊢
      rw [hpowZ]
      linear_combination -hn0Z
    rw [harg]
    have h1 := G33_12n5_mod4 n0
    have hzero : coeff n0 (𝔣 2 * 𝔣 3 ^ 3) = 0 :=
      coeff_f_mul_f_cube_eq_zero (p := p) (by decide) (by decide) (by simpa using hleg18) hodd_n0
    rw [hzero, mul_zero] at h1
    exact Int.modEq_zero_iff_dvd.mp h1
  · -- Part 3: `32 ∣ G36[3^(4α+2) * ...]` via `G36_6k3_mod32`!
    set N := 3 ^ (4 * α + 1) * (5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p))
    have hN_odd : N % 2 = 1 := by
      dsimp [N]
      rw [← hn0_eq]
      exact odd_mul_mod_two (odd_pow_mod_two (by decide) _) (by omega)
    set K := N / 2
    have hN_eq : N = 2 * K + 1 := by omega
    have harg : 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p) =
        6 * K + 3 := by
      have : 3 ^ (4 * α + 2) = 3 * 3 ^ (4 * α + 1) := by rw [pow_succ']
      have : 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p) = 3 * N := by
        dsimp [N]; rw [this]; ring
      omega
    rw [harg]
    have h1 := G36_6k3_mod32 K
    rw [← hN_eq] at h1
    have h8 : (8 : ℤ) ∣ (sigmaNo3 N : ℤ) := Int.ofNat_dvd.mpr (h8_dvd_sigma (4 * α + 1))
    have hodd_N : Odd ((2 * K + 1).factorization p) := by
      rw [← hN_eq]; dsimp [N]
      rw [← hn0_eq, Nat.factorization_mul (pow_ne_zero _ (by decide)) (by omega),
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd (fun h => by
          have := hp_prime.dvd_of_dvd_pow h
          have := Nat.le_of_dvd (by decide) this; omega), zero_add]
      exact hodd_n0
    have hzero : coeff K (X * 𝔣 12 ^ 3) = 0 :=
      coeff_X_f12_cube_eq_zero_of_odd_factorization hp hodd_N
    rw [hzero, mul_zero, add_zero] at h1
    have h32 : (32 : ℤ) ∣ 12 * (sigmaNo3 N : ℤ) := by
      obtain ⟨c, hc⟩ := h8; exact ⟨3 * c, by rw [hc]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (h1.trans (Int.modEq_zero_iff_dvd.mpr h32))
  · -- Part 4: `32 ∣ G36[3 * ...]` via `G36_6k3_mod32`!
    set N := 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p)
    have hN_odd : N % 2 = 1 := by rw [← hn0_eq]; omega
    set K := N / 2
    have hN_eq : N = 2 * K + 1 := by omega
    have harg : 3 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p) = 6 * K + 3 := by
      have : 3 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 11 * p) = 3 * N := by dsimp [N]; ring
      omega
    rw [harg]
    have h1 := G36_6k3_mod32 K
    rw [← hN_eq] at h1
    have h8 : (8 : ℤ) ∣ (sigmaNo3 N : ℤ) := by
      have := h8_dvd_sigma 0; simpa [N] using Int.ofNat_dvd.mpr this
    have hodd_N : Odd ((2 * K + 1).factorization p) := by
      rw [← hN_eq, ← hn0_eq]; exact hodd_n0
    have hzero : coeff K (X * 𝔣 12 ^ 3) = 0 :=
      coeff_X_f12_cube_eq_zero_of_odd_factorization hp hodd_N
    rw [hzero, mul_zero, add_zero] at h1
    have h32 : (32 : ℤ) ∣ 12 * (sigmaNo3 N : ℤ) := by
      obtain ⟨c, hc⟩ := h8; exact ⟨3 * c, by rw [hc]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (h1.trans (Int.modEq_zero_iff_dvd.mpr h32))

/-- **Paksok–Saikia congruences for $[3, 3]$- and $[3, 6]$-overpartition pairs (Theorem 3).** Let
$\mathrm{bped}_{j,k}(n)$ be the number of $[j, k]$-overpartition pairs of $n$ with even parts
distinct. Let $p \ge 5$ be a prime with Legendre symbol $\left(\frac{-2}{p}\right) = -1$, and let
$k, m, \alpha, \beta$ be natural numbers with $p \nmid m$. Then
$\mathrm{bped}_{3,3}\bigl(4 \cdot 3^{4\alpha+3} \cdot 5^{2\beta} p^{2k+1} m +
(19 \cdot 3^{4\alpha+2} \cdot 5^{2\beta} p^{2k+2} - 1)/2\bigr) \equiv 0 \pmod{16}$,
$\mathrm{bped}_{3,3}\bigl(12 \cdot 5^{2\beta} p^{2k+1} m +
(19 \cdot 5^{2\beta} p^{2k+2} - 1)/2\bigr) \equiv 0 \pmod{8}$,
$\mathrm{bped}_{3,6}\bigl(3^{4\alpha+2} \cdot 5^{2\beta} p^{2k+1} (24m + 19p)\bigr) \equiv 0
\pmod{32}$ and
$\mathrm{bped}_{3,6}\bigl(3 \cdot 5^{2\beta} p^{2k+1} (24m + 19p)\bigr) \equiv 0 \pmod{32}$.

The paper prints $p^{2\alpha+2}$ in place of $p^{2k+2}$ in the first two congruences (its (16) and
(17)); the substitution in its proof gives $p^{2k+2}$, and the printed exponent fails: at $p = 5$,
$k = 1$, $\alpha = \beta = 0$, $m = 1$ the printed arguments are $15637$ and $1737$, and
$\mathrm{bped}_{3,3}(15637) \equiv 8 \pmod{16}$, $\mathrm{bped}_{3,3}(1737) \equiv 4 \pmod{8}$.

Source: Adam Paksok and Nipen Saikia, *New Congruences for `[j, k]`-Overpartition Pairs with Even
Parts Distinct*, INTEGERS 26 (2026), Article A118, Theorem 3
(`integers-2026-A118-thm-3`). -/
public theorem overpartitionPairEvenDistinct_congr_neg_two_nineteen
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hleg : legendreSym p (-2) = -1)
    (k m α β : ℕ) (hm : ¬ p ∣ m) :
    (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 3
        (4 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
          (19 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2) ∧
      (8 : ℤ) ∣ overpartitionPairEvenDistinct 3 3
        (12 * 5 ^ (2 * β) * p ^ (2 * k + 1) * m + (19 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2) ∧
      (32 : ℤ) ∣ overpartitionPairEvenDistinct 3 6
        (3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p)) ∧
      (32 : ℤ) ∣ overpartitionPairEvenDistinct 3 6
        (3 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp24 : p ^ 2 % 24 = 1 := sq_mod_24_eq_one hp_prime hp
  have h5_24 : 5 ^ (2 * β) % 24 = 1 := even_pow_mod_24_eq_one (by decide) β
  have hp2k2_24 : p ^ (2 * k + 2) % 24 = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact even_pow_mod_24_eq_one hp24 (k + 1)
  have hbase_mod : (19 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 19) % 24 = 0 := by
    have h1 : 19 * 5 ^ (2 * β) * p ^ (2 * k + 2) % 24 = 19 := by
      rw [Nat.mul_mod (19 * 5 ^ (2 * β)), Nat.mul_mod 19, h5_24, hp2k2_24]
    have hge : 19 ≤ 19 * 5 ^ (2 * β) * p ^ (2 * k + 2) := by
      have hpos : 0 < 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        mul_pos (pow_pos (by decide) _) (pow_pos hp_prime.pos _)
      nlinarith
    omega
  set n0 := 5 ^ (2 * β) * p ^ (2 * k + 1) * m + (19 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 19) / 24
  have hn0_eq : 24 * n0 + 19 = 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p) := by
    have hge : 19 ≤ 19 * 5 ^ (2 * β) * p ^ (2 * k + 2) := by
      have hpos : 0 < 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        mul_pos (pow_pos (by decide) _) (pow_pos hp_prime.pos _)
      nlinarith
    have hdvd : 24 ∣ (19 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 19) := Nat.dvd_of_mod_eq_zero hbase_mod
    have hmul := Nat.mul_div_cancel' hdvd
    have hsub := Nat.sub_add_cancel hge
    have hpow : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
    dsimp [n0]
    rw [mul_add, hmul, add_assoc, hsub, hpow]
    ring
  have hp_ndvd_24 : ¬ p ∣ 24 := by
    intro h
    have : p ∣ 2 * 2 * 2 * 3 := by simpa using h
    have h23 : p = 2 ∨ p = 3 := by
      rcases hp_prime.dvd_mul.mp this with h1 | h3
      · rcases hp_prime.dvd_mul.mp h1 with h1' | h2
        · rcases hp_prime.dvd_mul.mp h1' with h2' | h2'
          · left; exact (Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp_prime.ne_one
          · left; exact (Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp_prime.ne_one
        · left; exact (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp_prime.ne_one
      · right; exact (Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp_prime.ne_one
    omega
  have hodd_n0 : Odd ((24 * n0 + 19).factorization p) := by
    rw [hn0_eq, show 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p) =
      1 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p) by ring]
    exact factorization_odd_of_form hp_prime
      (fun h => hp_prime.not_dvd_one h) (by decide) hp_ndvd_24 hm
  have hleg8 : legendreSym p (-8) = -1 := by
    rw [show (-8 : ℤ) = (-2) * (2 : ℤ) ^ 2 by norm_num, legendre_mul_sq_eq (by
      intro h; have : p ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h |> Int.ofNat_dvd.mp
      have := Nat.le_of_dvd (by decide) this; omega)]
    exact hleg
  have hleg18 : legendreSym p (-18) = -1 := by
    rw [show (-18 : ℤ) = (-2) * (3 : ℤ) ^ 2 by norm_num, legendre_mul_sq_eq (by
      intro h; have : p ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h |> Int.ofNat_dvd.mp
      have := Nat.le_of_dvd (by decide) this; omega)]
    exact hleg
  have hp_mod8 : p % 8 = 5 ∨ p % 8 = 7 := mod_eight_of_legendre_neg_two hp hleg
  have h8_dvd_sigma : ∀ r : ℕ,
      8 ∣ sigmaNo3 (3 ^ r * (5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p))) := by
    intro r
    have h3_ndvd : ¬ 3 ∣ (5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p)) := by
      intro h
      rcases Nat.prime_three.dvd_mul.mp h with h1 | h2
      · rcases Nat.prime_three.dvd_mul.mp h1 with h5 | hp3
        · have := Nat.prime_three.dvd_of_dvd_pow h5; omega
        · have := Nat.prime_three.dvd_of_dvd_pow hp3
          rcases (Nat.dvd_prime hp_prime).mp this with h' | h' <;> omega
      · have : 3 ∣ 19 * p := (Nat.dvd_add_right ⟨8 * m, by ring⟩).mp h2
        rcases Nat.prime_three.dvd_mul.mp this with h19 | hp3
        · omega
        · rcases (Nat.dvd_prime hp_prime).mp hp3 with h' | h' <;> omega
    rw [sigmaNo3_mul_three_pow r _ h3_ndvd]
    set N := 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p)
    have hN_pos : N ≠ 0 := by
      have : 0 < 24 * m + 19 * p := by omega
      positivity
    set e := N.factorization p
    have he_odd : Odd e := by dsimp [e]; rwa [← hn0_eq]
    have hdvd : p ^ e ∣ N := Nat.ordProj_dvd N p
    set M := N / p ^ e
    have hN_eq : N = p ^ e * M := (Nat.mul_div_cancel' hdvd).symm
    have hcop : Nat.Coprime (p ^ e) M := by
      refine Nat.Coprime.pow_left e (hp_prime.coprime_iff_not_dvd.mpr ?_)
      intro hpM
      have : p ^ (e + 1) ∣ N := by
        obtain ⟨t, ht⟩ := hpM; exact ⟨t, by rw [hN_eq, ht, pow_succ]; ring⟩
      have := (hp_prime.pow_dvd_iff_le_factorization hN_pos).mp this
      omega
    rw [hN_eq, sum_divisors_mul_coprime hcop]
    rcases hp_mod8 with hp5 | hp7
    · refine dvd_mul_of_dvd_right (eight_dvd_sum_divisors_of_mod_eight_eq_seven ?_) _
      have hN_mod8 : N % 8 = 3 := by
        dsimp [N]
        have h5_8 : 5 ^ (2 * β) % 8 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
        have hp_8 : p ^ (2 * k + 1) % 8 = 5 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), Nat.pow_mod p, hp5]; norm_num
        have hlin_8 : (24 * m + 19 * p) % 8 = 7 := by
          rw [Nat.add_mod, Nat.mul_mod 24, Nat.mul_mod 19, hp5]; norm_num
        rw [Nat.mul_mod (5 ^ (2 * β) * p ^ (2 * k + 1)), Nat.mul_mod (5 ^ (2 * β)),
          h5_8, hp_8, hlin_8]
      have hpe_mod8 : p ^ e % 8 = 5 := by
        obtain ⟨j, hj⟩ := he_odd
        rw [hj, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), Nat.pow_mod p, hp5]; norm_num
      have hmul8 : (p ^ e % 8) * (M % 8) % 8 = N % 8 := by rw [← Nat.mul_mod, ← hN_eq]
      rw [hpe_mod8, hN_mod8] at hmul8
      have hM8 : M % 8 < 8 := Nat.mod_lt M (by decide)
      omega
    · obtain ⟨j, hj⟩ := he_odd
      rw [hj]
      exact dvd_mul_of_dvd_left (dvd_trans (by omega : 8 ∣ p + 1)
        (dvd_sum_divisors_prime_pow_odd hp_prime j)) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `16 ∣ G33[81^α * (18*(6*n0+4)+13) + (81^α - 1)/2]`!
    have harg : 4 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
        (19 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2 =
        81 ^ α * (18 * (6 * n0 + 4) + 13) + (81 ^ α - 1) / 2 := by
      have h3_1 : 3 ^ (4 * α + 3) = 27 * 81 ^ α := by rw [pow_add, pow_mul]; ring
      have h3_2 : 3 ^ (4 * α + 2) = 9 * 81 ^ α := by rw [pow_add, pow_mul]; ring
      have hoddA : 2 ∣ (19 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) := by
        have hpos : 1 ≤ 19 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
        have hmod : 19 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) % 2 = 1 :=
          odd_mul_mod_two
            (odd_mul_mod_two (odd_mul_mod_two (by decide) (odd_pow_mod_two (by decide) _))
            (odd_pow_mod_two (by decide) _)) (odd_pow_mod_two hp2 _)
        omega
      have hoddB : 2 ∣ (81 ^ α - 1) := by
        have hpos : 1 ≤ 81 ^ α := Nat.one_le_pow α 81 (by decide)
        have hmod : 81 ^ α % 2 = 1 := odd_pow_mod_two (by decide) α
        omega
      have hposA : 1 ≤ 19 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hposB : 1 ≤ 81 ^ α := Nat.one_le_pow α 81 (by decide)
      have hpow : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
      apply Nat.eq_of_mul_eq_mul_left two_pos
      rw [mul_add, mul_add, Nat.mul_div_cancel' hoddA, Nat.mul_div_cancel' hoddB]
      zify [hposA, hposB]
      have hn0Z := congrArg (Nat.cast : ℕ → ℤ) hn0_eq
      have h31Z := congrArg (Nat.cast : ℕ → ℤ) h3_1
      have h32Z := congrArg (Nat.cast : ℕ → ℤ) h3_2
      have hpowZ := congrArg (Nat.cast : ℕ → ℤ) hpow
      push_cast at hn0Z h31Z h32Z hpowZ ⊢
      rw [h31Z, h32Z, hpowZ]
      linear_combination -9 * (81 : ℤ) ^ α * hn0Z
    rw [harg]
    have h1 := G33_18m13_iter_81 (6 * n0 + 4) α
    have h2 := G33_18m13_mod16 (6 * n0 + 4)
    rw [coeff_mod3Part, coeff_mod3Part, coeff_oddPart,
      show 2 * (3 * (3 * (6 * n0 + 4) + 2) + 0) + 1 = 18 * (6 * n0 + 4) + 13 by ring] at h2
    have h3 : coeff (6 * n0 + 4)
        (10 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 + 8 * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) ≡ 0 [ZMOD 16] := by
      rw [map_add, show (10 : ℤ⟦X⟧) * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 =
          C 10 * expand 3 (by decide) (𝔣 1 ^ 2 * 𝔣 2 ^ 2) by
        rw [map_ofNat C 10]
        simp only [map_mul, map_pow, expand_qEulerProduct 3 1 (by decide) one_ne_zero,
          expand_qEulerProduct 3 2 (by decide) two_ne_zero]; ring,
        coeff_C_mul, coeff_expand_of_not_dvd 3 (by decide) _ (by omega), mul_zero, zero_add,
        show (8 : ℤ⟦X⟧) * 𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8 = C 8 * (𝔣 1 * 𝔣 3 ^ 3 * 𝔣 8) by
        rw [map_ofNat C 8]; ring, coeff_C_mul]
      have hev2 := f1_f3_cube_f8_two_dissection_mod2.1 (3 * n0 + 2)
      rw [coeff_evenPart, show 2 * (3 * n0 + 2) = 6 * n0 + 4 by ring] at hev2
      have hzero : coeff (3 * n0 + 2) (𝔣 1 * 𝔣 8) = 0 := by
        refine coeff_f_mul_f_eq_zero (p := p) one_pos (by decide) (by simpa using hleg8) ?_
        have h3mul : 24 * (3 * n0 + 2) + 1 + 8 = 3 * (24 * n0 + 19) := by ring
        rw [h3mul, Nat.factorization_mul (by decide) (by omega), Finsupp.coe_add, Pi.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun h => by
            have := Nat.le_of_dvd (by decide) h; omega), zero_add]
        exact hodd_n0
      rw [hzero] at hev2
      exact eight_mul_mod16_zero_of_mod2_zero hev2
    exact Int.modEq_zero_iff_dvd.mp ((h1.trans h2).trans h3)
  · -- Part 2: `8 ∣ G33[12*n0 + 9]`!
    have harg : 12 * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
        (19 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2 = 12 * n0 + 9 := by
      have hoddA : 2 ∣ (19 * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) := by
        have hpos : 1 ≤ 19 * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
        have hmod : 19 * 5 ^ (2 * β) * p ^ (2 * k + 2) % 2 = 1 :=
          odd_mul_mod_two (odd_mul_mod_two (by decide) (odd_pow_mod_two (by decide) _))
            (odd_pow_mod_two hp2 _)
        omega
      have hposA : 1 ≤ 19 * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hpow : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
      apply Nat.eq_of_mul_eq_mul_left two_pos
      rw [mul_add, Nat.mul_div_cancel' hoddA]
      zify [hposA]
      have hn0Z := congrArg (Nat.cast : ℕ → ℤ) hn0_eq
      have hpowZ := congrArg (Nat.cast : ℕ → ℤ) hpow
      push_cast at hn0Z hpowZ ⊢
      rw [hpowZ]
      linear_combination -hn0Z
    rw [harg]
    have h1 := (G33_12n3_and_12n9_mod8 n0).2
    have hzero : coeff n0 (𝔣 1 * 𝔣 6 ^ 3) = 0 :=
      coeff_f_mul_f_cube_eq_zero (p := p) one_pos (by decide) (by simpa using hleg18) hodd_n0
    rw [hzero, mul_zero] at h1
    exact Int.modEq_zero_iff_dvd.mp h1
  · -- Part 3: `32 ∣ G36[3^(4α+2) * ...]`!
    set N := 3 ^ (4 * α + 1) * (5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p))
    have hN_odd : N % 2 = 1 := by
      dsimp [N]
      rw [← hn0_eq]
      exact odd_mul_mod_two (odd_pow_mod_two (by decide) _) (by omega)
    set K := N / 2
    have hN_eq : N = 2 * K + 1 := by omega
    have harg : 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p) =
        6 * K + 3 := by
      have : 3 ^ (4 * α + 2) = 3 * 3 ^ (4 * α + 1) := by rw [pow_succ']
      have : 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p) = 3 * N := by
        dsimp [N]; rw [this]; ring
      omega
    rw [harg]
    have h1 := G36_6k3_mod32 K
    rw [← hN_eq] at h1
    have h8 : (8 : ℤ) ∣ (sigmaNo3 N : ℤ) := Int.ofNat_dvd.mpr (h8_dvd_sigma (4 * α + 1))
    have hodd_N : Odd ((2 * K + 1).factorization p) := by
      rw [← hN_eq]; dsimp [N]
      rw [← hn0_eq, Nat.factorization_mul (pow_ne_zero _ (by decide)) (by omega),
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd (fun h => by
          have := hp_prime.dvd_of_dvd_pow h
          have := Nat.le_of_dvd (by decide) this; omega), zero_add]
      exact hodd_n0
    have hzero : coeff K (X * 𝔣 12 ^ 3) = 0 :=
      coeff_X_f12_cube_eq_zero_of_odd_factorization hp hodd_N
    rw [hzero, mul_zero, add_zero] at h1
    have h32 : (32 : ℤ) ∣ 12 * (sigmaNo3 N : ℤ) := by
      obtain ⟨c, hc⟩ := h8; exact ⟨3 * c, by rw [hc]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (h1.trans (Int.modEq_zero_iff_dvd.mpr h32))
  · -- Part 4: `32 ∣ G36[3 * ...]`!
    set N := 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p)
    have hN_odd : N % 2 = 1 := by rw [← hn0_eq]; omega
    set K := N / 2
    have hN_eq : N = 2 * K + 1 := by omega
    have harg : 3 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p) = 6 * K + 3 := by
      have : 3 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 19 * p) = 3 * N := by dsimp [N]; ring
      omega
    rw [harg]
    have h1 := G36_6k3_mod32 K
    rw [← hN_eq] at h1
    have h8 : (8 : ℤ) ∣ (sigmaNo3 N : ℤ) := by
      have := h8_dvd_sigma 0; simpa [N] using Int.ofNat_dvd.mpr this
    have hodd_N : Odd ((2 * K + 1).factorization p) := by
      rw [← hN_eq, ← hn0_eq]; exact hodd_n0
    have hzero : coeff K (X * 𝔣 12 ^ 3) = 0 :=
      coeff_X_f12_cube_eq_zero_of_odd_factorization hp hodd_N
    rw [hzero, mul_zero, add_zero] at h1
    have h32 : (32 : ℤ) ∣ 12 * (sigmaNo3 N : ℤ) := by
      obtain ⟨c, hc⟩ := h8; exact ⟨3 * c, by rw [hc]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (h1.trans (Int.modEq_zero_iff_dvd.mpr h32))

/-- **Paksok–Saikia congruences for $[3, 3]$- and $[3, 6]$-overpartition pairs (Theorem 4).** Let
$\mathrm{bped}_{j,k}(n)$ be the number of $[j, k]$-overpartition pairs of $n$ with even parts
distinct. Let $p \ge 5$ be a prime with Legendre symbol $\left(\frac{-1}{p}\right) = -1$, and let
$k, m, \alpha, \gamma$ be natural numbers with $p \nmid m$. Then
$\mathrm{bped}_{3,3}\bigl(4 \cdot 3^{4\alpha+2} \cdot 7^{2\gamma} p^{2k+1} m +
(5 \cdot 3^{4\alpha+1} \cdot 7^{2\gamma} p^{2k+2} - 1)/2\bigr) \equiv 0 \pmod{8}$,
$\mathrm{bped}_{3,6}\bigl(3^{4\alpha+2} \cdot 7^{2\gamma} p^{2k+1} (24m + 5p)\bigr) \equiv 0
\pmod{16}$ and
$\mathrm{bped}_{3,6}\bigl(3 \cdot 7^{2\gamma} p^{2k+1} (24m + 5p)\bigr) \equiv 0 \pmod{16}$.

The paper allows $p \ge 3$, but its proof needs $p \nmid 24m + 5p$, which fails for $p = 3$, and
all three congruences fail there: at $k = \alpha = \gamma = 0$, $m = 1$ one has
$\mathrm{bped}_{3,3}(175) \equiv 4 \pmod{8}$, $\mathrm{bped}_{3,6}(1053) \equiv 8 \pmod{16}$ and
$\mathrm{bped}_{3,6}(351) \equiv 8 \pmod{16}$; so $p \ge 5$ is assumed. The paper also prints
$p^{2\alpha+2}$ in place of $p^{2k+2}$ in the first congruence (its (22)); the substitution in its
proof gives $p^{2k+2}$, and the printed exponent fails: at $p = 7$, $k = 1$, $\alpha = \gamma = 0$,
$m = 1$ the printed argument is $12715$, and $\mathrm{bped}_{3,3}(12715) \equiv 4 \pmod{8}$.

Source: Adam Paksok and Nipen Saikia, *New Congruences for `[j, k]`-Overpartition Pairs with Even
Parts Distinct*, INTEGERS 26 (2026), Article A118, Theorem 4
(`integers-2026-A118-thm-4`). -/
public theorem overpartitionPairEvenDistinct_congr_neg_one_five
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hleg : legendreSym p (-1) = -1)
    (k m α γ : ℕ) (hm : ¬ p ∣ m) :
    (8 : ℤ) ∣ overpartitionPairEvenDistinct 3 3
        (4 * 3 ^ (4 * α + 2) * 7 ^ (2 * γ) * p ^ (2 * k + 1) * m +
          (5 * 3 ^ (4 * α + 1) * 7 ^ (2 * γ) * p ^ (2 * k + 2) - 1) / 2) ∧
      (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6
        (3 ^ (4 * α + 2) * 7 ^ (2 * γ) * p ^ (2 * k + 1) * (24 * m + 5 * p)) ∧
      (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6
        (3 * 7 ^ (2 * γ) * p ^ (2 * k + 1) * (24 * m + 5 * p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_mod4 : p % 4 = 3 := mod_four_of_legendre_neg_one hp hleg
  have hp_ndvd_24 : ¬ p ∣ 24 := by
    intro h
    have : p ∣ 2 * 2 * 2 * 3 := by simpa using h
    have h23 : p = 2 ∨ p = 3 := by
      rcases hp_prime.dvd_mul.mp this with h1 | h3
      · rcases hp_prime.dvd_mul.mp h1 with h1' | h2
        · rcases hp_prime.dvd_mul.mp h1' with h2' | h2'
          · left; exact (Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp_prime.ne_one
          · left; exact (Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp_prime.ne_one
        · left; exact (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp_prime.ne_one
      · right; exact (Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp_prime.ne_one
    omega
  set M0 := 7 ^ (2 * γ) * p ^ (2 * k + 1) * (24 * m + 5 * p)
  have hodd_M0 : Odd (M0.factorization p) := by
    dsimp [M0]
    rw [show 7 ^ (2 * γ) * p ^ (2 * k + 1) * (24 * m + 5 * p) =
      1 * 7 ^ (2 * γ) * p ^ (2 * k + 1) * (24 * m + 5 * p) by ring]
    exact factorization_odd_of_form hp_prime
      (fun h => hp_prime.not_dvd_one h) (by decide) hp_ndvd_24 hm
  have hM0_pos : M0 ≠ 0 := by
    have : 0 < 24 * m + 5 * p := by omega
    positivity
  have h3_ndvd_M0 : ¬ 3 ∣ M0 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h1 | h2
    · rcases Nat.prime_three.dvd_mul.mp h1 with h7 | hp3
      · have := Nat.prime_three.dvd_of_dvd_pow h7; omega
      · have := Nat.prime_three.dvd_of_dvd_pow hp3
        rcases (Nat.dvd_prime hp_prime).mp this with h' | h' <;> omega
    · have : 3 ∣ 5 * p := (Nat.dvd_add_right ⟨8 * m, by ring⟩).mp h2
      rcases Nat.prime_three.dvd_mul.mp this with h5 | hp3
      · omega
      · rcases (Nat.dvd_prime hp_prime).mp hp3 with h' | h' <;> omega
  have h4_dvd_sigma : ∀ r : ℕ, 4 ∣ sigmaNo3 (3 ^ r * M0) := by
    intro r
    rw [sigmaNo3_mul_three_pow r M0 h3_ndvd_M0]
    set e := M0.factorization p
    have hdvd : p ^ e ∣ M0 := Nat.ordProj_dvd M0 p
    set R := M0 / p ^ e
    have hM0_eq : M0 = p ^ e * R := (Nat.mul_div_cancel' hdvd).symm
    have hcop : Nat.Coprime (p ^ e) R := by
      refine Nat.Coprime.pow_left e (hp_prime.coprime_iff_not_dvd.mpr ?_)
      intro hpR
      have : p ^ (e + 1) ∣ M0 := by
        obtain ⟨t, ht⟩ := hpR; exact ⟨t, by rw [hM0_eq, ht, pow_succ]; ring⟩
      have := (hp_prime.pow_dvd_iff_le_factorization hM0_pos).mp this
      omega
    rw [hM0_eq, sum_divisors_mul_coprime hcop]
    obtain ⟨j, hj⟩ := hodd_M0
    rw [hj]
    exact dvd_mul_of_dvd_left (dvd_trans (by omega : 4 ∣ p + 1)
      (dvd_sum_divisors_prime_pow_odd hp_prime j)) _
  have hG36_div16 : ∀ r : ℕ, (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 (3 ^ (r + 1) * M0) := by
    intro r
    set N := 3 ^ r * M0
    have hN_odd : N % 2 = 1 := by
      dsimp [N, M0]
      have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
      have hlin : (24 * m + 5 * p) % 2 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod 24, Nat.mul_mod 5, hp2]; norm_num
      exact odd_mul_mod_two (odd_pow_mod_two (by decide) _)
        (odd_mul_mod_two (odd_mul_mod_two (odd_pow_mod_two (by decide) _)
          (odd_pow_mod_two hp2 _)) hlin)
    set K := N / 2
    have hN_eq : N = 2 * K + 1 := by omega
    have harg : 3 ^ (r + 1) * M0 = 6 * K + 3 := by
      have : 3 ^ (r + 1) * M0 = 3 * N := by dsimp [N]; rw [pow_succ']; ring
      omega
    rw [harg]
    have h1 := (G36_6k3_mod32 K).of_dvd (by decide : (16 : ℤ) ∣ 32)
    rw [← hN_eq] at h1
    have h4 : (4 : ℤ) ∣ (sigmaNo3 N : ℤ) := Int.ofNat_dvd.mpr (h4_dvd_sigma r)
    have h16_1 : (16 : ℤ) ∣ 12 * (sigmaNo3 N : ℤ) := by
      obtain ⟨c, hc⟩ := h4; exact ⟨3 * c, by rw [hc]; ring⟩
    have h16_2 : (16 : ℤ) ∣ 16 * coeff K (X * 𝔣 12 ^ 3) := dvd_mul_right 16 _
    exact Int.modEq_zero_iff_dvd.mp (h1.trans (Int.modEq_zero_iff_dvd.mpr (dvd_add h16_1 h16_2)))
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `8 ∣ G33[12*s + 7]` where `24*s + 15 = 3^(4α+1) * M0`!
    have harg_mod : (3 ^ (4 * α + 1) * M0) % 24 = 15 := by
      dsimp [M0]
      have hp24 : p ^ 2 % 24 = 1 := sq_mod_24_eq_one hp_prime hp
      have h3_24 : 3 ^ (4 * α + 1) % 24 = 3 := by
        induction α with
        | zero => norm_num
        | succ a ih =>
          rw [show 4 * (a + 1) + 1 = (4 * a + 1) + 4 by ring, pow_add, Nat.mul_mod, ih]
          norm_num
      have h7_24 : 7 ^ (2 * γ) % 24 = 1 := even_pow_mod_24_eq_one (by decide) γ
      have hpm : p ^ (2 * k + 1) * (24 * m + 5 * p) % 24 = 5 := by
        have hmul : p ^ (2 * k + 1) * (24 * m + 5 * p) =
            24 * (p ^ (2 * k + 1) * m) + 5 * p ^ (2 * k + 2) := by
          rw [pow_succ]; ring
        have hp2k2 : p ^ (2 * k + 2) % 24 = 1 := by
          rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact even_pow_mod_24_eq_one hp24 (k + 1)
        rw [hmul, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mul_mod 5, hp2k2]
      rw [mul_assoc (7 ^ (2 * γ)), Nat.mul_mod (3 ^ (4 * α + 1)), h3_24,
        Nat.mul_mod (7 ^ (2 * γ)), h7_24, hpm]
    set s := (3 ^ (4 * α + 1) * M0) / 24
    have hs_eq : 3 ^ (4 * α + 1) * M0 = 24 * s + 15 := by omega
    have hidx : 4 * 3 ^ (4 * α + 2) * 7 ^ (2 * γ) * p ^ (2 * k + 1) * m +
        (5 * 3 ^ (4 * α + 1) * 7 ^ (2 * γ) * p ^ (2 * k + 2) - 1) / 2 = 12 * s + 7 := by
      have hoddA : 2 ∣ (5 * 3 ^ (4 * α + 1) * 7 ^ (2 * γ) * p ^ (2 * k + 2) - 1) := by
        have hpos : 1 ≤ 5 * 3 ^ (4 * α + 1) * 7 ^ (2 * γ) * p ^ (2 * k + 2) :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
        have hmod : 5 * 3 ^ (4 * α + 1) * 7 ^ (2 * γ) * p ^ (2 * k + 2) % 2 = 1 :=
          odd_mul_mod_two
            (odd_mul_mod_two (odd_mul_mod_two (by decide) (odd_pow_mod_two (by decide) _))
            (odd_pow_mod_two (by decide) _)) (odd_pow_mod_two hp2 _)
        omega
      have hposA : 1 ≤ 5 * 3 ^ (4 * α + 1) * 7 ^ (2 * γ) * p ^ (2 * k + 2) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hpow3 : 3 ^ (4 * α + 2) = 3 * 3 ^ (4 * α + 1) := pow_succ' 3 (4 * α + 1)
      have hpowp : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
      have h2eq : 2 * (4 * 3 ^ (4 * α + 2) * 7 ^ (2 * γ) * p ^ (2 * k + 1) * m) +
          5 * 3 ^ (4 * α + 1) * 7 ^ (2 * γ) * p ^ (2 * k + 2) = 3 ^ (4 * α + 1) * M0 := by
        dsimp [M0]; rw [hpow3, hpowp]; ring
      apply Nat.eq_of_mul_eq_mul_left two_pos
      rw [mul_add, Nat.mul_div_cancel' hoddA]
      omega
    rw [hidx]
    have h1 := G36_24s15_eq_two_G33_12s7_mod16 s
    have h2 : (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 (24 * s + 15) := by
      rw [← hs_eq]; exact hG36_div16 (4 * α)
    have h3 : (16 : ℤ) ∣ 2 * overpartitionPairEvenDistinct 3 3 (12 * s + 7) :=
      Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr h2))
    obtain ⟨c, hc⟩ := h3
    exact ⟨c, by linarith⟩
  · -- Part 2: `16 ∣ G36[3^(4α+2) * M0]`
    have h := hG36_div16 (4 * α + 1)
    simpa [M0, show (4 * α + 1) + 1 = 4 * α + 2 by ring, mul_assoc] using h
  · -- Part 3: `16 ∣ G36[3 * M0]`
    have h := hG36_div16 0
    simpa [M0, mul_assoc] using h

/-- **Paksok–Saikia congruences for $[3, 3]$- and $[3, 6]$-overpartition pairs (Theorem 5).** Let
$\mathrm{bped}_{j,k}(n)$ be the number of $[j, k]$-overpartition pairs of $n$ with even parts
distinct. Let $p \ge 5$ be a prime with Legendre symbol $\left(\frac{-3}{p}\right) = -1$, and let
$k, m, \alpha, \beta$ be natural numbers with $p \nmid m$. Then
$\mathrm{bped}_{3,3}\bigl(4 \cdot 3^{4\alpha+2} \cdot 5^{2\beta} p^{2k+1} m +
(13 \cdot 3^{4\alpha+1} \cdot 5^{2\beta} p^{2k+2} - 1)/2\bigr) \equiv 0 \pmod{8}$,
$\mathrm{bped}_{3,6}\bigl(3^{4\alpha+2} \cdot 5^{2\beta} p^{2k+1} (24m + 13p)\bigr) \equiv 0
\pmod{16}$ and
$\mathrm{bped}_{3,6}\bigl(3 \cdot 5^{2\beta} p^{2k+1} (24m + 13p)\bigr) \equiv 0 \pmod{16}$.

The paper prints $p^{2\alpha+2}$ in place of $p^{2k+2}$ in the first congruence (its (27)); the
substitution in its proof gives $p^{2k+2}$, and the printed exponent fails: at $p = 5$, $k = 1$,
$\alpha = \beta = 0$, $m = 3$ the printed argument is $13987$, and
$\mathrm{bped}_{3,3}(13987) \equiv 4 \pmod{8}$.

Source: Adam Paksok and Nipen Saikia, *New Congruences for `[j, k]`-Overpartition Pairs with Even
Parts Distinct*, INTEGERS 26 (2026), Article A118, Theorem 5
(`integers-2026-A118-thm-5`). -/
public theorem overpartitionPairEvenDistinct_congr_neg_three_thirteen
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hleg : legendreSym p (-3) = -1)
    (k m α β : ℕ) (hm : ¬ p ∣ m) :
    (8 : ℤ) ∣ overpartitionPairEvenDistinct 3 3
        (4 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
          (13 * 3 ^ (4 * α + 1) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2) ∧
      (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6
        (3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 13 * p)) ∧
      (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6
        (3 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 13 * p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_mod3 : p % 3 = 2 := mod_three_of_legendre_neg_three hp hleg
  have hp_ndvd_24 : ¬ p ∣ 24 := by
    intro h
    have : p ∣ 2 * 2 * 2 * 3 := by simpa using h
    have h23 : p = 2 ∨ p = 3 := by
      rcases hp_prime.dvd_mul.mp this with h1 | h3
      · rcases hp_prime.dvd_mul.mp h1 with h1' | h2
        · rcases hp_prime.dvd_mul.mp h1' with h2' | h2'
          · left; exact (Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp_prime.ne_one
          · left; exact (Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp_prime.ne_one
        · left; exact (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp_prime.ne_one
      · right; exact (Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp_prime.ne_one
    omega
  set M0 := 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 13 * p)
  have hodd_M0 : Odd (M0.factorization p) := by
    dsimp [M0]
    rw [show 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 13 * p) =
      1 * 5 ^ (2 * β) * p ^ (2 * k + 1) * (24 * m + 13 * p) by ring]
    exact factorization_odd_of_form hp_prime
      (fun h => hp_prime.not_dvd_one h) (by decide) hp_ndvd_24 hm
  have hM0_pos : M0 ≠ 0 := by
    have : 0 < 24 * m + 13 * p := by omega
    positivity
  have h3_ndvd_M0 : ¬ 3 ∣ M0 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h1 | h2
    · rcases Nat.prime_three.dvd_mul.mp h1 with h5 | hp3
      · have := Nat.prime_three.dvd_of_dvd_pow h5; omega
      · have := Nat.prime_three.dvd_of_dvd_pow hp3
        rcases (Nat.dvd_prime hp_prime).mp this with h' | h' <;> omega
    · have : 3 ∣ 13 * p := (Nat.dvd_add_right ⟨8 * m, by ring⟩).mp h2
      rcases Nat.prime_three.dvd_mul.mp this with h13 | hp3
      · omega
      · rcases (Nat.dvd_prime hp_prime).mp hp3 with h' | h' <;> omega
  have h4_dvd_sigma : ∀ r : ℕ, 4 ∣ sigmaNo3 (3 ^ r * M0) := by
    intro r
    rw [sigmaNo3_mul_three_pow r M0 h3_ndvd_M0]
    set e := M0.factorization p
    have hdvd : p ^ e ∣ M0 := Nat.ordProj_dvd M0 p
    set R := M0 / p ^ e
    have hM0_eq : M0 = p ^ e * R := (Nat.mul_div_cancel' hdvd).symm
    have hcop : Nat.Coprime (p ^ e) R := by
      refine Nat.Coprime.pow_left e (hp_prime.coprime_iff_not_dvd.mpr ?_)
      intro hpR
      have : p ^ (e + 1) ∣ M0 := by
        obtain ⟨t, ht⟩ := hpR; exact ⟨t, by rw [hM0_eq, ht, pow_succ]; ring⟩
      have := (hp_prime.pow_dvd_iff_le_factorization hM0_pos).mp this
      omega
    rw [hM0_eq, sum_divisors_mul_coprime hcop]
    obtain ⟨j, hj⟩ := hodd_M0
    -- `2 ∣ (p + 1) ∣ σ₁(p^(2j+1))`, AND `R % 3 = 2` so `R` is not a square, hence `2 ∣ σ₁(R)`!
    have h2_left : 2 ∣ ∑ d ∈ Nat.divisors (p ^ e), d := by
      rw [hj]
      have hp2 : 2 ∣ p + 1 := by have := hp_prime.eq_two_or_odd; omega
      exact dvd_trans hp2 (dvd_sum_divisors_prime_pow_odd hp_prime j)
    have hM0_mod3 : M0 % 3 = 1 := by
      dsimp [M0]
      have h5_3 : 5 ^ (2 * β) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
      have hp_3 : p ^ (2 * k + 1) % 3 = 2 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), Nat.pow_mod p, hp_mod3]; norm_num
      have hlin_3 : (24 * m + 13 * p) % 3 = 2 := by
        rw [Nat.add_mod, Nat.mul_mod 24, Nat.mul_mod 13, hp_mod3]; norm_num
      rw [Nat.mul_mod (5 ^ (2 * β) * p ^ (2 * k + 1)), Nat.mul_mod (5 ^ (2 * β)),
        h5_3, hp_3, hlin_3]
    have hpe_mod3 : p ^ e % 3 = 2 := by
      rw [hj, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), Nat.pow_mod p, hp_mod3]; norm_num
    have hR_mod3 : R % 3 = 2 := by
      have hmul3 : (p ^ e % 3) * (R % 3) % 3 = M0 % 3 := by rw [← Nat.mul_mod, ← hM0_eq]
      rw [hpe_mod3, hM0_mod3] at hmul3
      have hR3 : R % 3 < 3 := Nat.mod_lt R (by decide)
      omega
    have hR_odd : Odd R := by
      have hM0_odd : M0 % 2 = 1 := by
        dsimp [M0]
        have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
        have hlin : (24 * m + 13 * p) % 2 = 1 := by
          rw [Nat.add_mod, Nat.mul_mod 24, Nat.mul_mod 13, hp2]; norm_num
        exact odd_mul_mod_two (odd_mul_mod_two (odd_pow_mod_two (by decide) _)
          (odd_pow_mod_two hp2 _)) hlin
      have : R % 2 = 1 := by
        by_contra h0; have : 2 ∣ R := by omega
        have : 2 ∣ M0 := this.trans (Nat.div_dvd_of_dvd hdvd); omega
      exact ⟨R / 2, by omega⟩
    have hR_nsq : ¬ IsSquare R := by
      rintro ⟨t, ht⟩
      have hsq : (t * t) % 3 = (t % 3) * (t % 3) % 3 := Nat.mul_mod t t 3
      rw [← ht] at hsq
      have ht3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases ht3 with h | h | h <;> rw [h] at hsq <;> omega
    have h2_right : 2 ∣ ∑ d ∈ Nat.divisors R, d :=
      two_dvd_sum_divisors_of_not_isSquare hR_odd hR_nsq
    exact mul_dvd_mul h2_left h2_right
  have hG36_div16 : ∀ r : ℕ, (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 (3 ^ (r + 1) * M0) := by
    intro r
    set N := 3 ^ r * M0
    have hN_odd : N % 2 = 1 := by
      dsimp [N, M0]
      have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
      have hlin : (24 * m + 13 * p) % 2 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod 24, Nat.mul_mod 13, hp2]; norm_num
      exact odd_mul_mod_two (odd_pow_mod_two (by decide) _)
        (odd_mul_mod_two (odd_mul_mod_two (odd_pow_mod_two (by decide) _)
          (odd_pow_mod_two hp2 _)) hlin)
    set K := N / 2
    have hN_eq : N = 2 * K + 1 := by omega
    have harg : 3 ^ (r + 1) * M0 = 6 * K + 3 := by
      have : 3 ^ (r + 1) * M0 = 3 * N := by dsimp [N]; rw [pow_succ']; ring
      omega
    rw [harg]
    have h1 := (G36_6k3_mod32 K).of_dvd (by decide : (16 : ℤ) ∣ 32)
    rw [← hN_eq] at h1
    have h4 : (4 : ℤ) ∣ (sigmaNo3 N : ℤ) := Int.ofNat_dvd.mpr (h4_dvd_sigma r)
    have h16_1 : (16 : ℤ) ∣ 12 * (sigmaNo3 N : ℤ) := by
      obtain ⟨c, hc⟩ := h4; exact ⟨3 * c, by rw [hc]; ring⟩
    have h16_2 : (16 : ℤ) ∣ 16 * coeff K (X * 𝔣 12 ^ 3) := dvd_mul_right 16 _
    exact Int.modEq_zero_iff_dvd.mp (h1.trans (Int.modEq_zero_iff_dvd.mpr (dvd_add h16_1 h16_2)))
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `8 ∣ G33[12*s + 7]` where `24*s + 15 = 3^(4α+1) * M0`!
    have harg_mod : (3 ^ (4 * α + 1) * M0) % 24 = 15 := by
      dsimp [M0]
      have hp24 : p ^ 2 % 24 = 1 := sq_mod_24_eq_one hp_prime hp
      have h3_24 : 3 ^ (4 * α + 1) % 24 = 3 := by
        induction α with
        | zero => norm_num
        | succ a ih =>
          rw [show 4 * (a + 1) + 1 = (4 * a + 1) + 4 by ring, pow_add, Nat.mul_mod, ih]
          norm_num
      have h5_24 : 5 ^ (2 * β) % 24 = 1 := even_pow_mod_24_eq_one (by decide) β
      have hpm : p ^ (2 * k + 1) * (24 * m + 13 * p) % 24 = 13 := by
        have hmul : p ^ (2 * k + 1) * (24 * m + 13 * p) =
            24 * (p ^ (2 * k + 1) * m) + 13 * p ^ (2 * k + 2) := by
          rw [pow_succ]; ring
        have hp2k2 : p ^ (2 * k + 2) % 24 = 1 := by
          rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact even_pow_mod_24_eq_one hp24 (k + 1)
        rw [hmul, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mul_mod 13, hp2k2]
      rw [mul_assoc (5 ^ (2 * β)), Nat.mul_mod (3 ^ (4 * α + 1)), h3_24,
        Nat.mul_mod (5 ^ (2 * β)), h5_24, hpm]
    set s := (3 ^ (4 * α + 1) * M0) / 24
    have hs_eq : 3 ^ (4 * α + 1) * M0 = 24 * s + 15 := by omega
    have hidx : 4 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 1) * m +
        (13 * 3 ^ (4 * α + 1) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) / 2 = 12 * s + 7 := by
      have hoddA : 2 ∣ (13 * 3 ^ (4 * α + 1) * 5 ^ (2 * β) * p ^ (2 * k + 2) - 1) := by
        have hpos : 1 ≤ 13 * 3 ^ (4 * α + 1) * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
        have hmod : 13 * 3 ^ (4 * α + 1) * 5 ^ (2 * β) * p ^ (2 * k + 2) % 2 = 1 :=
          odd_mul_mod_two
            (odd_mul_mod_two (odd_mul_mod_two (by decide) (odd_pow_mod_two (by decide) _))
            (odd_pow_mod_two (by decide) _)) (odd_pow_mod_two hp2 _)
        omega
      have hposA : 1 ≤ 13 * 3 ^ (4 * α + 1) * 5 ^ (2 * β) * p ^ (2 * k + 2) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hpow3 : 3 ^ (4 * α + 2) = 3 * 3 ^ (4 * α + 1) := pow_succ' 3 (4 * α + 1)
      have hpowp : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := pow_succ p (2 * k + 1)
      have h2eq : 2 * (4 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) * p ^ (2 * k + 1) * m) +
          13 * 3 ^ (4 * α + 1) * 5 ^ (2 * β) * p ^ (2 * k + 2) = 3 ^ (4 * α + 1) * M0 := by
        dsimp [M0]; rw [hpow3, hpowp]; ring
      apply Nat.eq_of_mul_eq_mul_left two_pos
      rw [mul_add, Nat.mul_div_cancel' hoddA]
      omega
    rw [hidx]
    have h1 := G36_24s15_eq_two_G33_12s7_mod16 s
    have h2 : (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 (24 * s + 15) := by
      rw [← hs_eq]; exact hG36_div16 (4 * α)
    have h3 : (16 : ℤ) ∣ 2 * overpartitionPairEvenDistinct 3 3 (12 * s + 7) :=
      Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr h2))
    obtain ⟨c, hc⟩ := h3
    exact ⟨c, by linarith⟩
  · -- Part 2: `16 ∣ G36[3^(4α+2) * M0]`
    have h := hG36_div16 (4 * α + 1)
    simpa [M0, show (4 * α + 1) + 1 = 4 * α + 2 by ring, mul_assoc] using h
  · -- Part 3: `16 ∣ G36[3 * M0]`
    have h := hG36_div16 0
    simpa [M0, mul_assoc] using h

/-- **Paksok–Saikia congruences for $[3, 6]$-overpartition pairs (Theorem 6).** Let
$\mathrm{bped}_{j,k}(n)$ be the number of $[j, k]$-overpartition pairs of $n$ with even parts
distinct. Let $p \ge 5$ be a prime with Legendre symbol $\left(\frac{-1}{p}\right) = -1$, and let
$k, m, \alpha$ be natural numbers with $p \nmid m$. Then
$\mathrm{bped}_{3,6}\bigl(3^{4\alpha+2} p^{2k+1} (12m + 5p)\bigr) \equiv 0 \pmod{16}$ and
$\mathrm{bped}_{3,6}\bigl(3 p^{2k+1} (12m + 5p)\bigr) \equiv 0 \pmod{16}$.

The paper allows $p \ge 3$, but its proof needs $p \nmid 24m + 10p$, which fails for $p = 3$, and
both congruences fail there: at $k = \alpha = 0$, $m = 1$ one has
$\mathrm{bped}_{3,6}(729) \equiv 12 \pmod{16}$ and $\mathrm{bped}_{3,6}(243) \equiv 12 \pmod{16}$;
so $p \ge 5$ is assumed. The paper's unused quantifier $\beta$ is dropped.

Source: Adam Paksok and Nipen Saikia, *New Congruences for `[j, k]`-Overpartition Pairs with Even
Parts Distinct*, INTEGERS 26 (2026), Article A118, Theorem 6
(`integers-2026-A118-thm-6`). -/
public theorem overpartitionPairEvenDistinct_three_six_congr_neg_one_five
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hleg : legendreSym p (-1) = -1)
    (k m α : ℕ) (hm : ¬ p ∣ m) :
    (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6
        (3 ^ (4 * α + 2) * p ^ (2 * k + 1) * (12 * m + 5 * p)) ∧
      (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 (3 * p ^ (2 * k + 1) * (12 * m + 5 * p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_mod4 : p % 4 = 3 := mod_four_of_legendre_neg_one hp hleg
  have hp_ndvd_12 : ¬ p ∣ 12 := by
    intro h
    have : p ∣ 2 * 2 * 3 := by simpa using h
    have h23 : p = 2 ∨ p = 3 := by
      rcases hp_prime.dvd_mul.mp this with h1 | h3
      · rcases hp_prime.dvd_mul.mp h1 with h2 | h2
        · left; exact (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp_prime.ne_one
        · left; exact (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp_prime.ne_one
      · right; exact (Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp_prime.ne_one
    omega
  set M0 := p ^ (2 * k + 1) * (12 * m + 5 * p)
  have hodd_M0 : Odd (M0.factorization p) := by
    dsimp [M0]
    rw [show p ^ (2 * k + 1) * (12 * m + 5 * p) =
      1 * 1 ^ (2 * 0) * p ^ (2 * k + 1) * (12 * m + 5 * p) by ring]
    exact factorization_odd_of_form hp_prime
      (fun h => hp_prime.not_dvd_one h) one_ne_zero hp_ndvd_12 hm
  have hM0_pos : M0 ≠ 0 := by
    have : 0 < 12 * m + 5 * p := by omega
    positivity
  have h3_ndvd_M0 : ¬ 3 ∣ M0 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with hp3 | h2
    · have := Nat.prime_three.dvd_of_dvd_pow hp3
      rcases (Nat.dvd_prime hp_prime).mp this with h' | h' <;> omega
    · have : 3 ∣ 5 * p := (Nat.dvd_add_right ⟨4 * m, by ring⟩).mp h2
      rcases Nat.prime_three.dvd_mul.mp this with h5 | hp3
      · omega
      · rcases (Nat.dvd_prime hp_prime).mp hp3 with h' | h' <;> omega
  have h4_dvd_sigma : ∀ r : ℕ, 4 ∣ sigmaNo3 (3 ^ r * M0) := by
    intro r
    rw [sigmaNo3_mul_three_pow r M0 h3_ndvd_M0]
    set e := M0.factorization p
    have hdvd : p ^ e ∣ M0 := Nat.ordProj_dvd M0 p
    set R := M0 / p ^ e
    have hM0_eq : M0 = p ^ e * R := (Nat.mul_div_cancel' hdvd).symm
    have hcop : Nat.Coprime (p ^ e) R := by
      refine Nat.Coprime.pow_left e (hp_prime.coprime_iff_not_dvd.mpr ?_)
      intro hpR
      have : p ^ (e + 1) ∣ M0 := by
        obtain ⟨t, ht⟩ := hpR; exact ⟨t, by rw [hM0_eq, ht, pow_succ]; ring⟩
      have := (hp_prime.pow_dvd_iff_le_factorization hM0_pos).mp this
      omega
    rw [hM0_eq, sum_divisors_mul_coprime hcop]
    obtain ⟨j, hj⟩ := hodd_M0
    rw [hj]
    exact dvd_mul_of_dvd_left (dvd_trans (by omega : 4 ∣ p + 1)
      (dvd_sum_divisors_prime_pow_odd hp_prime j)) _
  have hG36_div16 : ∀ r : ℕ, (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 (3 ^ (r + 1) * M0) := by
    intro r
    set N := 3 ^ r * M0
    have hN_odd : N % 2 = 1 := by
      dsimp [N, M0]
      have hp2 : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
      have hlin : (12 * m + 5 * p) % 2 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod 12, Nat.mul_mod 5, hp2]; norm_num
      exact odd_mul_mod_two (odd_pow_mod_two (by decide) _)
        (odd_mul_mod_two (odd_pow_mod_two hp2 _) hlin)
    set K := N / 2
    have hN_eq : N = 2 * K + 1 := by omega
    have harg : 3 ^ (r + 1) * M0 = 6 * K + 3 := by
      have : 3 ^ (r + 1) * M0 = 3 * N := by dsimp [N]; rw [pow_succ']; ring
      omega
    rw [harg]
    have h1 := (G36_6k3_mod32 K).of_dvd (by decide : (16 : ℤ) ∣ 32)
    rw [← hN_eq] at h1
    have h4 : (4 : ℤ) ∣ (sigmaNo3 N : ℤ) := Int.ofNat_dvd.mpr (h4_dvd_sigma r)
    have h16_1 : (16 : ℤ) ∣ 12 * (sigmaNo3 N : ℤ) := by
      obtain ⟨c, hc⟩ := h4; exact ⟨3 * c, by rw [hc]; ring⟩
    have h16_2 : (16 : ℤ) ∣ 16 * coeff K (X * 𝔣 12 ^ 3) := dvd_mul_right 16 _
    exact Int.modEq_zero_iff_dvd.mp (h1.trans (Int.modEq_zero_iff_dvd.mpr (dvd_add h16_1 h16_2)))
  constructor
  · have h := hG36_div16 (4 * α + 1)
    simpa [M0, show (4 * α + 1) + 1 = 4 * α + 2 by ring, mul_assoc] using h
  · have h := hG36_div16 0
    simpa [M0, mul_assoc] using h

end MetaMathlibExt

