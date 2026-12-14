/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Real parametric two-adic dissection of the Euler product

Split each positive Euler product into odd and even factors. In logarithms, a factor of the
parametric dissection is the difference of two successive weighted Euler logarithms. A ratio
bound proves summability of these logarithms for every real parameter, including negative ones.

* Christophe Vignat and Michael Milgram, *Curious Multisection Identities by Index Factorization*,
  Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 19, equation (150).
-/

open Filter
open scoped Topology

namespace MetaMathlibExt
namespace parametricEulerDissectionProof

private def term (a r : ℝ) (k : ℕ) : ℝ := 1 - a * r ^ k

private noncomputable def logProduct (a r : ℝ) : ℝ :=
  ∑' k : ℕ, Real.log (term a r k)

private theorem term_pos {a r : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (k : ℕ) : 0 < term a r k := by
  have h : a * r ^ k ≤ a := mul_le_of_le_one_right ha (pow_le_one₀ hr hr₁)
  dsimp [term]
  linarith

private theorem summable_log_term (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun k : ℕ => Real.log (term a r k) := by
  have h := (summable_geometric_of_lt_one hr hr₁).mul_left (-a)
  simpa only [term, neg_mul, sub_eq_add_neg] using Real.summable_log_one_add_of_summable h

private theorem tprod_term_eq_exp {a r : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hr : 0 ≤ r)
    (hr₁ : r < 1) : (∏' k : ℕ, term a r k) = Real.exp (logProduct a r) := by
  exact (Real.rexp_tsum_eq_tprod (term_pos ha ha₁ hr hr₁.le)
    (summable_log_term a hr hr₁)).symm

-- Uniformly for `x ≤ q`, the negative logarithm is bounded by a multiple of `x`.
private theorem log_one_sub_bound {q x : ℝ} (hq : q < 1) (hx : 0 ≤ x) (hxq : x ≤ q) :
    ‖Real.log (1 - x)‖ ≤ x / (1 - q) := by
  have hx' : 0 < 1 - x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hx'.le (by linarith)), ← Real.log_inv]
  calc
    Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx')
    _ = x / (1 - x) := by field_simp [hx'.ne']; ring
    _ ≤ x / (1 - q) := div_le_div_of_nonneg_left hx (by linarith) (by linarith)

private theorem logProduct_bound {q r : ℝ} (hq : q < 1) (hr : 0 ≤ r) (hrq : r ≤ q) :
    ‖logProduct r r‖ ≤ (1 - q)⁻¹ ^ 2 * r := by
  have hr₁ : r < 1 := hrq.trans_lt hq
  have hg := (summable_geometric_of_lt_one hr hr₁).mul_left (r / (1 - q))
  have hpoint (k : ℕ) : ‖Real.log (term r r k)‖ ≤ (r / (1 - q)) * r ^ k := by
    rw [div_mul_eq_mul_div]
    exact log_one_sub_bound hq (mul_nonneg hr (pow_nonneg hr _))
      ((mul_le_of_le_one_right hr (pow_le_one₀ hr hr₁.le)).trans hrq)
  calc
    ‖logProduct r r‖ ≤ ∑' k : ℕ, (r / (1 - q)) * r ^ k :=
      tsum_of_norm_bounded hg.hasSum hpoint
    _ = (r / (1 - q)) * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr₁]
    _ ≤ (r / (1 - q)) * (1 - q)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hr (by linarith))
      exact inv_anti₀ (by linarith) (by linarith)
    _ = _ := by rw [div_eq_mul_inv]; ring

-- A logarithmic version of the even/odd residue-class split.
private theorem logProduct_split {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    logProduct r r = logProduct r (r ^ 2) + logProduct (r ^ 2) (r ^ 2) := by
  let e := (Equiv.prodComm (Fin 2) ℕ).trans (Nat.divModEquiv 2).symm
  have h := e.hasSum_iff.mpr (summable_log_term r hr hr₁).hasSum
  let g (i : Fin 2) := logProduct (r * r ^ i.val) (r ^ 2)
  have hf := h.prod_fiberwise (g := g) (by
    intro i
    have hsq := pow_lt_one₀ hr hr₁ (by decide : (2 : ℕ) ≠ 0)
    apply (summable_log_term (r * r ^ i.val) (pow_nonneg hr _) hsq).hasSum.congr_fun
    intro n
    change Real.log (1 - r * r ^ (n * 2 + i.val)) =
      Real.log (1 - (r * r ^ i.val) * (r ^ 2) ^ n)
    rw [pow_add, Nat.mul_comm n 2, pow_mul]
    congr 1
    ring)
  have v := hf.unique (hasSum_fintype g)
  rw [Fin.sum_univ_two] at v
  simpa [g, pow_two, logProduct] using v

private def dyadic (q : ℝ) (j : ℕ) : ℝ := q ^ (2 ^ j : ℕ)

private theorem dyadic_succ (q : ℝ) (j : ℕ) : dyadic q (j + 1) = dyadic q j ^ 2 := by
  rw [dyadic, pow_succ (2 : ℕ), pow_mul, dyadic]

private theorem dyadic_pos {q : ℝ} (hq : 0 < q) (j : ℕ) : 0 < dyadic q j :=
  pow_pos hq _

private theorem dyadic_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (j : ℕ) :
    dyadic q j ≤ q := by
  simpa only [dyadic, pow_one] using pow_le_pow_of_le_one hq₀ hq₁
    (Nat.succ_le_iff.mpr (show 0 < (2 : ℕ) ^ j by positivity))

-- The ratio of neighboring bounds is `|p| * q^(2^j)`, tending to zero for every real `p`.
private theorem summable_dyadic_majorant {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (p : ℝ) :
    Summable fun j : ℕ => |p| ^ j * dyadic q j := by
  have hlim : Tendsto (fun j : ℕ => |p| * q ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁)
  have hsmall := hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hsmall] with j hj
  have hnonneg (n : ℕ) : 0 ≤ |p| ^ n * dyadic q n :=
    mul_nonneg (pow_nonneg (abs_nonneg p) _) (pow_nonneg hq₀ _)
  have hqj : dyadic q j ≤ q ^ j :=
    pow_le_pow_of_le_one hq₀ hq₁.le (show j < 2 ^ j from Nat.lt_two_pow_self).le
  have hj' : |p| * dyadic q j ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hqj (abs_nonneg p)).trans hj.le
  simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  calc
    |p| ^ (j + 1) * dyadic q (j + 1) = (|p| * dyadic q j) * (|p| ^ j * dyadic q j) := by
      rw [pow_succ, dyadic_succ]; ring
    _ ≤ 1 / 2 * (|p| ^ j * dyadic q j) := mul_le_mul_of_nonneg_right hj' (hnonneg j)

private noncomputable def weightedLog (q p : ℝ) (j : ℕ) : ℝ :=
  p ^ j * logProduct (dyadic q j) (dyadic q j)

private theorem summable_weightedLog {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (p : ℝ) :
    Summable (weightedLog q p) := by
  apply ((summable_dyadic_majorant hq₀.le hq₁ p).mul_left ((1 - q)⁻¹ ^ 2)).of_norm_bounded
  intro j
  rw [weightedLog, norm_mul, norm_pow, Real.norm_eq_abs p]
  calc
    |p| ^ j * ‖logProduct (dyadic q j) (dyadic q j)‖
      ≤ |p| ^ j * ((1 - q)⁻¹ ^ 2 * dyadic q j) :=
        mul_le_mul_of_nonneg_left
          (logProduct_bound hq₁ (dyadic_pos hq₀ j).le (dyadic_le hq₀.le hq₁.le j)) (by positivity)
    _ = _ := by ring

-- The logarithm of one dissection factor is the difference of consecutive weighted logs.
private theorem factor_eq_exp {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (p : ℝ) (j : ℕ) :
    ((∏' k : ℕ, term (dyadic q j) (dyadic q (j + 1)) k) /
        (∏' k : ℕ, term (dyadic q (j + 1)) (dyadic q (j + 1)) k) ^ (p - 1)) ^ (p ^ j) =
      Real.exp (weightedLog q p j - weightedLog q p (j + 1)) := by
  let r := dyadic q j
  have hr₀ : 0 < r := dyadic_pos hq₀ j
  have hr₁ : r < 1 := (dyadic_le hq₀.le hq₁.le j).trans_lt hq₁
  have hs₀ : 0 < r ^ (2 : ℕ) := pow_pos hr₀ _
  have hs₁ : r ^ (2 : ℕ) < 1 := pow_lt_one₀ hr₀.le hr₁ (by decide)
  rw [dyadic_succ]
  change ((∏' k : ℕ, term r (r ^ 2) k) /
      (∏' k : ℕ, term (r ^ 2) (r ^ 2) k) ^ (p - 1)) ^ (p ^ j) = _
  rw [tprod_term_eq_exp hr₀.le hr₁ hs₀.le hs₁, tprod_term_eq_exp hs₀.le hs₁ hs₀.le hs₁]
  have hodd : 0 < Real.exp (logProduct r (r ^ 2)) := Real.exp_pos _
  have heven : 0 < Real.exp (logProduct (r ^ 2) (r ^ 2)) ^ (p - 1) :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  rw [Real.rpow_def_of_pos (div_pos hodd heven), Real.log_div hodd.ne' heven.ne',
    Real.log_rpow (Real.exp_pos _) (p - 1)]
  simp only [Real.log_exp]
  rw [show weightedLog q p j = p ^ j * logProduct r r from rfl,
    show weightedLog q p (j + 1) = (p ^ j * p) * logProduct (r ^ 2) (r ^ 2) by
      rw [weightedLog, dyadic_succ, pow_succ]]
  rw [logProduct_split hr₀.le hr₁]
  congr 1
  ring

end parametricEulerDissectionProof

open parametricEulerDissectionProof in
/-- **Parametric 2-adic dissection of the Euler function for real q.** Let $q$ and $p$ be real
numbers with $0 < q < 1$, and write $(a; r)_\infty = \prod_{k \ge 0} (1 - a r^k)$ for real $a$
and $r$ (an unconditional infinite product). Then, with real exponents $p - 1$ and $p^j$,
$$\prod_{j \ge 0} \left( \frac{(q^{2^j}; q^{2^{j+1}})_\infty}
{(q^{2^{j+1}}; q^{2^{j+1}})_\infty^{\,p-1}} \right)^{p^j} = (q; q)_\infty.$$

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 19, second display, real case (`jis-2024-24.5.5-prop-19`). -/
public theorem tprod_qPochhammer_twoAdic_parametric (q p : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - q ^ 2 ^ j * (q ^ 2 ^ (j + 1)) ^ k))
        / (∏' k : ℕ, (1 - q ^ 2 ^ (j + 1) * (q ^ 2 ^ (j + 1)) ^ k)) ^ (p - 1)) ^ (p ^ j)
      = ∏' k : ℕ, (1 - q * q ^ k) := by
  have hw := summable_weightedLog hq₀ hq₁ p
  have hs := (summable_nat_add_iff 1).2 hw
  have hd := hw.sub hs
  have htail := hw.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at htail
  have hsum : (∑' j : ℕ, (weightedLog q p j - weightedLog q p (j + 1))) =
      weightedLog q p 0 := by
    rw [hw.tsum_sub hs]
    linarith only [htail]
  have hp : HasProd (fun j : ℕ => Real.exp (weightedLog q p j - weightedLog q p (j + 1)))
      (Real.exp (∑' j : ℕ, (weightedLog q p j - weightedLog q p (j + 1)))) := by
    exact hd.hasSum.rexp.congr_fun fun _ => rfl
  change (∏' j : ℕ, ((∏' k : ℕ, term (dyadic q j) (dyadic q (j + 1)) k) /
      (∏' k : ℕ, term (dyadic q (j + 1)) (dyadic q (j + 1)) k) ^ (p - 1)) ^ (p ^ j)) =
    ∏' k : ℕ, term q q k
  rw [tprod_congr (factor_eq_exp hq₀ hq₁ p), hp.tprod_eq, hsum,
    tprod_term_eq_exp hq₀.le hq₁ hq₀.le hq₁]
  simp only [weightedLog, dyadic, pow_zero, pow_one, one_mul]

end MetaMathlibExt
