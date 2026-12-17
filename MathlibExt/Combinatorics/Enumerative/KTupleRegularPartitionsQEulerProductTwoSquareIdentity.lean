/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import MathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct
import MathlibExt.NumberTheory.ModularForms.QParamProduct
public import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct

/-!
# The theta identity for the second Euler product

The Euler products `f_k = ∏_{m ≥ 1} (1 - q^{k m})` satisfy
`f_2^2 = f_4 (1 + 2 ∑_{n ≥ 1} (-1)^n q^{2n^2})`. The proof specializes the
Jacobi triple product at `z = -1` and transfers the resulting identity of Euler
functions to integer power series through their `q`-expansions. The one-sided
sum is encoded by `positiveUnilateralSeries`.

## References

* Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
  and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Corollary 3,
  equation f22/f4.
* The analytic part of the proof is adapted from `hasSum_signedTwiceSquare` and
  `signedTwiceSquare_mul_euler_four` in
  `MathlibExt.Combinatorics.Enumerative.Partition.MercaTwiceSquareSum`, `square_sum` in
  `MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection`, `odd_minus_prod`
  in `MathlibExt.Combinatorics.Enumerative.Partition.OddDistinctsPentagonalRecurrence`, and the
  transfer lemmas `represents_euler`, `Represents.mul`, `Represents.eq_of_eval` and
  `eulerFunction_ne_zero` (formerly that module's `euler_ne`), now in
  `MathlibExt.Combinatorics.Enumerative.Partition.QSeriesTransfer`.
-/

open PowerSeries
open UpperHalfPlane Function

namespace MetaMathlibExt

@[expose] public section

/-! ### Coefficients of the theta factor -/

private lemma twiceSquare_injective : Function.Injective (fun k : ℕ => 2 * k ^ 2) := by
  apply StrictMono.injective
  intro a b hab
  simpa only using Nat.mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hab (Nat.zero_le a) (by decide : (2 : ℕ) ≠ 0))
    (by decide : 0 < (2 : ℕ))

private lemma le_twiceSquare (k : ℕ) : k ≤ 2 * k ^ 2 :=
  (Nat.le_self_pow two_ne_zero k).trans (by simp [two_mul])

private theorem coeff_unilateral_at (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff (2 * k ^ 2)
        (positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n)) =
      (-1 : ℤ) ^ k := by
  simp only [positiveUnilateralSeries, PowerSeries.coeff_mk]
  refine (Finset.sum_eq_single_of_mem k (Finset.mem_Icc.mpr ⟨hk, le_twiceSquare k⟩)
    fun m _ hm => ?_).trans ?_
  · exact ite_eq_right fun h => hm (twiceSquare_injective h)
  · simp

private theorem coeff_unilateral_off {n : ℕ}
    (hn : n ∉ Set.range (fun k : ℕ => 2 * k ^ 2)) :
    PowerSeries.coeff n
        (positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n)) = 0 := by
  simp only [positiveUnilateralSeries, PowerSeries.coeff_mk]
  exact Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hn ⟨m, h⟩

private theorem coeff_two_mul_unilateral (n : ℕ) :
    PowerSeries.coeff n (2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) =
      2 * PowerSeries.coeff n (positiveUnilateralSeries (fun n => 2 * n ^ 2)
        (fun n => (-1 : ℤ) ^ n)) := by
  rw [two_mul (positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n)), map_add]
  ring

private theorem theta_coeff_zero :
    PowerSeries.coeff 0 (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) = 1 := by
  have hU : PowerSeries.coeff 0 (positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) = 0 := by
    simp only [positiveUnilateralSeries, PowerSeries.coeff_mk]
    have hI : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    rw [hI, Finset.sum_empty]
  simp only [map_add, coeff_two_mul_unilateral, hU, PowerSeries.coeff_one]
  simp

private theorem theta_coeff_at (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff (2 * k ^ 2) (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) = 2 * (-1 : ℤ) ^ k := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have h0 : 2 * k ^ 2 ≠ 0 := by omega
  simp only [map_add, coeff_two_mul_unilateral, coeff_unilateral_at k hk,
    PowerSeries.coeff_one, ite_eq_right h0, zero_add]

private theorem theta_coeff_off {n : ℕ} (hn : n ∉ Set.range (fun k : ℕ => 2 * k ^ 2)) :
    PowerSeries.coeff n (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) = 0 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, by decide⟩
  simp only [map_add, coeff_two_mul_unilateral, coeff_unilateral_off hn,
    PowerSeries.coeff_one, ite_eq_right hn0, mul_zero, add_zero]

/-! ### Euler functions on the unit disk -/

private lemma eulerFunction_ne_zero_of_norm_lt_one {r : ℂ} (hr : ‖r‖ < 1) :
    eulerFunction r ≠ 0 := by
  rw [eulerFunction_eq_tprod hr]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have he' : r ^ (n + 1) = 1 := by linear_combination -he
    have hlt := pow_lt_one₀ (norm_nonneg r) hr (Nat.succ_ne_zero n)
    rwa [← norm_pow, he', norm_one, lt_self_iff_false] at hlt
  · simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg r) hr).mul_right ‖r‖

private lemma theta_square_sum {q : ℂ} (h : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n * n))
      (eulerFunction q ^ 2 / eulerFunction (q ^ 2)) := by
  obtain ⟨hs, _, hj⟩ :=
    Analysis.SpecialFunctions.JacobiTripleProduct.jacobi_triple_product (-1) q (by norm_num) h
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h two_ne_zero
  have e2ne : eulerFunction (q ^ 2) ≠ 0 := eulerFunction_ne_zero_of_norm_lt_one hq2
  have even := (hasProd_eulerFunction hq2).congr_fun
    (g := fun n : ℕ ↦ 1 - q ^ (2 * n + 2)) fun n ↦ by ring
  have odd : HasProd (fun n : ℕ => 1 - q ^ (2 * n + 1))
      (eulerFunction q / eulerFunction (q ^ 2)) := by
    have hm : Multipliable (fun n : ℕ => 1 - q ^ (2 * n + 1)) := by
      have hsum : Summable (fun n : ℕ => ‖q ^ (2 * n + 1)‖) := by
        have hg := summable_geometric_of_lt_one (norm_nonneg _) hq2
        refine (hg.mul_right (‖q‖ ^ 1)).congr fun n => ?_
        rw [norm_pow, norm_pow, ← pow_mul, ← pow_add]
      have hmul : Multipliable (fun n : ℕ => 1 + (-1) * q ^ (2 * n + 1)) := by
        apply multipliable_one_add_of_summable
        refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (by simp)
      simpa [sub_eq_add_neg] using hmul
    have hodd : HasProd (fun k : ℕ => (fun n : ℕ => 1 - q ^ (n + 1)) (2 * k + 1))
        (eulerFunction (q ^ 2)) := by
      refine (hasProd_eulerFunction hq2).congr_fun fun k => ?_
      simp only [← pow_mul]
      ring_nf
    have hall := HasProd.even_mul_odd (f := fun n : ℕ => 1 - q ^ (n + 1)) hm.hasProd hodd
    have huniq := hall.unique (hasProd_eulerFunction h)
    have hval : eulerFunction q / eulerFunction (q ^ 2) = ∏' n : ℕ, (1 - q ^ (2 * n + 1)) := by
      rw [← huniq, mul_div_assoc, div_self e2ne, mul_one]
    rw [hval]
    exact hm.hasProd
  have hp := ((even.mul odd).mul odd).tprod_eq
  simp only [inv_neg, inv_one, neg_one_mul, ← sub_eq_add_neg] at hj
  rw [hp] at hj
  convert hs.hasSum using 1
  · funext n
    rw [← zpow_natCast, Int.toNat_of_nonneg (mul_self_nonneg n)]
  · rw [hj]
    field_simp [e2ne]

/-! ### Transfer to integer power series -/

local notation "𝕢" => Periodic.qParam 1

private lemma hasSum_thetaFactor {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ((1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)).coeff n : ℂ) * q ^ n)
      (eulerFunction (q ^ 2) ^ 2 / eulerFunction (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hs := theta_square_sum hq2
  rw [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] at hs
  let term (z : ℤ) : ℂ := (-1 : ℂ) ^ z * (q ^ 2) ^ (z * z)
  change HasSum term _ at hs
  have hneg (k : ℕ) : term (-(k : ℤ)) = term k := by
    simp only [term, neg_mul_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hterm (k : ℕ) : term k = (-1 : ℂ) ^ k * q ^ (2 * k ^ 2) := by
    have hexp : (k : ℤ) * (k : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by push_cast; ring
    simp only [term, hexp, zpow_natCast, ← pow_mul]
  have hp := hs.nat_add_neg.sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
  have hzero : term 0 = 1 := by simp [term]
  rw [hzero, add_sub_cancel_right] at hp
  apply (twiceSquare_injective.hasSum_iff ?_).mp
  · refine hp.congr_fun fun k => ?_
    simp only [Function.comp_apply, hneg, hterm]
    by_cases hk : k = 0
    · subst k
      norm_num [theta_coeff_zero]
    · simp only [theta_coeff_at k (Nat.pos_of_ne_zero hk), ite_eq_right hk, sub_zero,
        Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_neg, Int.cast_one]
      ring
  · intro n hn
    simp [theta_coeff_off hn]

private theorem theta_mul_euler_four :
    (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n)) *
      qEulerProduct 4 = qEulerProduct 2 ^ 2 := by
  have hT : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ ((1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)).coeff n : ℂ) * 𝕢 τ ^ n)
      (eulerFunction ((𝕢 τ) ^ 2) ^ 2 / eulerFunction ((𝕢 τ) ^ 4)) :=
    fun τ => hasSum_thetaFactor (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  have rep_euler : ∀ k : ℕ, k ≠ 0 → ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ ((qEulerProduct k).coeff n : ℂ) * 𝕢 τ ^ n)
        (eulerFunction ((𝕢 τ) ^ k)) := by
    intro k hk τ
    rw [qEulerProduct_eq_expand k hk]
    have lt1 : ‖𝕢 τ‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hk1 : ‖𝕢 τ ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) lt1 hk
    have inj : Function.Injective (k * ·) := mul_right_injective₀ hk
    apply (inj.hasSum_iff ?_).mp
    · refine (hasSum_eulerFunction_pentagonalSeries hk1).congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
      congr 1
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨m, rfl⟩ := hn
        simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
      · simp [coeff_pentagonalSeries_eq_zero _ hn]
    · intro n hn
      have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
      simp [coeff_expand_of_not_dvd _ _ _ hd]
  have h₂ := rep_euler 2 two_ne_zero
  have h₄ := rep_euler 4 (by decide)
  have mul_hasSum : ∀ (F G : ℤ⟦X⟧) (f g : ℂ → ℂ),
      (∀ τ : ℍ, HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * 𝕢 τ ^ n) (f (𝕢 τ))) →
      (∀ τ : ℍ, HasSum (fun n : ℕ ↦ (G.coeff n : ℂ) * 𝕢 τ ^ n) (g (𝕢 τ))) →
      ∀ τ : ℍ, HasSum (fun n : ℕ ↦ ((F * G).coeff n : ℂ) * 𝕢 τ ^ n)
        ((fun q ↦ f q * g q) (𝕢 τ)) := by
    intro F G f g hf hg τ
    let ι := Int.castRingHom ℂ
    simpa [← map_mul, coeff_map, ι] using
      ModularCurve.hasSum_qParam_mul 1 one_pos (map ι F) (map ι G)
        (fun z ↦ f (𝕢 z)) (fun z ↦ g (𝕢 z))
        (by simpa [coeff_map, ι] using hf)
        (by simpa [coeff_map, ι] using hg) τ
  have h₂sq : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (((qEulerProduct 2) ^ 2).coeff n : ℂ) * 𝕢 τ ^ n)
      ((fun q ↦ eulerFunction (q ^ 2) ^ 2) (𝕢 τ)) := by
    simpa only [pow_two] using
      mul_hasSum (qEulerProduct 2) (qEulerProduct 2) (fun q ↦ eulerFunction (q ^ 2))
        (fun q ↦ eulerFunction (q ^ 2)) h₂ h₂
  have hT4 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (((1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) * qEulerProduct 4).coeff n : ℂ) * 𝕢 τ ^ n)
      ((fun q ↦ (eulerFunction (q ^ 2) ^ 2 / eulerFunction (q ^ 4)) * eulerFunction (q ^ 4))
        (𝕢 τ)) :=
    mul_hasSum (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n))
      (qEulerProduct 4) (fun q ↦ eulerFunction (q ^ 2) ^ 2 / eulerFunction (q ^ 4))
      (fun q ↦ eulerFunction (q ^ 4)) hT h₄
  have heq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      ((fun z ↦ (eulerFunction (z ^ 2) ^ 2 / eulerFunction (z ^ 4)) * eulerFunction (z ^ 4)) q) =
        (fun z ↦ eulerFunction (z ^ 2) ^ 2) q := by
    intro q _ hq
    have hq4 : ‖q ^ 4‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
    have e4ne : eulerFunction (q ^ 4) ≠ 0 := eulerFunction_ne_zero_of_norm_lt_one hq4
    exact div_mul_cancel₀ _ e4ne
  have eq_of_eval_gen : ∀ (F G : ℤ⟦X⟧) (f g : ℂ → ℂ),
      (∀ τ : ℍ, HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * 𝕢 τ ^ n) (f (𝕢 τ))) →
      (∀ τ : ℍ, HasSum (fun n : ℕ ↦ (G.coeff n : ℂ) * 𝕢 τ ^ n) (g (𝕢 τ))) →
      (∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → f q = g q) → F = G := by
    intro F G f g hf hg heq
    have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
      simp [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
    have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
    let c (m : ℕ) : ℂ := (F.coeff m : ℂ) - G.coeff m
    have hh := hasFPowerSeriesOnBall_cuspFunction (c := c) one_pos han (fun τ ↦ by
      have he := heq _ (Periodic.qParam_ne_zero _) (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
      simpa [c, smul_eq_mul, sub_mul, he] using (hf τ).sub (hg τ))
    rw [hzero] at hh
    have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
    apply PowerSeries.ext
    intro n
    have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) n).mp
      (congrFun hz n)
    simpa [c, sub_eq_zero] using hc
  exact eq_of_eval_gen ((1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2)
      (fun n => (-1 : ℤ) ^ n)) * qEulerProduct 4) (qEulerProduct 2 ^ 2)
    (fun q ↦ (eulerFunction (q ^ 2) ^ 2 / eulerFunction (q ^ 4)) * eulerFunction (q ^ 4))
    (fun q ↦ eulerFunction (q ^ 2) ^ 2) hT4 h₂sq heq

/--
**The theta identity for the second Euler product.** Write
$f_k = \prod_{i \ge 1} (1 - q^{ki})$ for the Euler products, as integer power series in $q$. Then
$$f_2^2 = f_4 \left(1 + 2 \sum_{n \ge 1} (-1)^n q^{2n^2}\right).$$
This is the identity for $f_2^2 / f_4$ with the denominator cleared.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Corollary 3, equation
f22/f4.
-/
public theorem qEulerProduct_two_square_identity :
    qEulerProduct 2 ^ 2 = qEulerProduct 4 *
      (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n)) := by
  rw [mul_comm]
  exact theta_mul_euler_four.symm

end

end MetaMathlibExt
