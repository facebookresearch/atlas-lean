/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Expansion for the standard quadratic phase

`MetaMathlibExt.quadraticPhaseMultiIndices` indexes monomials of bounded total degree.
`MetaMathlibExt.quadraticPhaseGaussianMoment` gives their Gaussian moments.

## Main results

* `MetaMathlibExt.standard_quadratic_phase_expansion`: the asymptotic expansion for
  an analytic amplitude on a compact neighbourhood of zero.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer,
*Analytic Combinatorics in Several Variables*, expanded second edition,
Cambridge University Press, 2024, §5.1, Theorem 5.1, printed p. 131;
§5.2, Proposition 5.6, Corollary 5.7 and proof of Theorem 5.1,
printed pp. 135–137.
https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=131
-/

namespace MetaMathlibExt

@[expose] public section

open scoped BigOperators
open MeasureTheory

def quadraticPhaseMultiIndices (m L : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (L + 1)).filter
    (fun α => ∑ j, α j ≤ L)

noncomputable def quadraticPhaseGaussianMoment (m : ℕ) (α : Fin m → ℕ) : ℝ :=
  if ∃ j, Odd (α j) then 0
  else Real.pi ^ ((m : ℝ) / 2) *
    ∏ j, (Nat.factorial (α j) : ℝ) /
      ((4 : ℝ) ^ (α j / 2) * (Nat.factorial (α j / 2) : ℝ))

private theorem mem_quadraticPhaseMultiIndices (m L : ℕ) (α : Fin m → ℕ) :
    α ∈ quadraticPhaseMultiIndices m L ↔ ∑ j, α j ≤ L := by
  classical
  simp only [quadraticPhaseMultiIndices, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun j => ?_, h⟩
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)).trans h)

private theorem partialSum_eq_monomials (m L : ℕ)
    (a : (Fin m → ℕ) → ℂ) (p : FormalMultilinearSeries ℝ (Fin m → ℝ) ℂ)
    (hcoeff : ∀ (n : ℕ) (x : Fin m → ℝ),
      p n (fun _ => x) =
        ∑ α ∈ (quadraticPhaseMultiIndices m n).filter (fun α => ∑ j, α j = n),
          a α * ∏ j, (x j : ℂ) ^ (α j)) (x : Fin m → ℝ) :
    p.partialSum (L + 1) x =
      ∑ α ∈ quadraticPhaseMultiIndices m L, a α * ∏ j, (x j : ℂ) ^ (α j) := by
  classical
  have heq (n : ℕ) (hn : n ∈ Finset.range (L + 1)) :
      (quadraticPhaseMultiIndices m n).filter (fun α => ∑ j, α j = n) =
        (quadraticPhaseMultiIndices m L).filter (fun α => ∑ j, α j = n) := by
    ext α
    simp only [Finset.mem_filter, mem_quadraticPhaseMultiIndices]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hn), rfl⟩
    · rintro ⟨h, he⟩
      exact ⟨he.le, he⟩
  rw [FormalMultilinearSeries.partialSum]
  simp_rw [hcoeff]
  calc
    _ = ∑ n ∈ Finset.range (L + 1),
        ∑ α ∈ (quadraticPhaseMultiIndices m L).filter (fun α => ∑ j, α j = n),
          a α * ∏ j, (x j : ℂ) ^ (α j) := by
      exact Finset.sum_congr rfl (fun n hn => by rw [heq n hn])
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun α hα =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_quadraticPhaseMultiIndices m L α).mp hα))) _

private theorem partialSum_norm_le (m L : ℕ)
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) ℂ) (x : Fin m → ℝ) :
    ‖p.partialSum (L + 1) x‖ ≤
      (∑ n ∈ Finset.range (L + 1), ‖p n‖) * (max 1 ‖x‖) ^ L := by
  classical
  rw [FormalMultilinearSeries.partialSum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hxn : ‖p n (fun _ => x)‖ ≤ ‖p n‖ * ‖x‖ ^ n := by
    simpa using (p n).le_opNorm (fun _ => x)
  refine hxn.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc
    ‖x‖ ^ n ≤ max 1 ‖x‖ ^ n := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ (Finset.mem_range.mp hn))

private theorem global_taylor_remainder_bound (m L : ℕ)
    (N : Set (Fin m → ℝ)) (hNcompact : IsCompact N)
    (hNnhds : N ∈ nhds (0 : Fin m → ℝ))
    (A : (Fin m → ℝ) → ℂ) (hA : ContinuousOn A N)
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) ℂ)
    (hTaylor : HasFPowerSeriesAt A p 0) :
    ∃ C ≥ 0, ∀ x : Fin m → ℝ,
      ‖N.indicator A x - p.partialSum (L + 1) x‖ ≤ C * ‖x‖ ^ (L + 1) := by
  classical
  obtain ⟨M, hM⟩ := hNcompact.exists_bound_of_continuousOn hA
  have hM0 : 0 ≤ M := (norm_nonneg (A 0)).trans (hM 0 (mem_of_mem_nhds hNnhds))
  obtain ⟨C, hC⟩ := (hTaylor.isBigO_sub_partialSum_pow (L + 1)).bound
  have he : ∀ᶠ x in nhds (0 : Fin m → ℝ),
      ‖N.indicator A x - p.partialSum (L + 1) x‖ ≤ C * ‖x‖ ^ (L + 1) := by
    filter_upwards [hC, hNnhds] with x hx hNx
    simpa only [zero_add, Set.indicator_of_mem hNx, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg x) _)] using hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  let δ := min r 1
  have hδ : 0 < δ := lt_min hr zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let B := ∑ n ∈ Finset.range (L + 1), ‖p n‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let D := (M + B) / δ ^ (L + 1)
  have hD : 0 ≤ D := div_nonneg (add_nonneg hM0 hB) (pow_nonneg hδ.le _)
  refine ⟨max C D, le_trans hD (le_max_right _ _), fun x => ?_⟩
  by_cases hx : ‖x‖ < δ
  · have hx' : dist x 0 < r := by
      simpa only [dist_zero_right] using hx.trans_le (min_le_left _ _)
    exact (hball hx').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (norm_nonneg _) _))
  have hδx : δ ≤ ‖x‖ := le_of_not_gt hx
  have hAx : ‖N.indicator A x‖ ≤ M := by
    by_cases hNx : x ∈ N
    · simpa only [Set.indicator_of_mem hNx] using hM x hNx
    · simpa only [Set.indicator_of_notMem hNx, norm_zero] using hM0
  have hPx := partialSum_norm_le m L p x
  have hbound : ‖N.indicator A x - p.partialSum (L + 1) x‖ ≤
      M + B * (max 1 ‖x‖) ^ L := (norm_sub_le _ _).trans (add_le_add hAx hPx)
  have hfinal : M + B * (max 1 ‖x‖) ^ L ≤ D * ‖x‖ ^ (L + 1) := by
    by_cases hx1 : ‖x‖ ≤ 1
    · rw [max_eq_left hx1, one_pow, mul_one]
      dsimp [D]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos hδ _)).mpr
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hδ.le hδx _) (add_nonneg hM0 hB)
    · have hx1' : 1 ≤ ‖x‖ := (lt_of_not_ge hx1).le
      rw [max_eq_right hx1']
      have hpow : 1 ≤ ‖x‖ ^ (L + 1) := one_le_pow₀ hx1'
      have hPL : ‖x‖ ^ L ≤ ‖x‖ ^ (L + 1) := pow_le_pow_right₀ hx1' (Nat.le_succ L)
      have hδpow : δ ^ (L + 1) ≤ 1 := pow_le_one₀ hδ.le hδ1
      have hMD : M + B ≤ D := (le_div_iff₀ (pow_pos hδ _)).mpr
        (mul_le_of_le_one_right (add_nonneg hM0 hB) hδpow)
      calc
        M + B * ‖x‖ ^ L ≤ (M + B) * ‖x‖ ^ (L + 1) := by
          calc
            _ ≤ M * ‖x‖ ^ (L + 1) + B * ‖x‖ ^ (L + 1) :=
              add_le_add (le_mul_of_one_le_right hM0 hpow)
                (mul_le_mul_of_nonneg_left hPL hB)
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hMD (pow_nonneg (norm_nonneg _) _)
  exact (hbound.trans hfinal).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg (norm_nonneg _) _))

private theorem integrable_monomial_gaussian (m : ℕ) (α : Fin m → ℕ)
    (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : Fin m → ℝ =>
      (∏ j, (x j : ℂ) ^ α j) * (Real.exp (-t * ∑ j, (x j) ^ 2) : ℂ)) := by
  classical
  have h1 (j : Fin m) : Integrable (fun x : ℝ =>
      (x : ℂ) ^ α j * (Real.exp (-t * x ^ 2) : ℂ)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq ht
      (show (-1 : ℝ) < (α j : ℝ) from lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
    simp only [Real.rpow_natCast] at h
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using
      (h.ofReal : Integrable (fun x => ((x ^ α j * Real.exp (-t * x ^ 2) : ℝ) : ℂ)))
  have h := Integrable.fintype_prod h1
  rw [← volume_pi] at h
  apply h.congr
  filter_upwards with x
  simp only [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum,
    ← Finset.mul_sum]

private theorem integrable_norm_pow_gaussian (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    Integrable (fun x : Fin m → ℝ => ‖x‖ ^ k * Real.exp (-∑ j, (x j) ^ 2)) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have h1 : Integrable (fun x : ℝ => |x| ^ k * Real.exp (-x ^ 2)) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1 : ℝ))
      (show (-1 : ℝ) < (k : ℝ) from lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))).norm
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _), neg_one_mul] using h
  have hi (j : Fin m) : Integrable (fun x : Fin m → ℝ =>
      |x j| ^ k * Real.exp (-∑ i, (x i) ^ 2)) := by
    have h1' (i : Fin m) : Integrable (fun x : ℝ =>
        (if i = j then |x| ^ k else 1) * Real.exp (-x ^ 2)) := by
      by_cases hij : i = j
      · simpa only [hij, ite_true] using h1
      · simpa only [hij, ite_false, one_mul, neg_one_mul] using
          integrable_exp_neg_mul_sq (by norm_num : 0 < (1 : ℝ))
    have h := Integrable.fintype_prod h1'
    rw [← volume_pi] at h
    apply h.congr
    filter_upwards with x
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true, ← Real.exp_sum,
      ← Finset.sum_neg_distrib]
  have hsum := integrable_finsetSum Finset.univ fun j _ => hi j
  apply hsum.mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  obtain ⟨⟨j, hj⟩, _⟩ := IsGreatest.pi_norm x
  have hnorm : ‖x‖ ^ k ≤ ∑ i, |x i| ^ k := by
    change ‖x j‖ = ‖x‖ at hj
    rw [← hj, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i : Fin m => |x i| ^ k)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  simpa only [Finset.sum_mul] using
    mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le

private theorem gamma_half_factorial (b : ℕ) :
    Real.Gamma ((b : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * (Nat.factorial (2 * b) : ℝ) /
        ((4 : ℝ) ^ b * (Nat.factorial b : ℝ)) := by
  rw [Real.Gamma_nat_add_half]
  by_cases hb : b = 0
  · subst b
    simp
  have he : 2 * b - 1 + 1 = 2 * b := by omega
  have hfac := Nat.factorial_eq_mul_doubleFactorial (2 * b - 1)
  rw [he, Nat.doubleFactorial_two_mul] at hfac
  have hfac' : (Nat.factorial (2 * b) : ℝ) =
      (2 : ℝ) ^ b * (Nat.factorial b : ℝ) * (Nat.doubleFactorial (2 * b - 1) : ℝ) := by
    exact_mod_cast hfac
  rw [hfac', show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  field_simp

private theorem integral_even_gaussian (b : ℕ) :
    (∫ x : ℝ, x ^ (2 * b) * Real.exp (-x ^ 2)) =
      Real.sqrt Real.pi * (Nat.factorial (2 * b) : ℝ) /
        ((4 : ℝ) ^ b * (Nat.factorial b : ℝ)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * b : ℕ) : ℝ))
    (b := 1) (by norm_num)
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  simp only [Real.rpow_natCast, Real.rpow_two, neg_one_mul, Real.one_rpow, one_mul] at h
  have hexp : (((2 * b : ℕ) : ℝ) + 1) / 2 = (b : ℝ) + 1 / 2 := by push_cast; ring
  rw [hexp, gamma_half_factorial] at h
  calc
    _ = ∫ x : ℝ, |x| ^ (2 * b) * Real.exp (-|x| ^ 2) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [pow_mul, sq_abs]
    _ = 2 * ∫ x : ℝ in Set.Ioi 0, x ^ (2 * b) * Real.exp (-x ^ 2) :=
      integral_comp_abs (f := fun x => x ^ (2 * b) * Real.exp (-x ^ 2))
    _ = _ := by
      have h' : (∫ x : ℝ in Set.Ioi 0, x ^ (2 * b) * Real.exp (-x ^ 2)) =
          1 / 2 * (Real.sqrt Real.pi * (Nat.factorial (2 * b) : ℝ) /
            ((4 : ℝ) ^ b * (Nat.factorial b : ℝ))) := by
        exact h
      rw [h']
      ring

private theorem integral_odd_gaussian (n : ℕ) (hn : Odd n) :
    (∫ x : ℝ, x ^ n * Real.exp (-x ^ 2)) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x ^ n * Real.exp (-x ^ 2)) volume
  simp only [hn.neg_pow, neg_sq, neg_mul, integral_neg] at h
  linarith

private theorem integral_unit_monomial_gaussian (m : ℕ) (α : Fin m → ℕ) :
    (∫ x : Fin m → ℝ, (∏ j, (x j : ℂ) ^ α j) *
      (Real.exp (-∑ j, (x j) ^ 2) : ℂ)) = (quadraticPhaseGaussianMoment m α : ℂ) := by
  classical
  have h1 (n : ℕ) : (∫ x : ℝ, x ^ n * Real.exp (-x ^ 2)) =
      if Odd n then 0 else Real.sqrt Real.pi * (Nat.factorial n : ℝ) /
        ((4 : ℝ) ^ (n / 2) * (Nat.factorial (n / 2) : ℝ)) := by
    by_cases hn : Odd n
    · simp only [hn, ite_true, integral_odd_gaussian n hn]
    · have he : Even n := Nat.not_odd_iff_even.mp hn
      obtain ⟨b, hb⟩ := he
      have hnb : n = 2 * b := by omega
      have hn' : ¬ Odd (2 * b) := by simpa only [hnb] using hn
      rw [hnb, ite_eq_right hn']
      simpa only [Nat.mul_comm 2 b, Nat.mul_div_cancel b (by norm_num : 0 < 2)]
        using integral_even_gaussian b
  have hprod : (∫ x : Fin m → ℝ, (∏ j, (x j : ℂ) ^ α j) *
      (Real.exp (-∑ j, (x j) ^ 2) : ℂ)) =
      ((∏ j, ∫ x : ℝ, x ^ α j * Real.exp (-x ^ 2) : ℝ) : ℂ) := by
    calc
      _ = ∫ x : Fin m → ℝ, (((∏ j, (x j) ^ α j) *
          Real.exp (-∑ j, (x j) ^ 2) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
      _ = ((∫ x : Fin m → ℝ, (∏ j, (x j) ^ α j) * Real.exp (-∑ j, (x j) ^ 2) : ℝ) : ℂ) :=
        integral_ofReal
      _ = _ := by
        congr 1
        rw [volume_pi]
        convert integral_fintype_prod_eq_prod (μ := fun _ : Fin m => (volume : Measure ℝ))
          (fun (j : Fin m) (x : ℝ) => x ^ α j * Real.exp (-x ^ 2)) using 1
        simp only [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
  rw [hprod]
  congr 1
  simp_rw [h1]
  unfold quadraticPhaseGaussianMoment
  split_ifs with ho
  · obtain ⟨j, hj⟩ := ho
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, ite_true])
  · have he (j : Fin m) : ¬ Odd (α j) := fun hj => ho ⟨j, hj⟩
    simp only [he, ite_false, mul_div_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 2
    ring

private theorem neg_half_rpow_pow (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (Real.rpow t (-(1 : ℝ) / 2)) ^ n = Real.rpow t (-(n : ℝ) / 2) := by
  have h := Real.rpow_mul ht.le (-(1 : ℝ) / 2) (n : ℝ)
  rw [Real.rpow_natCast] at h
  convert! h.symm using 1
  congr 1
  ring

private theorem integral_gaussian_rescale (m : ℕ) (f : (Fin m → ℝ) → ℂ)
    (t : ℝ) (ht : 0 < t) :
    (∫ x : Fin m → ℝ, f x * (Real.exp (-t * ∑ j, (x j) ^ 2) : ℂ)) =
      (Real.rpow t (-(1 : ℝ) / 2)) ^ m •
        ∫ x : Fin m → ℝ, f (Real.rpow t (-(1 : ℝ) / 2) • x) *
          (Real.exp (-∑ j, (x j) ^ 2) : ℂ) := by
  let s := Real.rpow t (-(1 : ℝ) / 2)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hts : t * s ^ 2 = 1 := by
    rw [neg_half_rpow_pow t ht 2]
    norm_num only [Nat.cast_ofNat, neg_div, div_mul_cancel₀, Real.rpow_neg_one]
    have hi : Real.rpow t (-1) = t⁻¹ := Real.rpow_neg_one t
    rw [hi]
    exact mul_inv_cancel₀ ht.ne'
  have hphase (x : Fin m → ℝ) : -t * ∑ j, ((s • x) j) ^ 2 = -∑ j, (x j) ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    calc
      -t * (s ^ 2 * ∑ j, (x j) ^ 2) = -(t * s ^ 2) * ∑ j, (x j) ^ 2 := by ring
      _ = _ := by rw [hts]; ring
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun x : Fin m → ℝ => f x * (Real.exp (-t * ∑ j, (x j) ^ 2) : ℂ)) s (hR := hs.le)
  simp only [Module.finrank_pi, Fintype.card_fin, hphase] at h
  rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_smul]

private theorem gaussian_remainder_isBigO (m : ℕ) (hm : 1 ≤ m) (k : ℕ)
    (f : (Fin m → ℝ) → ℂ) (C : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C * ‖x‖ ^ k) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => ∫ x : Fin m → ℝ, f x * (Real.exp (-t * ∑ j, (x j) ^ 2) : ℂ))
      (fun t : ℝ => Real.rpow t (-((m : ℝ) + (k : ℝ)) / 2)) := by
  let K := ∫ x : Fin m → ℝ, ‖x‖ ^ k * Real.exp (-∑ j, (x j) ^ 2)
  refine Asymptotics.isBigO_iff.mpr ⟨C * K, Filter.eventually_atTop.mpr ⟨1, ?_⟩⟩
  intro t ht1
  have ht : 0 < t := zero_lt_one.trans_le ht1
  let s := Real.rpow t (-(1 : ℝ) / 2)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hb : ‖∫ x : Fin m → ℝ, f (s • x) * (Real.exp (-∑ j, (x j) ^ 2) : ℂ)‖ ≤
      (C * s ^ k) * K := by
    have hi := (integrable_norm_pow_gaussian m hm k).const_mul (C * s ^ k)
    have h := norm_integral_le_of_norm_le
      (f := fun x : Fin m → ℝ => f (s • x) * (Real.exp (-∑ j, (x j) ^ 2) : ℂ))
      hi (Filter.Eventually.of_forall fun x => ?_)
    · simpa only [integral_const_mul] using h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ (C * ‖s • x‖ ^ k) * Real.exp (-∑ j, (x j) ^ 2) :=
          mul_le_mul_of_nonneg_right (hf _) (Real.exp_pos _).le
        _ = _ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
          ring
  have habs : |Real.rpow t (-((m : ℝ) + (k : ℝ)) / 2)| =
      Real.rpow t (-((m : ℝ) + (k : ℝ)) / 2) := abs_of_pos (Real.rpow_pos_of_pos ht _)
  rw [integral_gaussian_rescale m f t ht, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hs.le _), Real.norm_eq_abs, habs]
  calc
    _ ≤ s ^ m * ((C * s ^ k) * K) := mul_le_mul_of_nonneg_left hb (pow_nonneg hs.le _)
    _ = C * K * s ^ (m + k) := by rw [pow_add]; ring
    _ = _ := by
      rw [neg_half_rpow_pow t ht (m + k), Nat.cast_add]

private theorem integral_scaled_monomial_gaussian (m : ℕ) (α : Fin m → ℕ)
    (t : ℝ) (ht : 0 < t) :
    (∫ x : Fin m → ℝ, (∏ j, (x j : ℂ) ^ α j) *
      (Real.exp (-t * ∑ j, (x j) ^ 2) : ℂ)) =
      (quadraticPhaseGaussianMoment m α : ℂ) *
        (Real.rpow t (-((m : ℝ) + (∑ j, α j : ℕ)) / 2) : ℂ) := by
  classical
  let s := Real.rpow t (-(1 : ℝ) / 2)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  rw [integral_gaussian_rescale m (fun x => ∏ j, (x j : ℂ) ^ α j) t ht]
  have hmon (x : Fin m → ℝ) : (∏ j, ((s • x) j : ℂ) ^ α j) =
      (s : ℂ) ^ (∑ j, α j) * ∏ j, (x j : ℂ) ^ α j := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow,
      Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  change s ^ m • (∫ x : Fin m → ℝ, (∏ j, ((s • x) j : ℂ) ^ α j) *
      (Real.exp (-∑ j, (x j) ^ 2) : ℂ)) = _
  simp_rw [hmon, mul_assoc]
  rw [integral_const_mul, integral_unit_monomial_gaussian, Complex.real_smul,
    ← Complex.ofReal_pow, ← mul_assoc,
    ← Complex.ofReal_mul, ← pow_add, neg_half_rpow_pow t ht (m + ∑ j, α j), Nat.cast_add]
  ring

/-- **Expansion for the standard quadratic phase.** Let $m \ge 1$, let
$N \subseteq \mathbb R^m$ be a compact neighbourhood of $0$, and let
$A : \mathbb R^m \to \mathbb C$ be real analytic on an open set $U$ containing $N$.
Let $p$ be a real Taylor series for $A$ at $0$, with monomial coefficients
$a_\alpha$: for every $n$ and $x$, its homogeneous term is
$p_n(x,\ldots,x)=\sum_{|\alpha|=n}a_\alpha x^\alpha$.
Write $|\alpha|=\sum_j\alpha_j$ and $S(x)=\sum_j x_j^2$.
For every $L \in \mathbb N$, as the real parameter $\lambda \to +\infty$,
with respect to ordinary Lebesgue volume,
$$\int_N A(x)e^{-\lambda S(x)}\,dx
=\sum_{|\alpha|\le L}a_\alpha\beta_\alpha\lambda^{-(m+|\alpha|)/2}
+O\bigl(\lambda^{-(m+L+1)/2}\bigr).$$
Here $\beta_\alpha=0$ if some $\alpha_j$ is odd, and
$\beta_{2b}=\pi^{m/2}\prod_j(2b_j)!/(4^{b_j}b_j!)$ for $b\in\mathbb N^m$.
The remainder is a complex-valued `Asymptotics.IsBigO` at `Filter.atTop`;
all half-exponents are real numbers.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer,
*Analytic Combinatorics in Several Variables*, expanded second edition,
Cambridge University Press, 2024, §5.1, Theorem 5.1, printed p. 131;
§5.2, Proposition 5.6, Corollary 5.7 and proof of Theorem 5.1,
printed pp. 135–137.
https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=131
-/
public theorem standard_quadratic_phase_expansion
    (m : ℕ) (hm : 1 ≤ m) (N U : Set (Fin m → ℝ))
    (hNcompact : IsCompact N) (hNnhds : N ∈ nhds (0 : Fin m → ℝ))
    (hUopen : IsOpen U) (hNU : N ⊆ U)
    (A : (Fin m → ℝ) → ℂ) (hA : AnalyticOnNhd ℝ A U)
    (a : (Fin m → ℕ) → ℂ)
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) ℂ)
    (hTaylor : HasFPowerSeriesAt A p 0)
    (hcoeff : ∀ (n : ℕ) (x : Fin m → ℝ),
      p n (fun _ => x) =
        ∑ α ∈ (quadraticPhaseMultiIndices m n).filter (fun α => ∑ j, α j = n),
          a α * ∏ j, (x j : ℂ) ^ (α j)) :
    ∀ L : ℕ, Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ =>
        (∫ x in N, A x * (Real.exp (-t * ∑ j, (x j) ^ 2) : ℂ)
          ∂MeasureTheory.volume) -
        ∑ α ∈ quadraticPhaseMultiIndices m L,
          a α * (quadraticPhaseGaussianMoment m α : ℂ) *
            (Real.rpow t (-((m : ℝ) + (∑ j, α j : ℕ)) / 2) : ℂ))
      (fun t : ℝ => Real.rpow t (-((m : ℝ) + (L : ℝ) + 1) / 2))
    := by
  classical
  intro L
  have hcontU : ContinuousOn A U :=
    hUopen.continuousOn_iff.mpr fun x hx => (hA x hx).continuousAt
  have hcont : ContinuousOn A N := hcontU.mono hNU
  obtain ⟨C, _, hC⟩ := global_taylor_remainder_bound m L N hNcompact hNnhds A hcont p hTaylor
  let f := fun x => N.indicator A x - p.partialSum (L + 1) x
  have ho := gaussian_remainder_isBigO m hm (L + 1) f C hC
  have hpower : -((m : ℝ) + ((L + 1 : ℕ) : ℝ)) / 2 =
      -((m : ℝ) + (L : ℝ) + 1) / 2 := by push_cast; ring
  rw [hpower] at ho
  refine ho.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have hNmeas : MeasurableSet N := hNcompact.isClosed.measurableSet
  let e := fun x : Fin m → ℝ => (Real.exp (-t * ∑ j, (x j) ^ 2) : ℂ)
  have hind : (fun x => N.indicator A x * e x) = N.indicator (fun x => A x * e x) := by
    funext x
    by_cases hx : x ∈ N <;> simp [hx]
  have hAi : Integrable (fun x => N.indicator A x * e x) := by
    rw [hind, integrable_indicator_iff hNmeas]
    exact (hcont.mul (by fun_prop)).integrableOn_compact hNcompact
  have hPfun : (fun x => p.partialSum (L + 1) x * e x) =
      fun x => ∑ α ∈ quadraticPhaseMultiIndices m L,
        a α * ((∏ j, (x j : ℂ) ^ α j) * e x) := by
    funext x
    rw [partialSum_eq_monomials m L a p hcoeff x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hterm (α : Fin m → ℕ) : Integrable (fun x : Fin m → ℝ =>
      a α * ((∏ j, (x j : ℂ) ^ α j) * e x)) :=
    (integrable_monomial_gaussian m α t ht).const_mul _
  have hPi : Integrable (fun x => p.partialSum (L + 1) x * e x) := by
    rw [hPfun]
    exact integrable_finsetSum _ fun α _ => hterm α
  have hPval : (∫ x : Fin m → ℝ, p.partialSum (L + 1) x * e x) =
      ∑ α ∈ quadraticPhaseMultiIndices m L,
        a α * (quadraticPhaseGaussianMoment m α : ℂ) *
          (Real.rpow t (-((m : ℝ) + (∑ j, α j : ℕ)) / 2) : ℂ) := by
    rw [hPfun, integral_finsetSum _ (fun α _ => hterm α)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_const_mul]
    change a α * (∫ x : Fin m → ℝ, (∏ j, (x j : ℂ) ^ α j) *
      (Real.exp (-t * ∑ j, (x j) ^ 2) : ℂ)) = _
    rw [integral_scaled_monomial_gaussian m α t ht, mul_assoc]
  change (∫ x : Fin m → ℝ, f x * e x) = _
  simp only [f, sub_mul]
  rw [integral_sub hAi hPi, hPval]
  congr 1
  rw [hind, integral_indicator hNmeas]


end

end MetaMathlibExt
