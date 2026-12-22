/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-! # Comparing powers of three and five in the dyadic field -/

namespace MetaMathlibExt
open NormedSpace FormalMultilinearSeries Filter
open scoped Topology NNReal ENNReal
private abbrev R :=
  ℤ_[2]

private abbrev K :=
  ℚ_[2]

private lemma fac (n : ℕ) : ‖(n.factorial : K)‖⁻¹ = (2 : ℝ) ^ (multiplicity 2 n.factorial) := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast n.factorial_ne_zero),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast];
  rfl

private lemma mem {x : K} (X : ‖x‖ ≤ 1 / 4) : x ∈ Metric.eball 0 (expSeries K K).radius := by
  let r : ℝ≥0 := 1 / 2;
  have R : (r : ℝ≥0∞) ≤ (expSeries K K).radius := by
    apply le_radius_of_bound _ 1; intro n;
    rw [expSeries_eq_ofScalars, ofScalars_norm, norm_inv, fac];
    change (2 : ℝ) ^ _ * (1 / 2) ^ n ≤ 1
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)];
    apply pow_le_pow_right₀ (by norm_num);
    cases n with
    | zero => simp
    | succ n =>
      have H := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 2 (Nat.succ_ne_zero n);
      simpa using H.le
  apply lt_of_lt_of_le _ R; rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal];
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num [r])).mpr; change ‖x‖ < 1 / 2; linarith

private lemma normFour : ‖(4 : K)‖ = 1 / 4 := by
  rw [show (4 : K) = 2 ^ 2 by norm_num, norm_pow,
    show ‖(2 : K)‖ = (1 / 2 : ℝ) by simpa [one_div] using Padic.norm_p (p := 2)];
  norm_num

private lemma expNorm {x : K} (X : ‖x‖ ≤ 1 / 4) : ‖exp x - 1‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | nz; · simp
  let f (n : ℕ) := x ^ n / (n.factorial : K);
  have S := (expSeries_div_hasSum_exp_of_mem_ball K x (mem X));
  have V := S.summable.sum_add_tsum_nat_add 2; rw [S.tsum_eq] at V
  have bound (j : ℕ) : ‖f (j + 2)‖ ≤ ‖x‖ / 2 := by
    have h : multiplicity 2 (j + 2).factorial ≤ j + 1 := by
      have H := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 2 (by omega : j + 2 ≠ 0);
      norm_num at H; omega
    dsimp [f]; rw [norm_div, norm_pow, div_eq_mul_inv, fac, pow_succ];
    calc
      _ ≤ ((1 / 4 : ℝ) ^ (j + 1) * ‖x‖) * 2 ^ (j + 1) := by gcongr; norm_num
      _ = ‖x‖ * ((1 / 2 : ℝ) ^ (j + 1)) := by
        rw [show (1 / 2 : ℝ) = (1 / 4) * 2 by norm_num, mul_pow]; ring
      _ ≤ _ := by
        rw [pow_succ];
        nlinarith [mul_le_of_le_one_right (norm_nonneg x)
            (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := j))]
  have B := (IsUltrametricDist.norm_tsum_le (fun j ↦ f (j + 2))).trans (ciSup_le bound)
  have E : exp x - 1 = x + ∑' j, f (j + 2) := by
    simp [Finset.sum_range_succ] at V; dsimp [f];
    linear_combination -V
  rw [E, Padic.add_eq_max_of_ne (by linarith [norm_pos_iff.mpr nz] : ‖x‖ ≠ ‖∑' j, f (j + 2)‖),
    max_eq_left (by linarith [norm_nonneg x])]

private noncomputable abbrev A (z : R) :=
  (4 : K) * z

private lemma small (z : R) : ‖A z‖ ≤ 1 / 4 := by
  rw [A, norm_mul, normFour];
  nlinarith [PadicInt.norm_le_one z, PadicInt.norm_coe z]

private lemma eadd (x y : R) : exp (A (x + y)) = exp (A x) * exp (A y) := by
  rw [A, PadicInt.coe_add, mul_add, exp_add_of_mem_ball (mem (small x)) (mem (small y))]

private lemma diffE (x y : R) : ‖exp (A x) - exp (A y)‖ = (1 / 4 : ℝ) * ‖x - y‖ := by
  have E := eadd (x - y) y; rw [sub_add_cancel] at E; have H := expNorm (small y);
  have Y : ‖exp (A y)‖ = 1 := by
    have J :=
      Padic.add_eq_max_of_ne (q := exp (A y) - 1) (r := 1)
        (by rw [H, norm_one]; linarith [small y]);
    simpa [max_eq_right (show ‖exp (A y) - 1‖ ≤ 1 by linarith [small y])] using J
  rw [E, ← sub_one_mul, norm_mul, Y, mul_one, expNorm (small _), A, norm_mul, normFour,
    PadicInt.norm_coe]

private noncomputable def coord (z : R) : R :=
  ⟨(exp (A z) - 1) / 4, by
    change ‖(exp (A z) - 1) / 4‖ ≤ 1;
    rw [norm_div, expNorm (small _), normFour, div_le_one (by norm_num)]; exact small z⟩

private lemma iso : Isometry coord :=
  Isometry.of_dist_eq
    (fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, PadicInt.norm_def, PadicInt.coe_sub];
      change ‖(exp (A x) - 1) / 4 - (exp (A y) - 1) / 4‖ = _;
      rw [← sub_div, sub_sub_sub_cancel_right, norm_div, diffE, normFour]; ring)

private lemma compactSurj {X : Type*} [MetricSpace X] [CompactSpace X] (f : X → X)
    (h : Isometry f) : Function.Surjective f := by
  intro x; change x ∈ Set.range f; rw [← (isCompact_range h.continuous).isClosed.closure_eq];
  apply Metric.mem_closure_iff.mpr; intro ε E
  obtain ⟨a, s, S, T⟩ := CompactSpace.tendsto_subseq (fun n ↦ f^[n] x)
  obtain ⟨m, M⟩ := Metric.cauchySeq_iff.mp T.cauchySeq ε E
  have A := M m le_rfl (m + 1) (by omega); change dist (f^[s m] x) (f^[s (m + 1)] x) < ε at A
  obtain ⟨d, D⟩ := Nat.exists_eq_add_of_lt (S (by omega : m < m + 1)); rw [D] at A
  have I (n : ℕ) : Isometry (f^[n]) := by
    induction n with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp h
  use f^[d + 1] x; refine ⟨⟨f^[d] x, (Function.iterate_succ_apply' ..).symm⟩, ?_⟩
  rw [show s m + d + 1 = s m + (d + 1) by omega, Function.iterate_add_apply,
    (I _).dist_eq] at A;
  exact A

private lemma powTwo0 : Tendsto (fun k : ℕ ↦ (2 : K) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (by rw [show ‖(2 : K)‖ = (2 : ℝ)⁻¹ by simpa using Padic.norm_p (p := 2)]; norm_num)

private lemma chooseLim (i : ℕ) :
    Tendsto (fun k : ℕ ↦ (((2 ^ k - 1).choose i : ℕ) : K)) atTop (𝓝 ((-1 : K) ^ i)) := by
  induction i with
  | zero => simp
  | succ i
    ih =>
    have T := (ih.mul ((powTwo0.sub_const 1).sub_const (i : K))).div_const ((i : K) + 1)
    convert T.congr' _ using 2
    · have N : (i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      rw [zero_sub, pow_succ]; field_simp; ring
    · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
              (by decide : 1 < (2 : ℕ))).eventually_ge_atTop (i + 1)] with k Kk
      have H := Nat.choose_succ_right_eq (2 ^ k - 1) i;
      apply (div_eq_iff (by exact_mod_cast Nat.succ_ne_zero i : (i : K) + 1 ≠ 0)).mpr
      have V := congrArg (fun t : ℕ ↦ (t : K)) H.symm;
      push_cast [Nat.cast_sub (show i ≤ 2 ^ k - 1 by omega),
        Nat.cast_sub (show 1 ≤ 2 ^ k by omega)] at V;
      exact V

private lemma divNatBound (i : ℕ) : ‖((i + 1 : ℕ) : K)‖⁻¹ ≤ (2 : ℝ) ^ i := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast Nat.succ_ne_zero i),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast];
  apply pow_le_pow_right₀ (by norm_num);
  have H := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 2 (Nat.succ_ne_zero i);
  norm_num at H; rw [← Nat.factorization_def _ Nat.prime_two] at H ⊢;
  exact
    le_trans
      ((Nat.factorization_le_iff_dvd (Nat.succ_ne_zero i) (Nat.factorial_ne_zero _)).mpr
        (Nat.dvd_factorial (by omega) le_rfl) 2)
      H

private lemma logLim {z : K} (Z : ‖z‖ ≤ 1 / 4) :
    Tendsto (fun k : ℕ ↦ ((1 + z) ^ (2 ^ k) - 1) / (2 : K) ^ k) atTop (𝓝 (log (1 + z))) := by
  let f (k i : ℕ) : K := (((2 ^ k - 1).choose i : ℕ) : K) * z ^ (i + 1) / (i + 1)
  let g (i : ℕ) : K := (-1) ^ i * z ^ (i + 1) / (i + 1)
  have T : Tendsto (fun k ↦ ∑' i, f k i) atTop (𝓝 (∑' i, g i)) := by
    apply
      tendsto_tsum_of_dominated_convergence
        (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
        (fun i ↦ ((chooseLim i).mul_const _).div_const _) (Eventually.of_forall ?_)
    intro k i; change ‖f k i‖ ≤ (1 / 2 : ℝ) ^ i; dsimp [f];
    rw [norm_div, norm_mul, norm_pow, div_eq_mul_inv];
    have H := IsUltrametricDist.norm_natCast_le_one K ((2 ^ k - 1).choose i);
    have D := divNatBound i; push_cast at D
    calc
      _ ≤ (1 * (1 / 4 : ℝ) ^ (i + 1)) * 2 ^ i := by gcongr
      _ ≤ _ := by
        rw [one_mul, pow_succ, show (1 / 2 : ℝ) = 1 / 4 * 2 by norm_num, mul_pow];
        nlinarith [mul_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) ^ i)
            (by positivity : 0 ≤ (2 : ℝ) ^ i)]
  have sum (k : ℕ) : ∑' i, f k i = ((1 + z) ^ (2 ^ k) - 1) / (2 : K) ^ k := by
    let n := 2 ^ k - 1;
    have E : 2 ^ k = n + 1 := by dsimp [n]; have := Nat.one_le_pow k 2 (by decide); omega
    have zero (i : ℕ) (I : i ∉ Finset.range (n + 1)) : f k i = 0 := by
      have J : n < i := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using I
      dsimp only [f]; rw [Nat.choose_eq_zero_of_lt J]; simp
    rw [tsum_eq_sum zero, show (2 : K) ^ k = ((n + 1 : ℕ) : K) by exact_mod_cast E, E,
      add_comm (1 : K) z, add_pow,
      Finset.sum_range_succ' (fun m ↦ z ^ m * 1 ^ (n + 1 - m) * (((n + 1).choose m : ℕ) : K))
        (n + 1)];
    simp only [pow_zero, Nat.choose_zero_right, one_pow, Nat.cast_one, mul_one,
      add_sub_cancel_right];
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i I; dsimp [f];
    rw [E, Nat.add_sub_cancel];
    have C := congrArg (fun t : ℕ ↦ (t : K)) (Nat.add_one_mul_choose_eq n i);
    push_cast at C ⊢; field_simp; linear_combination z ^ (i + 1) * C
  let v (n : ℕ) := (-1 : K) ^ (n + 1) / (n : K) * z ^ n
  have vg (n : ℕ) : v (n + 1) = g n := by
    dsimp [v, g]; push_cast; rw [pow_succ, pow_succ];
    ring
  have gs : Summable g :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).of_norm_bounded
      (fun n ↦ by
        dsimp [g];
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          div_eq_mul_inv];
        have D := divNatBound n; push_cast at D;
        calc
          _ ≤ (1 / 4 : ℝ) ^ (n + 1) * 2 ^ n := by gcongr
          _ ≤ _ := by
            rw [pow_succ, show (1 / 2 : ℝ) = 1 / 4 * 2 by norm_num, mul_pow];
            nlinarith [mul_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) ^ n)
                (by positivity : 0 ≤ (2 : ℝ) ^ n)])
  have sumv : Summable v := (summable_nat_add_iff 1).mp (by simpa only [vg] using gs)
  have L : log (1 + z) = ∑' i, g i := by
    rw [log_eq_tsum K];
    simp only [add_sub_cancel_left, smul_eq_mul]; change (∑' n, v n) = _;
    rw [sumv.tsum_eq_zero_add]; simp [v, vg]
  rw [L]; exact T.congr sum

private lemma expQuad {x : K} (X : ‖x‖ ≤ 1 / 4) : ‖exp x - 1 - x‖ ≤ 2 * ‖x‖ ^ 2 := by
  let f (n : ℕ) := x ^ n / (n.factorial : K);
  have S := expSeries_div_hasSum_exp_of_mem_ball K x (mem X);
  have V := S.summable.sum_add_tsum_nat_add 2; rw [S.tsum_eq] at V
  have E : exp x - 1 - x = ∑' j, f (j + 2) := by
    simp [Finset.sum_range_succ] at V; dsimp [f];
    linear_combination -V
  rw [E]; apply (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le ?_); intro j; dsimp [f];
  rw [norm_div, norm_pow, div_eq_mul_inv, fac, pow_add];
  have H := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 2 (by omega : j + 2 ≠ 0);
  norm_num at H
  calc
    _ ≤ ((1 / 4 : ℝ) ^ j * ‖x‖ ^ 2) * 2 ^ (j + 1) := by
      gcongr <;>
        first
        | exact Nat.le_of_lt_succ H
        | norm_num
    _ = 2 * ‖x‖ ^ 2 * ((1 / 2 : ℝ) ^ j) := by
      rw [show (1 / 2 : ℝ) = 1 / 4 * 2 by norm_num, mul_pow, pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma enat (z : R) (n : ℕ) : exp (A ((n : R) * z)) = exp (A z) ^ n := by
  induction n with
  | zero => simp [A]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, eadd, ih, pow_succ]

private lemma elog (z : R) : log (exp (A z)) = A z := by
  let x := A z; have H := logLim (z := exp x - 1) (by rw [expNorm (small z)]; exact small z);
  rw [add_sub_cancel] at H; apply tendsto_nhds_unique H;
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h2 : ‖(2 : K)‖ = 1 / 2 := by simpa [one_div] using Padic.norm_p (p := 2)
  apply
    squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun k : ℕ ↦ (2 * ‖x‖ ^ 2) * ((1 / 2 : ℝ) ^ k))
      _
      (by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num)).const_mul
            (2 * ‖x‖ ^ 2));
  intro k
  have E : A (((2 ^ k : ℕ) : R) * z) = (2 : K) ^ k * x := by dsimp [A, x]; push_cast; ring
  have B := expQuad (x := (2 : K) ^ k * x) (E ▸ small _);
  rw [← enat z (2 ^ k), E, div_sub' (by norm_num : (2 : K) ^ k ≠ 0), norm_div, norm_pow, h2];
  rw [norm_mul, norm_pow, h2] at B; apply (div_le_iff₀ (by positivity)).mpr;
  convert B using 1; ring

private lemma invE (y : R) : ∃ z : R, exp (A z) = 1 + 4 * (y : K) := by
  obtain ⟨z, Z⟩ := compactSurj coord iso y; use z; have H := congrArg (fun z : R ↦ (z : K)) Z;
  change (exp (A z) - 1) / 4 = y at H; linear_combination 4 * H

private lemma eint (z : R) (a : ℤ) : exp (A ((a : R) * z)) = exp (A z) ^ a := by
  cases a with
  | ofNat n => simpa using enat z n
  | negSucc n =>
    rw [zpow_negSucc, ← enat]; apply eq_inv_of_mul_eq_one_left; rw [← eadd];
    rw [show A ((↑(Int.negSucc n) : R) * z + ((n + 1 : ℕ) : R) * z) = 0 by
        dsimp [A];
        push_cast; ring,
      exp_zero]

private lemma normToMod (k : ℕ) (v w : R) :
    PadicInt.toZModPow k v = PadicInt.toZModPow k w ↔ ‖v - w‖ ≤ (1 / 2 : ℝ) ^ k := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ←
    PadicInt.norm_le_pow_iff_mem_span_pow];
  simp [one_div, zpow_neg]

private lemma near (x y : ℚ_[2]) {t : ℝ} (X : ‖x‖ ≤ t) (Y : ‖y‖ ≤ t) : ‖x + y‖ ≤ t :=
  (Padic.nonarchimedean ..).trans (max_le X Y)

private lemma halfpow (k : ℕ) : (1 / 2 : ℝ) ^ (k + 3) ≤ 1 / 8 := by
  rw [pow_add]; norm_num;
  have := pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) (n := k); linarith

private lemma dataBC : ∃ b c : R, IsUnit b ∧ IsUnit c ∧ exp (A b) = 5 ∧ exp (A c) = -3 := by
  obtain ⟨b, B⟩ := invE 1; obtain ⟨c, C⟩ := invE (-1); norm_num at B C
  have U (z : R) (h : exp (A z) = 5 ∨ exp (A z) = -3) : IsUnit z := by
    have H := expNorm (small z); rw [A, norm_mul, normFour, PadicInt.norm_coe] at H;
    apply PadicInt.isUnit_iff.mpr
    rcases h with h | h <;> rw [h] at H
    · rw [show (5 : K) - 1 = 4 by norm_num, normFour] at H; linarith
    · rw [show (-3 : K) - 1 = -4 by norm_num, norm_neg, normFour] at H; linarith
  exact ⟨b, c, U b (.inl B), U c (.inr C), B, C⟩

private lemma pows {b c η : R} (B : exp (A b) = 5) (C : exp (A c) = -3) (U : IsUnit b)
    (D : η * b = c) (k : ℕ) (a d : ℤ) :
    ‖(3 : K) ^ a - (5 : K) ^ d‖ ≤ (1 / 2 : ℝ) ^ (k + 3) ↔
      Even a ∧
        PadicInt.toZModPow (k + 1) ((d : R)) = PadicInt.toZModPow (k + 1) (η * (a : R)) := by
  have X := eint c a; have Y := eint b d; rw [C] at X; rw [B] at Y
  have sign : (3 : K) ^ a = (-1 : K) ^ a * (-3 : K) ^ a := by rw [← mul_zpow]; norm_num
  rw [sign, ← X, ← Y, neg_one_zpow_eq_ite]; by_cases even : Even a
  · rw [ite_eq_left even, one_mul, diffE, ← D,
      show (a : R) * (η * b) - (d : R) * b = (η * a - d) * b by ring, norm_mul,
      PadicInt.isUnit_iff.mp U, mul_one, norm_sub_rev, normToMod, pow_add _ (k + 1) 2];
    rw [and_iff_right even]; norm_num; constructor <;> intro h <;> linarith
  · rw [ite_eq_right even, neg_one_mul]; simp only [even, false_and, iff_false]; intro H
    let x := exp (A ((a : R) * c)); let y := exp (A ((d : R) * b));
    have h1 : ‖x - 1‖ ≤ 1 / 4 := (expNorm (small _)).le.trans (small _);
    have h2 : ‖y - 1‖ ≤ 1 / 4 := (expNorm (small _)).le.trans (small _)
    have J := near (x - 1) (y - 1) h1 h2;
    have I : ‖-x - y‖ ≤ 1 / 4 := H.trans ((halfpow k).trans (by norm_num));
    have T := near _ _ J I;
    rw [show x - 1 + (y - 1) + (-x - y) = -2 by ring, norm_neg,
      show ‖(2 : K)‖ = (1 / 2 : ℝ) by simpa [one_div] using Padic.norm_p (p := 2)] at T;
    norm_num at T

private lemma oddRatio {b c η : R} (B : exp (A b) = 5) (C : exp (A c) = -3) (U : IsUnit b)
    (D : η * b = c) : PadicInt.toZModPow 14 η = 9891 := by
  have X := enat b 9891; norm_num only [Nat.cast_ofNat] at X; rw [B] at X;
  have Y := diffE c ((9891 : R) * b);
  rw [C, X, ← D, show η * b - (9891 : R) * b = (η - 9891) * b by ring, norm_mul,
    PadicInt.isUnit_iff.mp U, mul_one] at Y
  have H : PadicInt.toZModPow 16 (-3 : R) = PadicInt.toZModPow 16 ((5 : R) ^ 9891) := by
    rw [map_neg, map_ofNat, map_pow, map_ofNat]; decide +kernel
  have M := (normToMod ..).mp H;
  rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_neg, PadicInt.coe_pow,
    show ((3 : R) : K) = 3 from PadicInt.coe_natCast 3,
    show ((5 : R) : K) = 5 from PadicInt.coe_natCast 5] at M
  rw [show (9891 : ZMod (2 ^ 14)) = PadicInt.toZModPow 14 (9891 : R) by rw [map_ofNat],
    normToMod];
  rw [Y] at M; norm_num at M ⊢; linarith

private lemma block {b c : R} (B : exp (A b) = 5) (C : exp (A c) = -3) (U : IsUnit b)
    (V : IsUnit c) (k : ℕ) (y : R) :
    (∃ a d : ℤ,
        ‖(y : K) - (3 : K) ^ a‖ ≤ (1 / 2 : ℝ) ^ (k + 3) ∧
          ‖(y : K) - (5 : K) ^ d‖ ≤ (1 / 2 : ℝ) ^ (k + 3)) ↔
      ‖(y : K) - 1‖ ≤ 1 / 8 := by
  let η := c * (↑U.unit⁻¹ : R);
  have D : η * b = c := by
    dsimp [η];
    rw [mul_assoc, Units.inv_mul_eq_one.mpr U.unit_spec, mul_one]
  constructor
  · rintro ⟨a, d, L, M⟩;
    have N := near _ _ (show ‖(3 : K) ^ a - y‖ ≤ _ by rw [norm_sub_rev]; exact L) M;
    rw [sub_add_sub_cancel] at N; obtain ⟨h, -⟩ := (pows B C U D k a d).mp N
    have E := eint c a;
    rw [C, show (-3 : K) = (-1) * 3 by ring, mul_zpow, h.neg_one_zpow, one_mul] at E;
    have X := expNorm (small ((a : R) * c));
    rw [E, A, norm_mul, normFour, PadicInt.norm_coe, norm_mul, PadicInt.isUnit_iff.mp V,
      mul_one] at X
    obtain ⟨j, J⟩ := h;
    have A : ‖(a : R)‖ ≤ 1 / 2 := by
      rw [J, ← two_mul, Int.cast_mul, Int.cast_ofNat, norm_mul,
        show ‖(2 : R)‖ = 1 / 2 by simpa [one_div] using PadicInt.norm_p (p := 2)];
      linarith [PadicInt.norm_le_one (j : R)]
    have H := near _ _ (L.trans (halfpow _)) (show ‖(3 : K) ^ a - 1‖ ≤ 1 / 8 by linarith);
    simpa using H
  · intro H;
    let v : R :=
      ⟨((y : K) - 1) / 8, by
        change ‖((y : K) - 1) / 8‖ ≤ 1;
        rw [norm_div,
          show ‖(8 : K)‖ = 1 / 8 by
            rw [show (8 : K) = 2 ^ 3 by norm_num, norm_pow,
              show ‖(2 : K)‖ = 1 / 2 by simpa [one_div] using Padic.norm_p (p := 2)];
            norm_num,
          div_le_one (by norm_num)];
        exact H⟩
    obtain ⟨z, Z⟩ := invE (2 * v);
    have Y : exp (A z) = (y : K) := by
      rw [Z, PadicInt.coe_mul, show ((2 : R) : K) = 2 from PadicInt.coe_natCast 2];
      change 1 + 4 * (2 * (((y : K) - 1) / 8)) = y; ring
    have Znorm := expNorm (small z); rw [Y, A, norm_mul, normFour, PadicInt.norm_coe] at Znorm
    have K2 : (2 : R) ∣ z := (PadicInt.norm_lt_one_iff_dvd _).mp (by linarith);
    obtain ⟨t, T⟩ := K2
    let rep (w : R) : ℕ := (PadicInt.toZModPow (k + 1) w).val
    have appr (w : R) : ‖w - (rep w : R)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      (normToMod ..).mp (by rw [map_natCast]; exact (ZMod.natCast_zmod_val _).symm)
    have approx (u : R) (W : IsUnit u) :
      ∃ n : ℕ, ‖z - (2 * (n : R)) * u‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      let w := t * ↑W.unit⁻¹; use rep w;
      have G : w * u = t := by
        dsimp [w];
        rw [mul_assoc, Units.inv_mul_eq_one.mpr W.unit_spec, mul_one]
      rw [T, ← G,
        show 2 * (w * u) - 2 * (rep w : R) * u = 2 * ((w - (rep w : R)) * u) by ring,
        norm_mul, norm_mul, PadicInt.isUnit_iff.mp W, mul_one];
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (appr w)
    obtain ⟨a, A⟩ := approx c V; obtain ⟨d, D⟩ := approx b U;
    use (2 * (a : ℤ)), (2 * (d : ℤ)); have EA := enat c (2 * a); have ED := enat b (2 * d);
    rw [C, show (-3 : K) = (-1) * 3 by ring, mul_pow, Even.neg_one_pow (even_two_mul a),
      one_mul] at EA;
    rw [B] at ED
    rw [← Y, show 2 * (a : ℤ) = ((2 * a : ℕ) : ℤ) by push_cast; rfl,
      show 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, zpow_natCast, ←
      EA, ← ED, diffE, diffE];
    push_cast; rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; norm_num;
    constructor <;> linarith

/-- **The dyadic logarithm ratio for three and five.**

There is a unique dyadic integer $\eta$ with $\exp(\eta\log 5)=-3$. It is odd, equals
$\log(-3)/\log 5$, and is congruent to 9891 modulo 16384. For $k\ge3$ and integer exponents
$a,b$, the congruence $3^a\equiv5^b\pmod{2^k}$ holds precisely when $a$ is even and
$b\equiv\eta a\pmod{2^{k-2}}$. The common residues of the two cyclic subgroups are exactly
those congruent to one modulo eight.

Source: Keith Conrad, [Infinite Series in p-adic Fields](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf#page=29),
Examples 8.9 and 8.14–8.15, pp. 29–33. The compatible discrete logarithms and the subgroup
intersection are derived here. -/
public theorem dyadic_logarithm_ratio_three_five :
    ∃ η : ℤ_[2],
      (∀ u : ℤ_[2], exp ((u : ℚ_[2]) * log (5 : ℚ_[2])) = -3 ↔ u = η) ∧
        (η : ℚ_[2]) = log (-3 : ℚ_[2]) / log (5 : ℚ_[2]) ∧
          IsUnit η ∧
            PadicInt.toZModPow 14 η = 9891 ∧
              (∀ k : ℕ,
                  ∀ a b : ℤ,
                    ‖(3 : ℚ_[2]) ^ a - (5 : ℚ_[2]) ^ b‖ ≤ (1 / 2 : ℝ) ^ (k + 3) ↔
                      Even a ∧
                        PadicInt.toZModPow (k + 1) (b : ℤ_[2]) =
                          PadicInt.toZModPow (k + 1) (η * (a : ℤ_[2]))) ∧
                ∀ k : ℕ,
                  ∀ y : ℤ_[2],
                    (∃ a b : ℤ,
                        ‖(y : ℚ_[2]) - (3 : ℚ_[2]) ^ a‖ ≤ (1 / 2 : ℝ) ^ (k + 3) ∧
                          ‖(y : ℚ_[2]) - (5 : ℚ_[2]) ^ b‖ ≤ (1 / 2 : ℝ) ^ (k + 3)) ↔
                      ‖(y : ℚ_[2]) - 1‖ ≤ 1 / 8 := by
  obtain ⟨b, c, B, C, E, G⟩ := dataBC; let η := c * (↑B.unit⁻¹ : R);
  have D : η * b = c := by
    dsimp [η];
    rw [mul_assoc, Units.inv_mul_eq_one.mpr B.unit_spec, mul_one]
  have LB := elog b; rw [E] at LB; have LC := elog c; rw [G] at LC
  have J (u : R) : (u : K) * log (5 : K) = A (u * b) := by rw [LB]; dsimp [A]; ring
  refine ⟨η, ?_, ?_, C.mul (Units.isUnit _), oddRatio E G B D, pows E G B D, block E G B C⟩
  · intro u; rw [J, ← G, ← D]; constructor
    · intro H; have T := diffE (u * b) (η * b); rw [H, sub_self, norm_zero] at T;
      apply B.mul_left_inj.mp; apply sub_eq_zero.mp; apply norm_eq_zero.mp; linarith
    · rintro rfl; rfl
  · rw [eq_div_iff
        (by rw [LB, A]; exact mul_ne_zero (by norm_num) (PadicInt.coe_ne_zero.mpr B.ne_zero)),
      J, D, LC]

end MetaMathlibExt
