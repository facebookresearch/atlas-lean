/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.GridRegularity
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Regular matrices have uniform products (Kelley–Lovett–Meka)

For nonzero nonnegative matrices on nonempty finite index types, a positive even moment order
`k`, and `0 < ε < 1/20`, `(2, ⌈k/ε⌉)` grid regularity and the `ε` left lower bounds imply
`‖D - 1‖ₖ ≤ 20ε` for their normalized product `D`. The proof expands pairing moments,
normalizes rows, extracts centered moments with the binomial theorem, and bounds the two tails.

## References

* Z. Kelley, S. Lovett and R. Meka, "Explicit separations between randomized and
  deterministic Number-on-Forehead communication", ECCC TR23-124 (2023), arXiv:2308.12451,
  Lemma 4.8.
* A. Abboud, N. Fischer, Z. Kelley, S. Lovett and R. Meka, "New Graph Decompositions and
  Combinatorial Boolean Matrix Multiplication Algorithms", STOC (2024), arXiv:2311.09095,
  Theorem 2.1.
* Z. Kelley and R. Meka, "Strong Bounds for 3-Progressions", FOCS (2023), arXiv:2302.05537.
-/

@[expose] public section

namespace Cslib.GridRegularityWanted

open scoped BigOperators
open Cslib.Complexity.GridRegularity

private lemma mean_eq_expect {X Z : Type*} [Fintype X] [Fintype Z]
    (A : X → Z → NNReal) : mean A = 𝔼 x, 𝔼 z, (A x z : ℝ) := by
  simp only [mean, Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div, mul_comm]
private lemma mean_pos {X Z : Type*} [Fintype X] [Fintype Z]
    [Nonempty X] [Nonempty Z] (A : X → Z → NNReal)
    (hA : ∃ x z, A x z ≠ 0) : 0 < mean A := by
  rw [mean_eq_expect]
  obtain ⟨x, z, hxz⟩ := hA
  apply Finset.expect_pos' (fun _ _ => Finset.expect_nonneg (fun _ _ => NNReal.coe_nonneg _))
  refine ⟨x, Finset.mem_univ _, ?_⟩
  apply Finset.expect_pos' (fun _ _ => NNReal.coe_nonneg _)
  exact ⟨z, Finset.mem_univ _, NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hxz)⟩
private lemma pairing_moment {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Z → ℝ) (g : Y → Z → ℝ) (k : ℕ) :
    (𝔼 x, 𝔼 y, (𝔼 z, f x z * g y z) ^ k) =
      𝔼 zs : Fin k → Z, (𝔼 x, ∏ i, f x (zs i)) * (𝔼 y, ∏ i, g y (zs i)) := by
  classical
  simp_rw [Finset.expect_pow, Fintype.piFinset_univ, Finset.prod_mul_distrib]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.expect_comm]
  rw [Finset.expect_comm]
  simp_rw [← Finset.expect_mul_expect]
private lemma gram_moment_nonneg {X Z : Type*} [Fintype X] [Fintype Z]
    (f : X → Z → ℝ) (k : ℕ) : 0 ≤ 𝔼 x, 𝔼 y, (𝔼 z, f x z * f y z) ^ k := by
  rw [pairing_moment]
  apply Finset.expect_nonneg
  intro zs _
  exact mul_self_nonneg _
private lemma decoupling_sq {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Z → ℝ) (g : Y → Z → ℝ) (k : ℕ) :
    (𝔼 x, 𝔼 y, (𝔼 z, f x z * g y z) ^ k) ^ 2 ≤
      (𝔼 x, 𝔼 y, (𝔼 z, f x z * f y z) ^ k) *
        (𝔼 x, 𝔼 y, (𝔼 z, g x z * g y z) ^ k) := by
  simp_rw [pairing_moment]
  simpa only [pow_two] using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun zs : Fin k → Z => 𝔼 x, ∏ i, f x (zs i))
    (fun zs : Fin k → Z => 𝔼 y, ∏ i, g y (zs i))
private lemma gridAverage_eq_expect {X Z : Type*} [Fintype X] [Fintype Z]
    (A : X → Z → NNReal) (k p : ℕ) :
    gridAverage A k p = 𝔼 xs : Fin k → X, 𝔼 zs : Fin p → Z,
      ∏ i, ∏ j, (A (xs i) (zs j) : ℝ) := by
  simp only [gridAverage, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, ← Finset.sum_div, div_div, mul_comm]
private lemma shifted_moment_lower {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → ℝ) (p k : ℕ) (hk : k ≤ p)
    (hf : ∀ j : ℕ, 0 ≤ 𝔼 x, 𝔼 y, f x y ^ j) :
    (𝔼 x, 𝔼 y, f x y ^ k) * (p.choose k : ℝ) ≤
      𝔼 x, 𝔼 y, (1 + f x y) ^ p := by
  simp_rw [add_comm (1 : ℝ), add_pow, one_pow, mul_one, Finset.expect_sum_comm,
    ← Finset.expect_mul]
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg (hf j) (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
private lemma gridAverage_two {X Z : Type*} [Fintype X] [Fintype Z]
    (A : X → Z → NNReal) (p : ℕ) :
    gridAverage A 2 p = 𝔼 x, 𝔼 y, (𝔼 z, (A x z : ℝ) * (A y z : ℝ)) ^ p := by
  classical
  rw [gridAverage_eq_expect]
  simp_rw [Fin.prod_univ_two, ← Finset.prod_mul_distrib]
  have hpow (x y : X) :
      (𝔼 z, (A x z : ℝ) * (A y z : ℝ)) ^ p =
        𝔼 zs : Fin p → Z, ∏ i, (A x (zs i) : ℝ) * (A y (zs i) : ℝ) := by
    simpa only [Fintype.piFinset_univ] using
      Finset.expect_pow Finset.univ (fun z => (A x z : ℝ) * (A y z : ℝ)) p
  simp_rw [← hpow]
  calc
    _ = 𝔼 xy : X × X, (𝔼 z, (A xy.1 z : ℝ) * (A xy.2 z : ℝ)) ^ p :=
      Fintype.expect_equiv (finTwoArrowEquiv X) _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ]
      exact Finset.expect_product' Finset.univ Finset.univ
        (fun x y => (𝔼 z, (A x z : ℝ) * (A y z : ℝ)) ^ p)
private lemma regular_moment_bound {X Z : Type*} [Fintype X] [Fintype Z]
    (A : X → Z → NNReal) (p : ℕ) (ε : ℝ) (hp : 0 < p)
    (hreg : IsGridRegular A 2 p ε) :
    (𝔼 x, 𝔼 y, (𝔼 z, (A x z : ℝ) * (A y z : ℝ)) ^ p) ≤
      ((1 + ε) * mean A) ^ (2 * p) := by
  rw [← gridAverage_two]
  have havg : 0 ≤ gridAverage A 2 p := by
    rw [gridAverage_eq_expect]
    positivity
  have hnorm : 0 ≤ gridNorm A 2 p := Real.rpow_nonneg havg _
  have hpow := pow_le_pow_left₀ hnorm hreg (2 * p)
  have hroot : gridNorm A 2 p ^ (2 * p) = gridAverage A 2 p := by
    unfold gridNorm
    change (gridAverage A 2 p ^ (1 / ((2 * p : ℕ) : ℝ))) ^ (2 * p) = _
    simpa only [one_div] using Real.rpow_inv_natCast_pow havg (by omega : 2 * p ≠ 0)
  rwa [hroot] at hpow
private lemma centered_pairing {X Y Z : Type*} [Fintype Z] [Nonempty Z]
    (f : X → Z → ℝ) (g : Y → Z → ℝ)
    (hf : ∀ x, (𝔼 z, f x z) = 1) (hg : ∀ y, (𝔼 z, g y z) = 1)
    (x : X) (y : Y) :
    (𝔼 z, (f x z - 1) * (g y z - 1)) = (𝔼 z, f x z * g y z) - 1 := by
  simp_rw [sub_mul, mul_sub, Finset.expect_sub_distrib, mul_one, one_mul,
    Fintype.expect_const, hf, hg]
  ring
private lemma centered_pairing_moment_sq {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]
    (f : X → Z → ℝ) (g : Y → Z → ℝ) (p k : ℕ) (hk : k ≤ p)
    (hf : ∀ x, (𝔼 z, f x z) = 1) (hg : ∀ y, (𝔼 z, g y z) = 1) :
    (𝔼 x, 𝔼 y, ((𝔼 z, f x z * g y z) - 1) ^ k) ^ 2 *
        (p.choose k : ℝ) ^ 2 ≤
      (𝔼 x, 𝔼 y, (𝔼 z, f x z * f y z) ^ p) *
        (𝔼 x, 𝔼 y, (𝔼 z, g x z * g y z) ^ p) := by
  let f₀ := fun x z => f x z - 1
  let g₀ := fun y z => g y z - 1
  have hcf (x y : X) : 1 + (𝔼 z, f₀ x z * f₀ y z) = 𝔼 z, f x z * f y z := by
    dsimp [f₀]
    rw [centered_pairing f f hf hf]
    ring
  have hcg (x y : Y) : 1 + (𝔼 z, g₀ x z * g₀ y z) = 𝔼 z, g x z * g y z := by
    dsimp [g₀]
    rw [centered_pairing g g hg hg]
    ring
  have hF := shifted_moment_lower (fun x y => 𝔼 z, f₀ x z * f₀ y z) p k hk
    (gram_moment_nonneg f₀)
  have hG := shifted_moment_lower (fun x y => 𝔼 z, g₀ x z * g₀ y z) p k hk
    (gram_moment_nonneg g₀)
  simp_rw [hcf] at hF
  simp_rw [hcg] at hG
  have hFn := gram_moment_nonneg f₀ k
  have hGn := gram_moment_nonneg g₀ k
  have hc : 0 ≤ (p.choose k : ℝ) := Nat.cast_nonneg _
  have hprod := mul_le_mul hF hG (mul_nonneg hGn hc) ((mul_nonneg hFn hc).trans hF)
  have hdec := mul_le_mul_of_nonneg_right (decoupling_sq f₀ g₀ k) (sq_nonneg (p.choose k : ℝ))
  have hbound :
      (𝔼 x, 𝔼 y, (𝔼 z, f₀ x z * g₀ y z) ^ k) ^ 2 * (p.choose k : ℝ) ^ 2 ≤
        (𝔼 x, 𝔼 y, (𝔼 z, f x z * f y z) ^ p) *
          (𝔼 x, 𝔼 y, (𝔼 z, g x z * g y z) ^ p) := by
    calc
      _ ≤ ((𝔼 x, 𝔼 y, (𝔼 z, f₀ x z * f₀ y z) ^ k) *
          (𝔼 x, 𝔼 y, (𝔼 z, g₀ x z * g₀ y z) ^ k)) * (p.choose k : ℝ) ^ 2 := hdec
      _ = ((𝔼 x, 𝔼 y, (𝔼 z, f₀ x z * f₀ y z) ^ k) * (p.choose k : ℝ)) *
          ((𝔼 x, 𝔼 y, (𝔼 z, g₀ x z * g₀ y z) ^ k) * (p.choose k : ℝ)) := by ring
      _ ≤ _ := hprod
  simpa only [f₀, g₀, centered_pairing f g hf hg] using hbound
private lemma row_mean_pos {X Z : Type*} [Fintype X] [Fintype Z]
    [Nonempty X] [Nonempty Z] (A : X → Z → NNReal) (ε : ℝ)
    (hA : ∃ x z, A x z ≠ 0) (hε : ε < 1) (hlb : IsLeftLowerBounded A ε)
    (x : X) : 0 < 𝔼 z, (A x z : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  exact (mul_pos (sub_pos.mpr hε) (mean_pos A hA)).trans_le (hlb x)
private lemma row_normalization_mean_one {X Z : Type*} [Fintype Z]
    (A : X → Z → NNReal) (hrow : ∀ x, 0 < 𝔼 z, (A x z : ℝ)) (x : X) :
    (𝔼 z, (A x z : ℝ) / (𝔼 w, (A x w : ℝ))) = 1 := by
  rw [← Finset.expect_div, div_self (hrow x).ne']
private lemma row_normalization_pairing_le {X Z : Type*} [Fintype Z]
    (A : X → Z → NNReal) (a : ℝ) (ha : 0 < a)
    (hrow : ∀ x, a ≤ 𝔼 z, (A x z : ℝ)) (x y : X) :
    (𝔼 z, ((A x z : ℝ) / (𝔼 w, (A x w : ℝ))) *
      ((A y z : ℝ) / (𝔼 w, (A y w : ℝ)))) ≤
        (𝔼 z, (A x z : ℝ) * (A y z : ℝ)) / a ^ 2 := by
  rw [Finset.expect_div]
  apply Finset.expect_le_expect
  intro z _
  rw [div_mul_div_comm, pow_two]
  exact div_le_div_of_nonneg_left (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
    (mul_pos ha ha) (mul_le_mul (hrow x) (hrow y) ha.le ((ha.le).trans (hrow x)))
private lemma row_normalization_moment_bound {X Z : Type*} [Fintype X] [Fintype Z]
    [Nonempty X] [Nonempty Z] (A : X → Z → NNReal) (p : ℕ) (ε : ℝ)
    (hp : 0 < p) (hε' : ε < 1)
    (hA : ∃ x z, A x z ≠ 0) (hreg : IsGridRegular A 2 p ε)
    (hlb : IsLeftLowerBounded A ε) :
    (𝔼 x, 𝔼 y, (𝔼 z, ((A x z : ℝ) / (𝔼 w, (A x w : ℝ))) *
      ((A y z : ℝ) / (𝔼 w, (A y w : ℝ)))) ^ p) ≤
        ((1 + ε) / (1 - ε)) ^ (2 * p) := by
  have hm := mean_pos A hA
  have ha : 0 < (1 - ε) * mean A := mul_pos (sub_pos.mpr hε') hm
  have hrows (x : X) : (1 - ε) * mean A ≤ 𝔼 z, (A x z : ℝ) := by
    simpa only [Fintype.expect_eq_sum_div_card] using hlb x
  have hpair (x y : X) := row_normalization_pairing_le A ((1 - ε) * mean A) ha hrows x y
  have hpow (x y : X) := pow_le_pow_left₀
    (by positivity : 0 ≤ 𝔼 z, ((A x z : ℝ) / (𝔼 w, (A x w : ℝ))) *
      ((A y z : ℝ) / (𝔼 w, (A y w : ℝ)))) (hpair x y) p
  have hle := Finset.expect_le_expect (s := Finset.univ) (fun x _ =>
    Finset.expect_le_expect (s := Finset.univ) (fun y _ => hpow x y))
  simp_rw [div_pow, ← Finset.expect_div] at hle
  have hreg' := div_le_div_of_nonneg_right (regular_moment_bound A p ε hp hreg)
    (by positivity : 0 ≤ (((1 - ε) * mean A) ^ 2) ^ p)
  have hid : ((1 + ε) * mean A) ^ (2 * p) / (((1 - ε) * mean A) ^ 2) ^ p =
      ((1 + ε) / (1 - ε)) ^ (2 * p) := by
    rw [← pow_mul, mul_pow, mul_pow, div_pow]
    rw [mul_div_mul_right _ _ (pow_ne_zero _ hm.ne')]
  exact hle.trans (hid ▸ hreg')
private lemma parameter_bounds (k : ℕ) (ε : ℝ) (hk : 2 ≤ k)
    (hε : 0 < ε) (hε' : ε < 1 / 20) :
    4 * k ≤ Nat.ceil ((k : ℝ) / ε) ∧
      (Nat.ceil ((k : ℝ) / ε) : ℝ) * ε ≤ (41 / 40 : ℝ) * k := by
  have hkc : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo := (div_le_iff₀ hε).mp (Nat.le_ceil ((k : ℝ) / ε))
  have hhi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) / ε)) hε
  rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at hhi
  constructor
  · have hle : ((4 * k : ℕ) : ℝ) ≤ Nat.ceil ((k : ℝ) / ε) := by
      push_cast
      nlinarith
    exact_mod_cast hle
  · nlinarith
private lemma choose_lower_bound (p n : ℕ) (a : ℝ) (hn : 0 < n)
    (ha : 0 ≤ a) (hscale : a * n ≤ (p + 1 - n : ℕ)) :
    a ^ n ≤ (p.choose n : ℝ) := by
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hnpos : 0 < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn) _
  have hpow := pow_le_pow_left₀ (mul_nonneg ha (Nat.cast_nonneg _)) hscale n
  rw [mul_pow] at hpow
  have hfacpos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    a ^ n = (a ^ n * (n : ℝ) ^ n) / (n : ℝ) ^ n := by rw [mul_div_cancel_right₀ _ hnpos.ne']
    _ ≤ ((p + 1 - n : ℕ) : ℝ) ^ n / (n : ℝ) ^ n :=
      div_le_div_of_nonneg_right hpow hnpos.le
    _ ≤ ((p + 1 - n : ℕ) : ℝ) ^ n / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hfacpos hfac
    _ ≤ _ := Nat.pow_le_choose n p
private lemma centered_choose_bound (k : ℕ) (ε : ℝ) (hk : 2 ≤ k)
    (hε : 0 < ε) (hε' : ε < 1 / 20) :
    (1 / (5 * ε)) ^ (4 * k) ≤ (Nat.ceil ((k : ℝ) / ε)).choose (4 * k) := by
  let p := Nat.ceil ((k : ℝ) / ε)
  have hpn := (parameter_bounds k ε hk hε hε').1
  have hlo := (div_le_iff₀ hε).mp (Nat.le_ceil ((k : ℝ) / ε))
  have hsub : ((p + 1 - 4 * k : ℕ) : ℝ) = (p : ℝ) + 1 - 4 * k := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  apply choose_lower_bound p (4 * k) (1 / (5 * ε)) (by omega) (by positivity)
  rw [hsub, one_div, inv_mul_eq_div]
  push_cast
  have hkc : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hεbound : 4 * ε ≤ (1 / 5 : ℝ) := by linarith
  apply (div_le_iff₀ (by positivity : 0 < 5 * ε)).mpr
  have hmul := mul_le_mul_of_nonneg_right hεbound hkc.le
  dsimp [p] at *
  nlinarith
private lemma ratio_power_bound (k p : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε < 1 / 20)
    (hpe : (p : ℝ) * ε ≤ (41 / 40 : ℝ) * k) :
    ((1 + ε) / (1 - ε)) ^ (2 * p) ≤ (16 / 5 : ℝ) ^ (4 * k) := by
  have hd : 0 < 1 - ε := by linarith
  have hr : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) hd
  have hl : Real.log ((1 + ε) / (1 - ε)) ≤ (40 / 19 : ℝ) * ε := by
    have h := Real.log_le_sub_one_of_pos hr
    have ht : (1 + ε) / (1 - ε) - 1 ≤ (40 / 19 : ℝ) * ε := by
      apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ hd).mpr
      nlinarith
    exact h.trans ht
  have hexp : Real.exp (9 / 8 : ℝ) ≤ (16 / 5 : ℝ) := by
    have h1 : Real.exp 1 ≤ (11 / 4 : ℝ) := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have h2 := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1)
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.exp_add]
    have hmul := mul_le_mul h1 h2 (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 11 / 4)
    norm_num at hmul ⊢
    linarith
  calc
    _ = Real.exp (Real.log ((1 + ε) / (1 - ε)) * ((2 * p : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr]
    _ ≤ Real.exp ((9 / 8 : ℝ) * ((4 * k : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ 2 * p)
      push_cast
      nlinarith
    _ = (Real.exp (9 / 8 : ℝ)) ^ (4 * k) := by rw [Real.exp_mul, Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hexp _
private lemma normalizedProduct_eq_pairing {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (A : X → Z → NNReal) (B : Y → Z → NNReal) (x : X) (y : Y) :
    normalizedProduct A B x y =
      𝔼 z, ((A x z : ℝ) / mean A) * ((B y z : ℝ) / mean B) := by
  simp only [normalizedProduct, div_mul_div_comm, ← Finset.expect_div,
    Fintype.expect_eq_sum_div_card]
private lemma normalized_self_moment_bound {X Z : Type*} [Fintype X] [Fintype Z]
    [Nonempty X] [Nonempty Z] (A : X → Z → NNReal) (p : ℕ) (ε : ℝ)
    (hp : 0 < p) (hA : ∃ x z, A x z ≠ 0) (hreg : IsGridRegular A 2 p ε) :
    (𝔼 x, 𝔼 y, (𝔼 z, ((A x z : ℝ) / mean A) * ((A y z : ℝ) / mean A)) ^ p) ≤
      (1 + ε) ^ (2 * p) := by
  have hm := mean_pos A hA
  simp_rw [div_mul_div_comm, ← Finset.expect_div, div_pow, ← Finset.expect_div]
  have hle := div_le_div_of_nonneg_right (regular_moment_bound A p ε hp hreg)
    (by positivity : 0 ≤ (mean A * mean A) ^ p)
  have hid : ((1 + ε) * mean A) ^ (2 * p) / (mean A * mean A) ^ p =
      (1 + ε) ^ (2 * p) := by
    rw [← pow_two, ← pow_mul, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hm.ne')]
  exact hid ▸ hle
private lemma normalized_product_moment_bound {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (A : X → Z → NNReal) (B : Y → Z → NNReal) (p : ℕ) (ε : ℝ)
    (hp : 0 < p) (hε : 0 < ε) (hA : ∃ x z, A x z ≠ 0) (hB : ∃ y z, B y z ≠ 0)
    (hA_reg : IsGridRegular A 2 p ε) (hB_reg : IsGridRegular B 2 p ε) :
    (𝔼 x, 𝔼 y, normalizedProduct A B x y ^ p) ≤ (1 + ε) ^ (2 * p) := by
  simp_rw [normalizedProduct_eq_pairing]
  have hAn := normalized_self_moment_bound A p ε hp hA hA_reg
  have hBn := normalized_self_moment_bound B p ε hp hB hB_reg
  have hdec := decoupling_sq (fun x z => (A x z : ℝ) / mean A)
    (fun y z => (B y z : ℝ) / mean B) p
  have hmA := mean_pos A hA
  have hmB := mean_pos B hB
  have hA0 : 0 ≤ 𝔼 x, 𝔼 y,
      (𝔼 z, ((A x z : ℝ) / mean A) * ((A y z : ℝ) / mean A)) ^ p := by positivity
  have hB0 : 0 ≤ 𝔼 x, 𝔼 y,
      (𝔼 z, ((B x z : ℝ) / mean B) * ((B y z : ℝ) / mean B)) ^ p := by positivity
  have hprod := mul_le_mul hAn hBn hB0 (hA0.trans hAn)
  have hM : 0 ≤ 𝔼 x, 𝔼 y,
      (𝔼 z, ((A x z : ℝ) / mean A) * ((B y z : ℝ) / mean B)) ^ p := by positivity
  have hR : 0 ≤ (1 + ε) ^ (2 * p) := by positivity
  nlinarith [hdec.trans hprod]
private lemma positive_shifted_power (v : ℝ) (p k : ℕ) (hv : 0 ≤ v)
    (hk : 0 < k) (hkp : k ≤ p) :
    max (v - 1) 0 ^ k * (p.choose k : ℝ) ≤ v ^ p := by
  by_cases h : 1 ≤ v
  · have hu : 0 ≤ v - 1 := sub_nonneg.mpr h
    have hsum := Finset.single_le_sum (s := Finset.range (p + 1))
      (f := fun j => (v - 1) ^ j * (p.choose j : ℝ))
      (fun j _ => mul_nonneg (pow_nonneg hu _) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkp))
    have hid : ∑ j ∈ Finset.range (p + 1), (v - 1) ^ j * (p.choose j : ℝ) = v ^ p := by
      simpa only [one_pow, mul_one, sub_add_cancel] using (add_pow (v - 1) 1 p).symm
    simpa only [max_eq_left hu, hid] using hsum
  · rw [max_eq_right (by linarith : v - 1 ≤ 0), zero_pow hk.ne', zero_mul]
    exact pow_nonneg hv _
private lemma positive_choose_bound (k : ℕ) (ε : ℝ) (hk : 2 ≤ k)
    (hε : 0 < ε) (hε' : ε < 1 / 20) :
    (19 / (20 * ε)) ^ k ≤ (Nat.ceil ((k : ℝ) / ε)).choose k := by
  let p := Nat.ceil ((k : ℝ) / ε)
  have hpn := (parameter_bounds k ε hk hε hε').1
  have hlo := (div_le_iff₀ hε).mp (Nat.le_ceil ((k : ℝ) / ε))
  have hsub : ((p + 1 - k : ℕ) : ℝ) = (p : ℝ) + 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  apply choose_lower_bound p k (19 / (20 * ε)) (by omega) (by positivity)
  rw [hsub, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 20 * ε)).mpr
  have hkc : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hε'.le hkc
  dsimp [p] at *
  nlinarith
private lemma uncentered_power_bound (k p : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hpe : (p : ℝ) * ε ≤ (41 / 40 : ℝ) * k) :
    (1 + ε) ^ (2 * p) ≤ (605 / 76 : ℝ) ^ k := by
  have hpos : 0 < 1 + ε := by linarith
  have hl : Real.log (1 + ε) ≤ ε := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hpos
  have hexp : Real.exp (41 / 20 : ℝ) ≤ (605 / 76 : ℝ) := by
    have h1 : Real.exp 1 ≤ (11 / 4 : ℝ) := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have h2 := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 20)
      (by norm_num : (1 / 20 : ℝ) < 1)
    have hsq := pow_le_pow_left₀ (Real.exp_nonneg _) h1 2
    rw [show (41 / 20 : ℝ) = 1 * 2 + 1 / 20 by norm_num, Real.exp_add,
      Real.exp_mul, Real.rpow_ofNat]
    exact (mul_le_mul hsq h2 (Real.exp_nonneg _) (by norm_num)).trans (by norm_num)
  calc
    _ = Real.exp (Real.log (1 + ε) * ((2 * p : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos]
    _ ≤ Real.exp ((41 / 20 : ℝ) * k) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ 2 * p)
      push_cast
      nlinarith
    _ = Real.exp (41 / 20 : ℝ) ^ k := by rw [Real.exp_mul, Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hexp _
private lemma positive_product_moment_bound {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (A : X → Z → NNReal) (B : Y → Z → NNReal) (k : ℕ) (ε : ℝ)
    (hk : 2 ≤ k) (hε : 0 < ε) (hε' : ε < 1 / 20)
    (hA : ∃ x z, A x z ≠ 0) (hB : ∃ y z, B y z ≠ 0)
    (hA_reg : IsGridRegular A 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hB_reg : IsGridRegular B 2 (Nat.ceil ((k : ℝ) / ε)) ε) :
    (𝔼 x, 𝔼 y, max (normalizedProduct A B x y - 1) 0 ^ k) ≤ (17 / 2 * ε) ^ k := by
  let p := Nat.ceil ((k : ℝ) / ε)
  have hpars := parameter_bounds k ε hk hε hε'
  have hp : 0 < p := by dsimp [p]; omega
  have hkp : k ≤ p := by dsimp [p]; omega
  have hmA := mean_pos A hA
  have hmB := mean_pos B hB
  have hD (x : X) (y : Y) : 0 ≤ normalizedProduct A B x y := by
    rw [normalizedProduct_eq_pairing]
    positivity
  have hpoint (x : X) (y : Y) := positive_shifted_power (normalizedProduct A B x y) p k
    (hD x y) (by omega) hkp
  have hexpect := Finset.expect_le_expect (s := Finset.univ) (fun x _ =>
    Finset.expect_le_expect (s := Finset.univ) (fun y _ => hpoint x y))
  simp_rw [← Finset.expect_mul] at hexpect
  have hraw := (normalized_product_moment_bound A B p ε hp hε hA hB hA_reg hB_reg).trans
    (uncentered_power_bound k p ε hε hpars.2)
  have hc := positive_choose_bound k ε hk hε hε'
  have hcpos : 0 < (p.choose k : ℝ) :=
    (pow_pos (by positivity : (0 : ℝ) < 19 / (20 * ε)) k).trans_le hc
  have ht : 0 ≤ (17 / 2 * ε) ^ k := by positivity
  have hnum : (605 / 76 : ℝ) ^ k ≤ ((17 / 2 * ε) ^ k) * (p.choose k : ℝ) := by
    calc
      _ ≤ (323 / 40 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (17 / 2 * ε) ^ k * (19 / (20 * ε)) ^ k := by
        rw [← mul_pow]
        congr 1
        field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc ht
  exact (mul_le_mul_iff_left₀ hcpos).mp (by
    simpa only [mul_comm] using hexpect.trans (hraw.trans hnum))
private lemma moment_sq_le {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → ℝ) (n : ℕ) :
    (𝔼 x, 𝔼 y, f x y ^ n) ^ 2 ≤ 𝔼 x, 𝔼 y, f x y ^ (2 * n) := by
  have hx := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => 𝔼 y, f x y ^ n) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const] at hx
  have hy (x : X) := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun y => f x y ^ n) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const, ← pow_mul, Nat.mul_comm n 2] at hy
  exact hx.trans (Finset.expect_le_expect (fun x _ => hy x))
private lemma moment_bound_of_fourth {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → ℝ) (k : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hfour : (𝔼 x, 𝔼 y, |f x y| ^ (4 * k)) ≤ c ^ (4 * k)) :
    (𝔼 x, 𝔼 y, |f x y| ^ k) ≤ c ^ k := by
  have h1 := moment_sq_le (fun x y => |f x y|) k
  have h2 := moment_sq_le (fun x y => |f x y|) (2 * k)
  have h1' := pow_le_pow_left₀ (sq_nonneg _) h1 2
  simp only [show 2 * (2 * k) = 4 * k by omega] at h2
  have hfour' : (𝔼 x, 𝔼 y, |f x y| ^ k) ^ 4 ≤ (c ^ k) ^ 4 := by
    simpa only [← pow_mul, Nat.mul_assoc, Nat.mul_comm k 4] using (h1'.trans h2).trans hfour
  exact (pow_le_pow_iff_left₀ (by positivity) (pow_nonneg hc _) (by decide : 4 ≠ 0)).mp hfour'
private noncomputable def rowNormalized {X Z : Type*} [Fintype Z]
    (A : X → Z → NNReal) (x : X) (z : Z) : ℝ :=
  (A x z : ℝ) / (𝔼 w, (A x w : ℝ))
private lemma row_normalized_centered_moment_bound {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (A : X → Z → NNReal) (B : Y → Z → NNReal) (k : ℕ) (ε : ℝ)
    (hk : 2 ≤ k) (hε : 0 < ε) (hε' : ε < 1 / 20)
    (hA : ∃ x z, A x z ≠ 0) (hB : ∃ y z, B y z ≠ 0)
    (hA_reg : IsGridRegular A 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hB_reg : IsGridRegular B 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hA_lb : IsLeftLowerBounded A ε) (hB_lb : IsLeftLowerBounded B ε) :
    (𝔼 x, 𝔼 y, |(𝔼 z, rowNormalized A x z * rowNormalized B y z) - 1| ^ k) ≤
      (16 * ε) ^ k := by
  let p := Nat.ceil ((k : ℝ) / ε)
  let C := fun x y => (𝔼 z, rowNormalized A x z * rowNormalized B y z) - 1
  have hpars := parameter_bounds k ε hk hε hε'
  have hp : 0 < p := by dsimp [p]; omega
  have hε1 : ε < 1 := by linarith
  have hAr := row_mean_pos A ε hA hε1 hA_lb
  have hBr := row_mean_pos B ε hB hε1 hB_lb
  have hA1 := row_normalization_mean_one A hAr
  have hB1 := row_normalization_mean_one B hBr
  have hAn := (row_normalization_moment_bound A p ε hp hε1 hA hA_reg hA_lb).trans
    (ratio_power_bound k p ε hε hε' hpars.2)
  have hBn := (row_normalization_moment_bound B p ε hp hε1 hB hB_reg hB_lb).trans
    (ratio_power_bound k p ε hε hε' hpars.2)
  have hdec := centered_pairing_moment_sq (rowNormalized A) (rowNormalized B) p (4 * k)
    hpars.1 hA1 hB1
  have hR : 0 ≤ (16 / 5 : ℝ) ^ (4 * k) := by positivity
  have hAn0 : 0 ≤ 𝔼 x, 𝔼 y, (𝔼 z, rowNormalized A x z * rowNormalized A y z) ^ p := by
    dsimp [rowNormalized]
    positivity
  have hBn0 : 0 ≤ 𝔼 x, 𝔼 y, (𝔼 z, rowNormalized B x z * rowNormalized B y z) ^ p := by
    dsimp [rowNormalized]
    positivity
  have hprod := mul_le_mul hAn hBn hBn0 (hAn0.trans hAn)
  have hc := centered_choose_bound k ε hk hε hε'
  have htpos : 0 < (1 / (5 * ε)) ^ (4 * k) := by positivity
  have hM0 : 0 ≤ 𝔼 x, 𝔼 y, C x y ^ (4 * k) := by
    apply Finset.expect_nonneg
    intro x _
    apply Finset.expect_nonneg
    intro y _
    exact (show Even (4 * k) from ⟨2 * k, by omega⟩).pow_nonneg (C x y)
  have hMC : (𝔼 x, 𝔼 y, C x y ^ (4 * k)) * (p.choose (4 * k) : ℝ) ≤
      (16 / 5 : ℝ) ^ (4 * k) := by
    dsimp [C] at *
    nlinarith [hdec.trans hprod, (by positivity : 0 ≤ (p.choose (4 * k) : ℝ))]
  have hMt := (mul_le_mul_of_nonneg_left hc hM0).trans hMC
  have hid : (16 / 5 : ℝ) ^ (4 * k) = (16 * ε) ^ (4 * k) *
      (1 / (5 * ε)) ^ (4 * k) := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [hid] at hMt
  have hM : (𝔼 x, 𝔼 y, C x y ^ (4 * k)) ≤ (16 * ε) ^ (4 * k) :=
    (mul_le_mul_iff_left₀ htpos).mp hMt
  apply moment_bound_of_fourth C k (16 * ε) (by positivity)
  simpa only [(show Even (4 * k) from ⟨2 * k, by omega⟩).pow_abs] using hM
private lemma normalized_product_lower {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (A : X → Z → NNReal) (B : Y → Z → NNReal) (ε : ℝ) (hε : ε < 1)
    (hA : ∃ x z, A x z ≠ 0) (hB : ∃ y z, B y z ≠ 0)
    (hA_lb : IsLeftLowerBounded A ε) (hB_lb : IsLeftLowerBounded B ε)
    (x : X) (y : Y) :
    (1 - ε) ^ 2 * (𝔼 z, rowNormalized A x z * rowNormalized B y z) ≤
      normalizedProduct A B x y := by
  have hmA := mean_pos A hA
  have hmB := mean_pos B hB
  have ha : 0 < 1 - ε := sub_pos.mpr hε
  have hrowA : (1 - ε) * mean A ≤ 𝔼 z, (A x z : ℝ) := by
    simpa only [Fintype.expect_eq_sum_div_card] using hA_lb x
  have hrowB : (1 - ε) * mean B ≤ 𝔼 z, (B y z : ℝ) := by
    simpa only [Fintype.expect_eq_sum_div_card] using hB_lb y
  have hprod := mul_le_mul hrowA hrowB (by positivity) ((mul_pos ha hmA).le.trans hrowA)
  have hden : (mean A * mean B) * (1 - ε) ^ 2 ≤
      (𝔼 z, (A x z : ℝ)) * (𝔼 z, (B y z : ℝ)) := by
    calc
      _ = ((1 - ε) * mean A) * ((1 - ε) * mean B) := by ring
      _ ≤ _ := hprod
  have hle : (𝔼 z, rowNormalized A x z * rowNormalized B y z) ≤
      normalizedProduct A B x y / (1 - ε) ^ 2 := by
    simp only [rowNormalized, div_mul_div_comm, ← Finset.expect_div,
      normalizedProduct_eq_pairing, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  simpa only [mul_comm] using (le_div_iff₀ (pow_pos ha 2)).mp hle
private lemma moment_add_constant {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (u : X → Y → ℝ) (k : ℕ) (ε : ℝ)
    (hu : ∀ x y, 0 ≤ u x y) (hε : 0 ≤ ε)
    (hbound : (𝔼 x, 𝔼 y, u x y ^ k) ≤ (16 * ε) ^ k) :
    (𝔼 x, 𝔼 y, (u x y + 2 * ε) ^ k) ≤ (18 * ε) ^ k := by
  have hpoint (x : X) (y : Y) : (u x y + 2 * ε) ^ k ≤
      (8 / 9 : ℝ) * (9 / 8 : ℝ) ^ k * u x y ^ k + (1 / 9 : ℝ) * (18 * ε) ^ k := by
    have huxy := hu x y
    have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
      (fun i : Fin 2 => if i = 0 then (8 / 9 : ℝ) else 1 / 9)
      (fun i : Fin 2 => if i = 0 then (9 / 8 : ℝ) * u x y else 18 * ε)
      (by intro i _; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
      (by
        intro i _
        fin_cases i
        · change 0 ≤ (9 / 8 : ℝ) * u x y
          positivity
        · change 0 ≤ 18 * ε
          positivity) k
    norm_num [Fin.sum_univ_two] at h
    convert h using 1 <;> ring
  calc
    _ ≤ 𝔼 x, 𝔼 y,
        ((8 / 9 : ℝ) * (9 / 8 : ℝ) ^ k * u x y ^ k + (1 / 9 : ℝ) * (18 * ε) ^ k) :=
      Finset.expect_le_expect (fun x _ => Finset.expect_le_expect (fun y _ => hpoint x y))
    _ = (8 / 9 : ℝ) * (9 / 8 : ℝ) ^ k * (𝔼 x, 𝔼 y, u x y ^ k) +
        (1 / 9 : ℝ) * (18 * ε) ^ k := by
      simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
    _ ≤ (8 / 9 : ℝ) * (9 / 8 : ℝ) ^ k * (16 * ε) ^ k +
        (1 / 9 : ℝ) * (18 * ε) ^ k :=
      add_le_add (mul_le_mul_of_nonneg_left hbound
        (by positivity : (0 : ℝ) ≤ (8 / 9 : ℝ) * (9 / 8 : ℝ) ^ k)) le_rfl
    _ = (18 * ε) ^ k := by
      rw [mul_assoc, ← mul_pow]
      have hid : (9 / 8 : ℝ) * (16 * ε) = 18 * ε := by ring
      rw [hid]
      ring
private lemma negative_product_moment_bound {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (A : X → Z → NNReal) (B : Y → Z → NNReal) (k : ℕ) (ε : ℝ)
    (hk : 2 ≤ k) (hε : 0 < ε) (hε' : ε < 1 / 20)
    (hA : ∃ x z, A x z ≠ 0) (hB : ∃ y z, B y z ≠ 0)
    (hA_reg : IsGridRegular A 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hB_reg : IsGridRegular B 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hA_lb : IsLeftLowerBounded A ε) (hB_lb : IsLeftLowerBounded B ε) :
    (𝔼 x, 𝔼 y, max (1 - normalizedProduct A B x y) 0 ^ k) ≤ (18 * ε) ^ k := by
  let C := fun x y => 𝔼 z, rowNormalized A x z * rowNormalized B y z
  have hC := row_normalized_centered_moment_bound A B k ε hk hε hε' hA hB
    hA_reg hB_reg hA_lb hB_lb
  have hconst := moment_add_constant (fun x y => |C x y - 1|) k ε
    (fun _ _ => abs_nonneg _) hε.le hC
  have hε1 : ε < 1 := by linarith
  have ha : 0 ≤ (1 - ε) ^ 2 := sq_nonneg _
  have ha1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
  have hpoint (x : X) (y : Y) : max (1 - normalizedProduct A B x y) 0 ≤
      |C x y - 1| + 2 * ε := by
    apply max_le
    · have hl := normalized_product_lower A B ε hε1 hA hB hA_lb hB_lb x y
      have habs : 1 - C x y ≤ |C x y - 1| := by
        simpa only [abs_sub_comm] using le_abs_self (1 - C x y)
      have hmul := mul_le_mul_of_nonneg_left habs ha
      have hmul' := mul_le_mul_of_nonneg_right ha1 (abs_nonneg (C x y - 1))
      dsimp [C] at *
      nlinarith [sq_nonneg ε]
    · positivity
  exact (Finset.expect_le_expect (fun x _ => Finset.expect_le_expect
    (fun y _ => pow_le_pow_left₀ (le_max_right _ _) (hpoint x y) k))).trans hconst
private lemma centered_power_split (v : ℝ) (k : ℕ) (hk : 0 < k) :
    |v - 1| ^ k = max (v - 1) 0 ^ k + max (1 - v) 0 ^ k := by
  by_cases h : 1 ≤ v
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith), zero_pow hk.ne', add_zero]
  · rw [abs_of_neg (by linarith), max_eq_right (by linarith),
      max_eq_left (by linarith), zero_pow hk.ne', zero_add]
    congr 1
    ring
private lemma final_constants (k : ℕ) (ε : ℝ) (hk : 0 < k) (heven : Even k)
    (hε : 0 ≤ ε) : (17 / 2 * ε) ^ k + (18 * ε) ^ k ≤ (20 * ε) ^ k := by
  obtain ⟨n, hn⟩ := heven
  have hn0 : n ≠ 0 := by omega
  have hk2 : k = 2 * n := by omega
  have hsum := pow_add_pow_le (by norm_num : (0 : ℝ) ≤ (17 / 2 : ℝ) ^ 2)
    (by norm_num : (0 : ℝ) ≤ (18 : ℝ) ^ 2) hn0
  have hnum : (17 / 2 : ℝ) ^ k + (18 : ℝ) ^ k ≤ (20 : ℝ) ^ k := by
    rw [hk2, pow_mul, pow_mul, pow_mul]
    exact hsum.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  simpa only [mul_pow, ← add_mul] using mul_le_mul_of_nonneg_right hnum (pow_nonneg hε k)
private lemma lpNorm_le_of_moment_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → ℝ) (k : ℕ) (c : ℝ) (hk : 0 < k) (hc : 0 ≤ c)
    (hbound : (𝔼 x, 𝔼 y, |f x y| ^ k) ≤ c ^ k) : lpNorm f k ≤ c := by
  have hmoment : (∑ x, ∑ y, |f x y| ^ k) /
      (Fintype.card X * Fintype.card Y : ℝ) = 𝔼 x, 𝔼 y, |f x y| ^ k := by
    simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div, mul_comm]
  have hmoment_nonneg : 0 ≤ 𝔼 x, 𝔼 y, |f x y| ^ k := by positivity
  have hnorm : 0 ≤ lpNorm f k := by
    unfold lpNorm
    rw [hmoment]
    exact Real.rpow_nonneg hmoment_nonneg _
  have hroot : lpNorm f k ^ k = 𝔼 x, 𝔼 y, |f x y| ^ k := by
    unfold lpNorm
    rw [Real.rpow_eq_pow, hmoment]
    simpa only [one_div] using Real.rpow_inv_natCast_pow
      (by positivity : 0 ≤ 𝔼 x, 𝔼 y, |f x y| ^ k) hk.ne'
  apply (pow_le_pow_iff_left₀ hnorm hc hk.ne').mp
  rwa [hroot]

/-- **Regular matrices have uniform products (Kelley–Lovett–Meka).** Let `A`
and `B` be nonzero nonnegative matrices on nonempty finite sets, `k ≥ 1` an
even moment order, `0 < ε < 1/20`, and `p = ⌈k/ε⌉`. If `A` and `B` are both
`U(2,p)`-regular (`‖·‖_{U(2,p)} ≤ (1+ε)𝔼[·]`) and `ε`-left-lower-bounded, then
the normalized product `D = (A∘B)/(𝔼[A]𝔼[B])` satisfies `‖D - 1‖_k ≤ 20ε`:
the product is close to uniform, so for most left-right pairs the 2-path
count is close to its expectation. For Boolean `A`, `B`, `D(x,y)` is the
number of 2-paths `x-z-y` divided by `|Z| * 𝔼[A] * 𝔼[B]`.

Sources: Z. Kelley, S. Lovett and R. Meka, "Explicit separations between
randomized and deterministic Number-on-Forehead communication", ECCC TR23-124
(2023), arXiv:2308.12451, Lemma 4.8; A. Abboud, N. Fischer, Z. Kelley,
S. Lovett and R. Meka, "New Graph Decompositions and Combinatorial Boolean
Matrix Multiplication Algorithms", STOC (2024), arXiv:2311.09095, Theorem 2.1;
Z. Kelley and R. Meka, "Strong Bounds for 3-Progressions", FOCS (2023),
arXiv:2302.05537. -/
public theorem grid_regular_product_uniform {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (A : X → Z → NNReal) (B : Y → Z → NNReal) (k : ℕ) (ε : ℝ)
    (hk : 0 < k) (hk_even : Even k) (hε : 0 < ε) (hε' : ε < 1 / 20)
    (hA : ∃ x z, A x z ≠ 0) (hB : ∃ y z, B y z ≠ 0)
    (hA_reg : IsGridRegular A 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hB_reg : IsGridRegular B 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hA_lb : IsLeftLowerBounded A ε) (hB_lb : IsLeftLowerBounded B ε) :
    lpNorm (fun x y => normalizedProduct A B x y - 1) k ≤ 20 * ε := by
  have hk2 : 2 ≤ k := by
    obtain ⟨n, hn⟩ := hk_even
    omega
  have hpos := positive_product_moment_bound A B k ε hk2 hε hε' hA hB hA_reg hB_reg
  have hneg := negative_product_moment_bound A B k ε hk2 hε hε' hA hB
    hA_reg hB_reg hA_lb hB_lb
  apply lpNorm_le_of_moment_bound _ k (20 * ε) hk (by positivity)
  simp_rw [centered_power_split _ k hk, Finset.expect_add_distrib]
  exact (add_le_add hpos hneg).trans (final_constants k ε hk hk_even hε.le)

end Cslib.GridRegularityWanted
