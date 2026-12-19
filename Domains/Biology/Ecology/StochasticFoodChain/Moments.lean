/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.Model
public import Domains.Biology.Ecology.StochasticFoodChain.Flow
public import Mathlib

/-! Helpers for the stochastic food chain persistence and extinction theorem. -/

@[expose] public section

open Domains.Biology.Ecology.StochasticFoodChain
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainMoments
/- `a * b ≤ 1` for `a ≤ 1` and `0 ≤ b ≤ 1`. -/
lemma mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-! ## Part 1: deterministic calculus along lines -/

lemma nonpos_of_deriv_nonpos {φ φ' : ℝ → ℝ} (hd : ∀ θ, HasDerivAt φ (φ' θ) θ)
    (hn : ∀ θ, 0 ≤ θ → φ' θ ≤ 0) (h0 : φ 0 ≤ 0) {θ : ℝ} (hθ : 0 ≤ θ) : φ θ ≤ 0 := by
  have hanti : AntitoneOn φ (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · intro x _; exact (hd x).hasDerivWithinAt
    · intro x hx; rw [interior_Ici] at hx; exact hn x (le_of_lt hx)
  exact (hanti (self_mem_Ici) hθ hθ).trans h0

lemma taylor3_le {g g1 g2 g3 : ℝ → ℝ} (h0 : ∀ θ, HasDerivAt g (g1 θ) θ)
    (h1 : ∀ θ, HasDerivAt g1 (g2 θ) θ) (h2 : ∀ θ, HasDerivAt g2 (g3 θ) θ)
    {K : ℝ} (hK : ∀ θ, g3 θ ≤ K) :
    g 1 - g 0 - g1 0 - g2 0 / 2 ≤ K / 6 := by
  have e3 : ∀ θ, 0 ≤ θ → g2 θ - g2 0 - K * θ ≤ 0 := by
    intro θ hθ
    refine nonpos_of_deriv_nonpos (φ := fun θ => g2 θ - g2 0 - K * θ) (φ' := fun θ => g3 θ - K)
      (fun θ => ?_) (fun θ _ => by linarith [hK θ]) (by simp) hθ
    have := ((h2 θ).sub_const (g2 0)).fun_sub ((hasDerivAt_id θ).const_mul K)
    simpa using this
  have e2 : ∀ θ, 0 ≤ θ → g1 θ - g1 0 - θ * g2 0 - K * θ ^ 2 / 2 ≤ 0 := by
    intro θ hθ
    refine nonpos_of_deriv_nonpos (φ := fun θ => g1 θ - g1 0 - θ * g2 0 - K * θ ^ 2 / 2)
      (φ' := fun θ => g2 θ - g2 0 - K * θ) (fun θ => ?_) e3 (by simp) hθ
    have := (((h1 θ).sub_const (g1 0)).fun_sub ((hasDerivAt_id θ).mul_const (g2 0))).fun_sub
      (((hasDerivAt_pow 2 θ).const_mul K).div_const 2)
    convert this using 1
    · simp
    · ring
  have e1 := nonpos_of_deriv_nonpos
    (φ := fun θ => g θ - g 0 - θ * g1 0 - θ ^ 2 / 2 * g2 0 - K * θ ^ 3 / 6)
    (φ' := fun θ => g1 θ - g1 0 - θ * g2 0 - K * θ ^ 2 / 2) (fun θ => ?_) e2 (by simp)
    (zero_le_one)
  · simp at e1; linarith
  · have := ((((h0 θ).sub_const (g 0)).fun_sub ((hasDerivAt_id θ).mul_const (g1 0))).fun_sub
      (((hasDerivAt_pow 2 θ).div_const 2).mul_const (g2 0))).fun_sub
      (((hasDerivAt_pow 3 θ).const_mul K).div_const 6)
    convert this using 1
    · simp
    · ring

lemma taylor3_abs {g g1 g2 g3 : ℝ → ℝ} (h0 : ∀ θ, HasDerivAt g (g1 θ) θ)
    (h1 : ∀ θ, HasDerivAt g1 (g2 θ) θ) (h2 : ∀ θ, HasDerivAt g2 (g3 θ) θ)
    {K : ℝ} (hK : ∀ θ, |g3 θ| ≤ K) :
    |g 1 - g 0 - g1 0 - g2 0 / 2| ≤ K / 6 := by
  rw [abs_le]
  constructor
  · have := taylor3_le (g := fun θ => -g θ) (g1 := fun θ => -g1 θ) (g2 := fun θ => -g2 θ)
      (g3 := fun θ => -g3 θ) (fun θ => (h0 θ).neg) (fun θ => (h1 θ).neg) (fun θ => (h2 θ).neg)
      (K := K) (fun θ => by have := hK θ; rw [abs_le] at this; linarith)
    linarith
  · exact taylor3_le h0 h1 h2 (fun θ => (le_abs_self _).trans (hK θ))

/- Weighted exponential sums along the line `θ ↦ θ e`. -/
def L {n : ℕ} (a e b : Fin n → ℝ) (j : ℕ) (θ : ℝ) : ℝ :=
  ∑ k, a k * e k ^ j * Real.exp (θ * e k) * b k

lemma hasDerivAt_L {n : ℕ} (a e b : Fin n → ℝ) (j : ℕ) (θ : ℝ) :
    HasDerivAt (L a e b j) (L a e b (j + 1) θ) θ := by
  unfold L
  have : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun θ => a k * e k ^ j * Real.exp (θ * e k) * b k)
        (a k * e k ^ (j + 1) * Real.exp (θ * e k) * b k) θ := by
    intro k _
    have := (((hasDerivAt_id θ).mul_const (e k)).exp.const_mul (a k * e k ^ j)).mul_const (b k)
    exact this.congr_deriv (by simp only [id, one_mul]; ring)
  exact HasDerivAt.fun_sum this

lemma abs_L_le {n : ℕ} {a e b : Fin n → ℝ} {m Bb : ℝ} (ha : ∀ k, 0 ≤ a k) (hm0 : 0 ≤ m)
    (hm : ∀ k, a k ≠ 0 → |e k| ≤ m) (hb : ∀ k, a k ≠ 0 → |b k| ≤ Bb) (j : ℕ) (θ : ℝ) :
    |L a e b j θ| ≤ m ^ j * Bb * L a e 1 0 θ := by
  unfold L
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  by_cases hk : a k = 0
  · simp [hk]
  have hB : 0 ≤ Bb := (abs_nonneg _).trans (hb k hk)
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (ha k), abs_of_pos (Real.exp_pos _)]
  have h1 : |e k| ^ j ≤ m ^ j := pow_le_pow_left₀ (abs_nonneg _) (hm k hk) j
  have h2 := hb k hk
  have hx : 0 ≤ a k * Real.exp (θ * e k) := mul_nonneg (ha k) (Real.exp_pos _).le
  simp only [pow_zero, mul_one, Pi.one_apply]
  calc a k * |e k| ^ j * Real.exp (θ * e k) * |b k|
      = (a k * Real.exp (θ * e k)) * (|e k| ^ j * |b k|) := by ring
    _ ≤ (a k * Real.exp (θ * e k)) * (m ^ j * Bb) := by
        apply mul_le_mul_of_nonneg_left _ hx
        exact mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg hm0 _)
    _ = m ^ j * Bb * (a k * Real.exp (θ * e k)) := by ring

lemma L_zero_nonneg {n : ℕ} {a e : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k) (θ : ℝ) :
    0 ≤ L a e 1 0 θ := by
  unfold L
  exact Finset.sum_nonneg fun k _ => by
    simp only [pow_zero, mul_one, Pi.one_apply]; exact mul_nonneg (ha k) (Real.exp_pos _).le

/- The function class for the Dynkin formula. -/
structure GoodF (F F1 F2 F3 : ℝ → ℝ) (C : ℝ) : Prop where
  d0 : ∀ w, 0 < w → HasDerivAt F (F1 w) w
  d1 : ∀ w, 0 < w → HasDerivAt F1 (F2 w) w
  d2 : ∀ w, 0 < w → HasDerivAt F2 (F3 w) w
  b0 : ∀ w, 1 ≤ w → |F w| ≤ C
  b1 : ∀ w, 1 ≤ w → |F1 w| * w ^ 2 ≤ C
  b2 : ∀ w, 1 ≤ w → |F2 w| * w ^ 3 ≤ C
  b3 : ∀ w, 1 ≤ w → |F3 w| * w ^ 3 ≤ C
  m0 : Measurable F
  m1 : Measurable F1
  m2 : Measurable F2

lemma GoodF.C_nonneg {F F1 F2 F3 : ℝ → ℝ} {C : ℝ} (h : GoodF F F1 F2 F3 C) : 0 ≤ C :=
  (abs_nonneg _).trans (h.b0 1 le_rfl)

/- **One-step noise Taylor bound.** -/
theorem noise_taylor {F F1 F2 F3 : ℝ → ℝ} {C : ℝ} (hF : GoodF F F1 F2 F3 C) {n : ℕ}
    {a e : Fin n → ℝ} {m : ℝ} (ha : ∀ k, 0 ≤ a k) (hm0 : 0 ≤ m)
    (hm : ∀ k, a k ≠ 0 → |e k| ≤ m) :
    |F (1 + ∑ k, a k * Real.exp (e k)) - F (1 + ∑ k, a k) -
        F1 (1 + ∑ k, a k) * (∑ k, a k * e k) -
        (F2 (1 + ∑ k, a k) * (∑ k, a k * e k) ^ 2 + F1 (1 + ∑ k, a k) * ∑ k, a k * e k ^ 2) / 2|
      ≤ 5 * C * m ^ 3 / 6 := by
  set S : ℕ → ℝ → ℝ := fun j θ => L a e 1 j θ with hS
  have hW : ∀ θ, 1 ≤ 1 + S 0 θ := fun θ => by simp only [hS]; linarith [L_zero_nonneg (e := e) ha θ]
  have hWpos : ∀ θ, 0 < 1 + S 0 θ := fun θ => lt_of_lt_of_le one_pos (hW θ)
  have dS : ∀ j θ, HasDerivAt (S j) (S (j + 1) θ) θ := fun j θ => hasDerivAt_L a e 1 j θ
  have bS : ∀ j θ, |S j θ| ≤ m ^ j * (1 + S 0 θ) := by
    intro j θ
    have := abs_L_le (b := fun _ => (1:ℝ)) (Bb := 1) ha hm0 hm (fun k _ => by simp) j θ
    have h0 := L_zero_nonneg (e := e) ha θ
    calc |S j θ| ≤ m ^ j * 1 * L a e 1 0 θ := this
      _ ≤ m ^ j * (1 + S 0 θ) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left (by simp [hS]) (pow_nonneg hm0 _)
  let W := fun θ => 1 + S 0 θ
  have dW : ∀ θ, HasDerivAt W (S 1 θ) θ := fun θ => (dS 0 θ).const_add 1
  let g := fun θ => F (W θ)
  let g1 := fun θ => F1 (W θ) * S 1 θ
  let g2 := fun θ => F2 (W θ) * S 1 θ ^ 2 + F1 (W θ) * S 2 θ
  let g3 := fun θ => F3 (W θ) * S 1 θ ^ 3 + 3 * (F2 (W θ) * S 1 θ * S 2 θ) + F1 (W θ) * S 3 θ
  have h0 : ∀ θ, HasDerivAt g (g1 θ) θ := fun θ => by
    have := (hF.d0 (W θ) (hWpos θ)).comp θ (dW θ)
    exact this.congr_deriv (by simp only [g1])
  have h1 : ∀ θ, HasDerivAt g1 (g2 θ) θ := fun θ => by
    have := ((hF.d1 (W θ) (hWpos θ)).comp θ (dW θ)).fun_mul (dS 1 θ)
    exact this.congr_deriv (by simp only [g2, Function.comp_apply, Nat.reduceAdd]; ring)
  have h2 : ∀ θ, HasDerivAt g2 (g3 θ) θ := fun θ => by
    have := (((hF.d2 (W θ) (hWpos θ)).comp θ (dW θ)).fun_mul ((dS 1 θ).fun_pow 2)).fun_add
      (((hF.d1 (W θ) (hWpos θ)).comp θ (dW θ)).fun_mul (dS 2 θ))
    exact this.congr_deriv (by simp only [g3, Function.comp_apply, Nat.reduceAdd]; ring)
  have hK : ∀ θ, |g3 θ| ≤ 5 * C * m ^ 3 := by
    intro θ
    have w1 := hW θ
    have b1 := hF.b1 (W θ) w1
    have b2 := hF.b2 (W θ) w1
    have b3 := hF.b3 (W θ) w1
    have s1 := bS 1 θ
    have s2 := bS 2 θ
    have s3 := bS 3 θ
    set w := W θ with hw
    have hw0 : 0 ≤ w := by linarith
    have e1 : |F3 w * S 1 θ ^ 3| ≤ C * m ^ 3 := by
      rw [abs_mul, abs_pow]
      calc |F3 w| * |S 1 θ| ^ 3 ≤ |F3 w| * (m ^ 1 * w) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) s1 3) (abs_nonneg _)
        _ = (|F3 w| * w ^ 3) * m ^ 3 := by ring
        _ ≤ C * m ^ 3 := mul_le_mul_of_nonneg_right b3 (pow_nonneg hm0 _)
    have e2 : |F2 w * S 1 θ * S 2 θ| ≤ C * m ^ 3 := by
      rw [abs_mul, abs_mul]
      have hw2 : w ^ 2 ≤ w ^ 3 := pow_le_pow_right₀ w1 (by norm_num)
      calc |F2 w| * |S 1 θ| * |S 2 θ| ≤ |F2 w| * (m ^ 1 * w) * (m ^ 2 * w) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left s1 (abs_nonneg _)) s2 (abs_nonneg _)
            exact mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg hm0 _) hw0)
        _ = (|F2 w| * w ^ 2) * m ^ 3 := by ring
        _ ≤ (|F2 w| * w ^ 3) * m ^ 3 := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hm0 _)
            exact mul_le_mul_of_nonneg_left hw2 (abs_nonneg _)
        _ ≤ C * m ^ 3 := mul_le_mul_of_nonneg_right b2 (pow_nonneg hm0 _)
    have e3 : |F1 w * S 3 θ| ≤ C * m ^ 3 := by
      rw [abs_mul]
      have hw2 : w ≤ w ^ 2 := by nlinarith
      calc |F1 w| * |S 3 θ| ≤ |F1 w| * (m ^ 3 * w) := mul_le_mul_of_nonneg_left s3 (abs_nonneg _)
        _ = (|F1 w| * w) * m ^ 3 := by ring
        _ ≤ (|F1 w| * w ^ 2) * m ^ 3 := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hm0 _)
            exact mul_le_mul_of_nonneg_left hw2 (abs_nonneg _)
        _ ≤ C * m ^ 3 := mul_le_mul_of_nonneg_right b1 (pow_nonneg hm0 _)
    calc |g3 θ| ≤ |F3 w * S 1 θ ^ 3| + 3 * |F2 w * S 1 θ * S 2 θ| + |F1 w * S 3 θ| := by
          simp only [g3, ← hw]
          refine (abs_add_le _ _).trans ?_
          refine add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) le_rfl
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      _ ≤ C * m ^ 3 + 3 * (C * m ^ 3) + C * m ^ 3 := by gcongr
      _ = 5 * C * m ^ 3 := by ring
  have T := taylor3_abs h0 h1 h2 hK
  have eS0 : ∀ θ, S 0 θ = ∑ k, a k * Real.exp (θ * e k) := fun θ => by simp [hS, L]
  have eS1 : S 1 0 = ∑ k, a k * e k := by simp [hS, L]
  have eS2 : S 2 0 = ∑ k, a k * e k ^ 2 := by simp [hS, L]
  simp only [g, g1, g2, W, eS0, eS1, eS2, one_mul, zero_mul, Real.exp_zero, mul_one] at T
  exact T

/- **Drift-integrand Lipschitz bound.** -/
theorem drift_lip {F F1 F2 F3 : ℝ → ℝ} {C : ℝ} (hF : GoodF F F1 F2 F3 C) {n : ℕ}
    {a e b : Fin n → ℝ} {m Cb : ℝ} (ha : ∀ k, 0 ≤ a k) (hm0 : 0 ≤ m) (hCb : 0 ≤ Cb)
    (hm : ∀ k, a k ≠ 0 → |e k| ≤ m) (hb : ∀ k, |b k| ≤ Cb * (1 + ∑ k, a k)) :
    |F1 (1 + ∑ k, a k * Real.exp (e k)) * (∑ k, a k * Real.exp (e k) * b k) -
        F1 (1 + ∑ k, a k) * (∑ k, a k * b k)| ≤ 2 * C * Cb * m * Real.exp m := by
  set V0 := 1 + ∑ k, a k with hV0
  set S : ℕ → ℝ → ℝ := fun j θ => L a e 1 j θ with hS
  set T : ℕ → ℝ → ℝ := fun j θ => L a e b j θ with hT
  have hW : ∀ θ, 1 ≤ 1 + S 0 θ := fun θ => by simp only [hS]; linarith [L_zero_nonneg (e := e) ha θ]
  have hWpos : ∀ θ, 0 < 1 + S 0 θ := fun θ => lt_of_lt_of_le one_pos (hW θ)
  have dS : ∀ j θ, HasDerivAt (S j) (S (j + 1) θ) θ := fun j θ => hasDerivAt_L a e 1 j θ
  have dT : ∀ j θ, HasDerivAt (T j) (T (j + 1) θ) θ := fun j θ => hasDerivAt_L a e b j θ
  have hC := hF.C_nonneg
  have bS : ∀ θ, |S 1 θ| ≤ m * (1 + S 0 θ) := by
    intro θ
    have := abs_L_le (b := fun _ => (1:ℝ)) (Bb := 1) ha hm0 hm (fun k _ => by simp) 1 θ
    have h0 := L_zero_nonneg (e := e) ha θ
    calc |S 1 θ| ≤ m ^ 1 * 1 * L a e 1 0 θ := this
      _ ≤ m * (1 + S 0 θ) := by
        rw [mul_one, pow_one]; exact mul_le_mul_of_nonneg_left (by simp [hS]) hm0
  have bT : ∀ j θ, |T j θ| ≤ m ^ j * (Cb * V0) * (1 + S 0 θ) := by
    intro j θ
    have := abs_L_le (b := b) (Bb := Cb * V0) ha hm0 hm (fun k _ => hb k) j θ
    have h0 := L_zero_nonneg (e := e) ha θ
    have hV0n : 0 ≤ Cb * V0 := mul_nonneg hCb (by
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ha k; simp only [hV0]; linarith)
    calc |T j θ| ≤ m ^ j * (Cb * V0) * L a e 1 0 θ := this
      _ ≤ m ^ j * (Cb * V0) * (1 + S 0 θ) := by
        apply mul_le_mul_of_nonneg_left (by simp [hS]) (mul_nonneg (pow_nonneg hm0 _) hV0n)
  have hV0W : ∀ θ ∈ Icc (0:ℝ) 1, V0 ≤ Real.exp m * (1 + S 0 θ) := by
    intro θ hθ
    have hsum : ∑ k, a k ≤ Real.exp m * S 0 θ := by
      simp only [hS, L, pow_zero, mul_one, Finset.mul_sum, Pi.one_apply]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : a k = 0
      · simp [hk]
      have h1 : |θ * e k| ≤ m := by
        rw [abs_mul, abs_of_nonneg hθ.1]
        calc θ * |e k| ≤ 1 * |e k| := mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)
          _ ≤ m := by rw [one_mul]; exact hm k hk
      have h2 : 1 ≤ Real.exp m * Real.exp (θ * e k) := by
        rw [← Real.exp_add]; apply Real.one_le_exp; linarith [neg_abs_le (θ * e k)]
      nlinarith [ha k]
    have : 1 ≤ Real.exp m := Real.one_le_exp hm0
    simp only [hV0]
    nlinarith
  let W := fun θ => 1 + S 0 θ
  have dW : ∀ θ, HasDerivAt W (S 1 θ) θ := fun θ => (dS 0 θ).const_add 1
  let φ := fun θ => F1 (W θ) * T 0 θ
  let φ' := fun θ => F2 (W θ) * S 1 θ * T 0 θ + F1 (W θ) * T 1 θ
  have hφ : ∀ θ, HasDerivAt φ (φ' θ) θ := fun θ => by
    have := ((hF.d1 (W θ) (hWpos θ)).comp θ (dW θ)).fun_mul (dT 0 θ)
    exact this.congr_deriv (by simp only [φ', Function.comp_apply, Nat.reduceAdd])
  have hφ' : ∀ θ ∈ Icc (0:ℝ) 1, ‖φ' θ‖ ≤ 2 * C * Cb * m * Real.exp m := by
    intro θ hθ
    have w1 := hW θ
    set w := W θ with hw
    have b1 := hF.b1 w w1
    have b2 := hF.b2 w w1
    have s1 := bS θ
    have t0 := bT 0 θ
    have t1 := bT 1 θ
    have hv := hV0W θ hθ
    simp only [pow_zero, one_mul, pow_one] at t0 t1
    have hw0 : 0 ≤ w := by linarith
    have hem : 0 ≤ Real.exp m := (Real.exp_pos m).le
    have hV0' : Cb * V0 ≤ Cb * (Real.exp m * w) := mul_le_mul_of_nonneg_left hv hCb
    rw [Real.norm_eq_abs]
    have e1 : |F2 w * S 1 θ * T 0 θ| ≤ C * Cb * m * Real.exp m := by
      rw [abs_mul, abs_mul]
      calc |F2 w| * |S 1 θ| * |T 0 θ| ≤ |F2 w| * (m * w) * (Cb * (Real.exp m * w) * w) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left s1 (abs_nonneg _)) _ (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) (mul_nonneg hm0 hw0))
            exact t0.trans (mul_le_mul_of_nonneg_right hV0' hw0)
        _ = (|F2 w| * w ^ 3) * (Cb * m * Real.exp m) := by ring
        _ ≤ C * (Cb * m * Real.exp m) :=
            mul_le_mul_of_nonneg_right b2 (mul_nonneg (mul_nonneg hCb hm0) hem)
        _ = C * Cb * m * Real.exp m := by ring
    have e2 : |F1 w * T 1 θ| ≤ C * Cb * m * Real.exp m := by
      rw [abs_mul]
      calc |F1 w| * |T 1 θ| ≤ |F1 w| * (m * (Cb * (Real.exp m * w)) * w) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact t1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hV0' hm0) hw0)
        _ = (|F1 w| * w ^ 2) * (Cb * m * Real.exp m) := by ring
        _ ≤ C * (Cb * m * Real.exp m) :=
            mul_le_mul_of_nonneg_right b1 (mul_nonneg (mul_nonneg hCb hm0) hem)
        _ = C * Cb * m * Real.exp m := by ring
    calc |φ' θ| ≤ |F2 w * S 1 θ * T 0 θ| + |F1 w * T 1 θ| := abs_add_le _ _
      _ ≤ _ := by linarith
  have key := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := φ') (fun θ _ => (hφ θ).hasDerivWithinAt) hφ'
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have eS0 : ∀ θ, S 0 θ = ∑ k, a k * Real.exp (θ * e k) := fun θ => by simp [hS, L]
  have eT0 : ∀ θ, T 0 θ = ∑ k, a k * Real.exp (θ * e k) * b k := fun θ => by simp [hT, L]
  simp only [φ, W, eS0, eT0, one_mul, zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs,
    sub_zero, abs_one] at key
  exact key


/-! ## Part 2: truncated powers -/

lemma chain3_d1 {H1 H2 u0 u1 u2 : ℝ → ℝ} {w : ℝ} (hH : HasDerivAt H1 (H2 (u0 w)) (u0 w))
    (hu0 : HasDerivAt u0 (u1 w) w) (hu1 : HasDerivAt u1 (u2 w) w) :
    HasDerivAt (fun w => H1 (u0 w) * u1 w) (H2 (u0 w) * u1 w ^ 2 + H1 (u0 w) * u2 w) w := by
  have := (hH.comp w hu0).fun_mul hu1
  exact this.congr_deriv (by simp only [Function.comp_apply]; ring)

lemma chain3_d2 {H1 H2 H3 u0 u1 u2 u3 : ℝ → ℝ} {w : ℝ} (hH1 : HasDerivAt H1 (H2 (u0 w)) (u0 w))
    (hH2 : HasDerivAt H2 (H3 (u0 w)) (u0 w))
    (hu0 : HasDerivAt u0 (u1 w) w) (hu1 : HasDerivAt u1 (u2 w) w) (hu2 : HasDerivAt u2 (u3 w) w) :
    HasDerivAt (fun w => H2 (u0 w) * u1 w ^ 2 + H1 (u0 w) * u2 w)
      (H3 (u0 w) * u1 w ^ 3 + 3 * (H2 (u0 w) * u1 w * u2 w) + H1 (u0 w) * u3 w) w := by
  have := ((hH2.comp w hu0).fun_mul (hu1.fun_pow 2)).fun_add ((hH1.comp w hu0).fun_mul hu2)
  exact this.congr_deriv (by simp only [Function.comp_apply, Nat.cast_ofNat]; ring)

def tH0 (M u : ℝ) : ℝ := M * u / (M + u)
def tH1 (M u : ℝ) : ℝ := M ^ 2 / (M + u) ^ 2
def tH2 (M u : ℝ) : ℝ := -2 * M ^ 2 / (M + u) ^ 3
def tH3 (M u : ℝ) : ℝ := 6 * M ^ 2 / (M + u) ^ 4

lemma hasDerivAt_tH0 {M u : ℝ} (h : M + u ≠ 0) : HasDerivAt (tH0 M) (tH1 M u) u := by
  have := ((hasDerivAt_id u).const_mul M).div ((hasDerivAt_id u).const_add M) h
  refine (this.congr_deriv ?_)
  simp only [tH1, id]; field_simp; ring

lemma hasDerivAt_tH1 {M u : ℝ} (h : M + u ≠ 0) : HasDerivAt (tH1 M) (tH2 M u) u := by
  have := (hasDerivAt_const u (M ^ 2)).div (((hasDerivAt_id u).const_add M).fun_pow 2)
    (pow_ne_zero 2 h)
  refine (this.congr_deriv ?_)
  simp only [tH2, id]; field_simp; ring

lemma hasDerivAt_tH2 {M u : ℝ} (h : M + u ≠ 0) : HasDerivAt (tH2 M) (tH3 M u) u := by
  have := (hasDerivAt_const u (-2 * M ^ 2)).div (((hasDerivAt_id u).const_add M).fun_pow 3)
    (pow_ne_zero 3 h)
  refine (this.congr_deriv ?_)
  simp only [tH3, id]; field_simp; ring

def tu1 (p w : ℝ) : ℝ := p * w ^ (p - 1)
def tu2 (p w : ℝ) : ℝ := p * (p - 1) * w ^ (p - 2)
def tu3 (p w : ℝ) : ℝ := p * (p - 1) * (p - 2) * w ^ (p - 3)

lemma hasDerivAt_tu0 {p w : ℝ} (hw : 0 < w) : HasDerivAt (fun w => w ^ p) (tu1 p w) w :=
  Real.hasDerivAt_rpow_const (Or.inl hw.ne')

lemma hasDerivAt_tu1 {p w : ℝ} (hw : 0 < w) : HasDerivAt (tu1 p) (tu2 p w) w := by
  have := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hw.ne')).const_mul p
  refine this.congr_deriv ?_
  simp only [tu2]; rw [show p - 1 - 1 = p - 2 by ring]; ring

lemma hasDerivAt_tu2 {p w : ℝ} (hw : 0 < w) : HasDerivAt (tu2 p) (tu3 p w) w := by
  have := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hw.ne')).const_mul (p * (p - 1))
  refine this.congr_deriv ?_
  simp only [tu3]; rw [show p - 2 - 1 = p - 3 by ring]; ring

def tF (M p w : ℝ) : ℝ := tH0 M (w ^ p)
def tF1 (M p w : ℝ) : ℝ := tH1 M (w ^ p) * tu1 p w
def tF2 (M p w : ℝ) : ℝ := tH2 M (w ^ p) * tu1 p w ^ 2 + tH1 M (w ^ p) * tu2 p w
def tF3 (M p w : ℝ) : ℝ :=
  tH3 M (w ^ p) * tu1 p w ^ 3 + 3 * (tH2 M (w ^ p) * tu1 p w * tu2 p w) + tH1 M (w ^ p) * tu3 p w
def tG (M p w : ℝ) : ℝ := tH1 M (w ^ p) * w ^ p

lemma tu_eqs {p w : ℝ} (hw : 0 < w) :
    tu1 p w = p * w ^ p / w ∧ tu2 p w = p * (p - 1) * w ^ p / w ^ 2 ∧
      tu3 p w = p * (p - 1) * (p - 2) * w ^ p / w ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [tu1]; rw [Real.rpow_sub hw, Real.rpow_one]; ring
  · simp only [tu2]; rw [Real.rpow_sub hw, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    ring
  · simp only [tu3]; rw [Real.rpow_sub hw, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    ring

lemma goodF_trunc {M p : ℝ} (hM : 1 ≤ M) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    GoodF (tF M p) (tF1 M p) (tF2 M p) (tF3 M p) (100 * M ^ 2 + M) := by
  have hM0 : 0 < M := by linarith
  have hne : ∀ w, 0 < w → M + w ^ p ≠ 0 := fun w hw => by
    have := Real.rpow_pos_of_pos hw p; linarith
  -- bounds setup
  have setup : ∀ w, 1 ≤ w → ∃ u r0 r1 r2 : ℝ, u = w ^ p ∧ w ≤ u ∧ 0 < M + u ∧
      r0 = 1 / (M + u) ∧ r1 = u / (M + u) ∧ r2 = w / (M + u) ∧
      0 ≤ r0 ∧ r0 ≤ 1 ∧ 0 ≤ r1 ∧ r1 ≤ 1 ∧ 0 ≤ r2 ∧ r2 ≤ 1 := by
    intro w hw
    have hu : w ≤ w ^ p := by
      have := Real.rpow_le_rpow_of_exponent_le hw hp1; rwa [Real.rpow_one] at this
    have hMu : 0 < M + w ^ p := by linarith
    refine ⟨w ^ p, 1 / (M + w ^ p), w ^ p / (M + w ^ p), w / (M + w ^ p), rfl, hu, hMu, rfl, rfl,
      rfl, by positivity, ?_, by positivity, ?_, by positivity, ?_⟩
    · rw [div_le_one hMu]; linarith
    · rw [div_le_one hMu]; linarith
    · rw [div_le_one hMu]; linarith
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_,
    fun w hw => ?_, fun w hw => ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · unfold tF tH0; fun_prop
  · unfold tF1 tH1 tu1; fun_prop
  · unfold tF2 tH1 tH2 tu1 tu2; fun_prop
  · exact (hasDerivAt_tH0 (hne w hw)).comp w (hasDerivAt_tu0 hw)
  · exact chain3_d1 (u0 := fun w => w ^ p) (hasDerivAt_tH1 (hne w hw)) (hasDerivAt_tu0 hw)
      (hasDerivAt_tu1 hw)
  · exact chain3_d2 (u0 := fun w => w ^ p) (hasDerivAt_tH1 (hne w hw)) (hasDerivAt_tH2 (hne w hw))
      (hasDerivAt_tu0 hw) (hasDerivAt_tu1 hw) (hasDerivAt_tu2 hw)
  · obtain ⟨u, r0, r1, r2, hu, hwu, hMu, hr0, hr1, hr2, h0, h0', h1, h1', h2, h2'⟩ := setup w hw
    have : tF M p w = M * r1 := by simp only [tF, tH0, ← hu, hr1]; ring
    rw [this, abs_of_nonneg (by positivity)]
    nlinarith
  · obtain ⟨u, r0, r1, r2, hu, hwu, hMu, hr0, hr1, hr2, h0, h0', h1, h1', h2, h2'⟩ := setup w hw
    have hw0 : 0 < w := by linarith
    have : tF1 M p w * w ^ 2 = M ^ 2 * p * r1 * r2 := by
      simp only [tF1, tH1, (tu_eqs hw0).1, ← hu, hr1, hr2]; field_simp
    have h' : |tF1 M p w| * w ^ 2 = |tF1 M p w * w ^ 2| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ w ^ 2)]
    rw [h', this, abs_of_nonneg (by positivity)]
    have : r1 * r2 ≤ 1 := mul_le_one_aux h1' h2 h2'
    have : M ^ 2 * p * (r1 * r2) ≤ M ^ 2 * 2 * 1 := by gcongr
    nlinarith
  · obtain ⟨u, r0, r1, r2, hu, hwu, hMu, hr0, hr1, hr2, h0, h0', h1, h1', h2, h2'⟩ := setup w hw
    have hw0 : 0 < w := by linarith
    have : tF2 M p w * w ^ 3 = M ^ 2 * (-2 * p ^ 2 * (r1 ^ 2 * r2) + p * (p - 1) * (r1 * r2)) := by
      simp only [tF2, tH1, tH2, (tu_eqs hw0).1, (tu_eqs hw0).2.1, ← hu, hr1, hr2]; field_simp
    have h' : |tF2 M p w| * w ^ 3 = |tF2 M p w * w ^ 3| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ w ^ 3)]
    rw [h', this]
    have q2 : 0 ≤ r1 ^ 2 * r2 ∧ r1 ^ 2 * r2 ≤ 1 :=
      ⟨by positivity, mul_le_one_aux (pow_le_one₀ h1 h1') h2 h2'⟩
    have q1 : 0 ≤ r1 * r2 ∧ r1 * r2 ≤ 1 := ⟨by positivity, mul_le_one_aux h1' h2 h2'⟩
    have e1 : 0 ≤ p ^ 2 * (r1 ^ 2 * r2) ∧ p ^ 2 * (r1 ^ 2 * r2) ≤ 4 := by
      constructor
      · positivity
      · have : p ^ 2 ≤ 4 := by nlinarith
        nlinarith
    have e2 : 0 ≤ p * (p - 1) * (r1 * r2) ∧ p * (p - 1) * (r1 * r2) ≤ 2 := by
      constructor
      · have : 0 ≤ p * (p - 1) := by nlinarith
        positivity
      · have : p * (p - 1) ≤ 2 := by nlinarith
        have : 0 ≤ p * (p - 1) := by nlinarith
        nlinarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ M ^ 2)]
    have hin : |-2 * p ^ 2 * (r1 ^ 2 * r2) + p * (p - 1) * (r1 * r2)| ≤ 10 := by
      rw [abs_le]; constructor <;> nlinarith
    calc M ^ 2 * |-2 * p ^ 2 * (r1 ^ 2 * r2) + p * (p - 1) * (r1 * r2)| ≤ M ^ 2 * 10 :=
          mul_le_mul_of_nonneg_left hin (sq_nonneg M)
      _ ≤ 100 * M ^ 2 + M := by linarith [sq_nonneg M]
  · obtain ⟨u, r0, r1, r2, hu, hwu, hMu, hr0, hr1, hr2, h0, h0', h1, h1', h2, h2'⟩ := setup w hw
    have hw0 : 0 < w := by linarith
    have : tF3 M p w * w ^ 3 = M ^ 2 * (6 * p ^ 3 * (r1 ^ 3 * r0) -
        6 * p ^ 2 * (p - 1) * (r1 ^ 2 * r0) + p * (p - 1) * (p - 2) * (r1 * r0)) := by
      simp only [tF3, tH1, tH2, tH3, (tu_eqs hw0).1, (tu_eqs hw0).2.1, (tu_eqs hw0).2.2, ← hu,
        hr1, hr0]
      field_simp; ring
    have h' : |tF3 M p w| * w ^ 3 = |tF3 M p w * w ^ 3| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ w ^ 3)]
    rw [h', this]
    have q3 : 0 ≤ r1 ^ 3 * r0 ∧ r1 ^ 3 * r0 ≤ 1 :=
      ⟨by positivity, mul_le_one_aux (pow_le_one₀ h1 h1') h0 h0'⟩
    have q2 : 0 ≤ r1 ^ 2 * r0 ∧ r1 ^ 2 * r0 ≤ 1 :=
      ⟨by positivity, mul_le_one_aux (pow_le_one₀ h1 h1') h0 h0'⟩
    have q1 : 0 ≤ r1 * r0 ∧ r1 * r0 ≤ 1 := ⟨by positivity, mul_le_one_aux h1' h0 h0'⟩
    have hp3 : p ^ 3 ≤ 8 := by
      have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ p) hp2 3; norm_num at this; linarith
    have e3 : 0 ≤ p ^ 3 * (r1 ^ 3 * r0) ∧ p ^ 3 * (r1 ^ 3 * r0) ≤ 8 :=
      ⟨by positivity, by
        calc p ^ 3 * (r1 ^ 3 * r0) ≤ 8 * 1 := mul_le_mul hp3 q3.2 q3.1 (by norm_num)
          _ = 8 := by norm_num⟩
    have hpp : p ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ p) hp2 2; norm_num at this; linarith
    have hp2' : 0 ≤ p ^ 2 * (p - 1) ∧ p ^ 2 * (p - 1) ≤ 4 :=
      ⟨mul_nonneg (sq_nonneg p) (by linarith), by
        calc p ^ 2 * (p - 1) ≤ 4 * 1 := mul_le_mul hpp (by linarith) (by linarith) (by norm_num)
          _ = 4 := by norm_num⟩
    have e2 : 0 ≤ p ^ 2 * (p - 1) * (r1 ^ 2 * r0) ∧ p ^ 2 * (p - 1) * (r1 ^ 2 * r0) ≤ 4 :=
      ⟨mul_nonneg hp2'.1 q2.1, by
        calc p ^ 2 * (p - 1) * (r1 ^ 2 * r0) ≤ 4 * 1 := mul_le_mul hp2'.2 q2.2 q2.1 (by norm_num)
          _ = 4 := by norm_num⟩
    have hp1' : |p * (p - 1) * (p - 2)| ≤ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ p),
        abs_of_nonneg (by linarith : (0:ℝ) ≤ p - 1), abs_of_nonpos (by linarith : p - 2 ≤ 0)]
      calc p * (p - 1) * -(p - 2) ≤ 2 * 1 * 1 := by
            apply mul_le_mul (mul_le_mul hp2 (by linarith) (by linarith) (by norm_num))
              (by linarith) (by linarith) (by norm_num)
        _ = 2 := by norm_num
    have e1 : |p * (p - 1) * (p - 2) * (r1 * r0)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg q1.1]
      calc |p * (p - 1) * (p - 2)| * (r1 * r0) ≤ 2 * 1 :=
            mul_le_mul hp1' q1.2 q1.1 (by norm_num)
        _ = 2 := by ring
    rw [abs_le] at e1
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ M ^ 2)]
    have hin : |6 * p ^ 3 * (r1 ^ 3 * r0) - 6 * p ^ 2 * (p - 1) * (r1 ^ 2 * r0) +
        p * (p - 1) * (p - 2) * (r1 * r0)| ≤ 100 := by
      rw [abs_le]; constructor <;> linarith [e3.1, e3.2, e2.1, e2.2, e1.1, e1.2]
    calc M ^ 2 * |6 * p ^ 3 * (r1 ^ 3 * r0) - 6 * p ^ 2 * (p - 1) * (r1 ^ 2 * r0) +
        p * (p - 1) * (p - 2) * (r1 * r0)| ≤ M ^ 2 * 100 :=
          mul_le_mul_of_nonneg_left hin (sq_nonneg M)
      _ ≤ 100 * M ^ 2 + M := by linarith [sq_nonneg M]

lemma tF1_nonneg {M p w : ℝ} (hM : 0 < M) (hp : 0 ≤ p) (hw : 0 < w) : 0 ≤ tF1 M p w := by
  simp only [tF1, tH1, tu1]; positivity

/- **Generator bound for the truncated power.** -/
lemma gen_bound {M p A γ σb w D Q : ℝ} (hM : 1 ≤ M) (hp1 : 1 ≤ p)
    (hA : 0 < A) (hγ : 0 < γ) (hσ : (p - 1) * σb ≤ γ) (hw : 1 ≤ w)
    (hD : D ≤ A - γ * w) (hQ0 : 0 ≤ Q) (hQ : Q ≤ σb * w ^ 2) :
    tF1 M p w * D + tF2 M p w / 2 * Q ≤
      p * A * (max 1 (4 * A / γ)) ^ p - p * γ / 4 * tG M p w := by
  have hw0 : 0 < w := by linarith
  have hM0 : 0 < M := by linarith
  set u := w ^ p with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hw0 p
  have hMu : 0 < M + u := by linarith
  obtain ⟨e1, e2, -⟩ := tu_eqs (p := p) hw0
  have hH1 : 0 ≤ tH1 M u := by simp only [tH1]; positivity
  have hH2 : tH2 M u ≤ 0 := by
    simp only [tH2]; apply div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have hF1 : tF1 M p w = tH1 M u * (p * u / w) := by simp only [tF1, e1, ← hu]
  have hF2 : tF2 M p w = tH2 M u * (p * u / w) ^ 2 + tH1 M u * (p * (p - 1) * u / w ^ 2) := by
    simp only [tF2, e1, e2, ← hu]
  have hG : tG M p w = tH1 M u * u := by simp only [tG, ← hu]
  have t1 : tF1 M p w * D ≤ tH1 M u * p * u * (A / w - γ) := by
    rw [hF1]
    have h0 : 0 ≤ tH1 M u * (p * u / w) := by positivity
    calc tH1 M u * (p * u / w) * D ≤ tH1 M u * (p * u / w) * (A - γ * w) :=
          mul_le_mul_of_nonneg_left hD h0
      _ = tH1 M u * p * u * (A / w - γ) := by field_simp
  have t2 : tF2 M p w / 2 * Q ≤ tH1 M u * p * u * ((p - 1) * σb / 2) := by
    rw [hF2]
    have a1 : tH2 M u * (p * u / w) ^ 2 * Q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hH2 (sq_nonneg _)) hQ0
    have hc : 0 ≤ tH1 M u * (p * (p - 1) * u / w ^ 2) := by
      have : 0 ≤ p * (p - 1) := by nlinarith
      positivity
    have a2 : tH1 M u * (p * (p - 1) * u / w ^ 2) * Q ≤
        tH1 M u * (p * (p - 1) * u / w ^ 2) * (σb * w ^ 2) := mul_le_mul_of_nonneg_left hQ hc
    have a3 : tH1 M u * (p * (p - 1) * u / w ^ 2) * (σb * w ^ 2) =
        tH1 M u * p * u * ((p - 1) * σb) := by field_simp
    have : (tH2 M u * (p * u / w) ^ 2 + tH1 M u * (p * (p - 1) * u / w ^ 2)) / 2 * Q =
        (tH2 M u * (p * u / w) ^ 2 * Q + tH1 M u * (p * (p - 1) * u / w ^ 2) * Q) / 2 := by ring
    rw [this]
    have : tH1 M u * p * u * ((p - 1) * σb / 2) = (tH1 M u * p * u * ((p - 1) * σb)) / 2 := by
      ring
    rw [this]
    linarith
  have hK : 0 ≤ tH1 M u * p * u := by positivity
  have t3 : tH1 M u * p * u * (A / w - γ) + tH1 M u * p * u * ((p - 1) * σb / 2) ≤
      tH1 M u * p * u * (A / w - γ / 4) - p * γ / 4 * (tH1 M u * u) := by
    have : tH1 M u * p * u * ((p - 1) * σb / 2) ≤ tH1 M u * p * u * (γ / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    nlinarith
  have hGu : tH1 M u * u ≤ u := by
    simp only [tH1]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : M ^ 2 ≤ (M + u) ^ 2 := by nlinarith
    nlinarith
  have t4 : tH1 M u * p * u * (A / w - γ / 4) ≤ p * A * (max 1 (4 * A / γ)) ^ p := by
    by_cases hc : A / w ≤ γ / 4
    · have : tH1 M u * p * u * (A / w - γ / 4) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hK (by linarith)
      have : 0 ≤ p * A * (max 1 (4 * A / γ)) ^ p := by
        have : 0 < max 1 (4 * A / γ) := lt_of_lt_of_le one_pos (le_max_left _ _)
        positivity
      linarith
    · push Not at hc
      have hwl : w ≤ 4 * A / γ := by
        rw [le_div_iff₀ hγ]
        rw [lt_div_iff₀ hw0] at hc
        linarith
      have hup : u ≤ (max 1 (4 * A / γ)) ^ p :=
        Real.rpow_le_rpow hw0.le (hwl.trans (le_max_right _ _)) (by linarith)
      have hAw : A / w ≤ A := div_le_self hA.le hw
      calc tH1 M u * p * u * (A / w - γ / 4) ≤ tH1 M u * p * u * A :=
            mul_le_mul_of_nonneg_left (by linarith) hK
        _ = p * A * (tH1 M u * u) := by ring
        _ ≤ p * A * u := mul_le_mul_of_nonneg_left hGu (by positivity)
        _ ≤ p * A * (max 1 (4 * A / γ)) ^ p := mul_le_mul_of_nonneg_left hup (by positivity)
  rw [hG]
  linarith


/-! ## Part 3: Brownian increments -/

section Brownian

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin n → ℝ≥0 → Ω → ℝ}

/- Brownian increments over `[u, v]`. -/
def dB (B : Fin n → ℝ≥0 → Ω → ℝ) (u v : ℝ≥0) (ω : Ω) : Fin n → ℝ :=
  fun l => B l v ω - B l u ω

omit [IsProbabilityMeasure P] in
lemma aemeasurable_dB (hB : ∀ k, IsBrownianReal (B k) P) (u v : ℝ≥0) :
    AEMeasurable (dB B u v) P :=
  AEMeasurable.of_eval fun l => ((hB l).aemeasurable v).sub ((hB l).aemeasurable u)

lemma map_dB (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) {u v : ℝ≥0} (huv : u ≤ v) :
    P.map (dB B u v) = Measure.pi (fun _ : Fin n => gaussianReal 0 (v - u)) := by
  have hind : iIndepFun (fun l ω => B l v ω - B l u ω) P :=
    hBindep.comp (fun _ (path : ℝ≥0 → ℝ) => path v - path u) (fun _ => by fun_prop)
  have hm : ∀ l, AEMeasurable (fun ω => B l v ω - B l u ω) P :=
    fun l => ((hB l).aemeasurable v).sub ((hB l).aemeasurable u)
  rw [show dB B u v = fun ω l => B l v ω - B l u ω from rfl,
    (iIndepFun_iff_map_fun_eq_pi_map hm).1 hind]
  congr 1
  funext l
  have := ((hB l).hasLaw_sub v u).map_eq
  have hd : nndist v.1 u.1 = v - u := by
    rw [← NNReal.coe_inj]; simp [Real.dist_eq, abs_of_nonneg, huv]
  rw [hd] at this
  exact this

lemma integral_exp_mul_gaussianReal' (h : ℝ≥0) (t : ℝ) :
    ∫ y, Real.exp (t * y) ∂gaussianReal 0 h = Real.exp (h * t ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := h)) t
  simpa [mgf] using this

lemma integrable_exp_abs_gaussianReal (h : ℝ≥0) {t : ℝ} :
    Integrable (fun y => Real.exp (t * |y|)) (gaussianReal 0 h) := by
  refine Integrable.mono' ((integrable_exp_mul_gaussianReal (μ := 0) (v := h) t).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := h) (-t))) (by fun_prop) ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; simp only [Pi.add_apply]; linarith [Real.exp_pos (-t * y)]
  · rw [abs_of_nonpos hy]; simp only [Pi.add_apply]
    have : t * -y = -t * y := by ring
    rw [this]; linarith [Real.exp_pos (t * y)]

lemma integral_exp_abs_gaussianReal_le (h : ℝ≥0) {t : ℝ} :
    ∫ y, Real.exp (t * |y|) ∂gaussianReal 0 h ≤ 2 * Real.exp (h * t ^ 2 / 2) := by
  have h1 := integral_exp_mul_gaussianReal' h t
  have h2 := integral_exp_mul_gaussianReal' h (-t)
  rw [neg_sq] at h2
  have hle : ∫ y, Real.exp (t * |y|) ∂gaussianReal 0 h ≤
      ∫ y, (Real.exp (t * y) + Real.exp (-t * y)) ∂gaussianReal 0 h := by
    apply integral_mono (integrable_exp_abs_gaussianReal h)
      ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t)))
    intro y
    change Real.exp (t * |y|) ≤ Real.exp (t * y) + Real.exp (-t * y)
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-t * y)]
    · rw [abs_of_nonpos hy]
      have : t * -y = -t * y := by ring
      rw [this]; linarith [Real.exp_pos (t * y)]
  rw [integral_add (integrable_exp_mul_gaussianReal t) (integrable_exp_mul_gaussianReal (-t)),
    h1, h2] at hle
  linarith

/- Exponential moment of a weighted `ℓ¹` norm under the product Gaussian. -/
lemma pi_exp_abs_le (h : ℝ≥0) (lam : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ => Real.exp (∑ l, lam l * |y l|))
        (Measure.pi fun _ => gaussianReal 0 h) ∧
      ∫ y, Real.exp (∑ l, lam l * |y l|) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 h) ≤
        ∏ l, (2 * Real.exp (h * lam l ^ 2 / 2)) := by
  have he : (fun y : Fin n → ℝ => Real.exp (∑ l, lam l * |y l|)) =
      fun y => ∏ l, Real.exp (lam l * |y l|) := by
    funext y; rw [Real.exp_sum]
  rw [he]
  refine ⟨Integrable.fintype_prod (f := fun l y => Real.exp (lam l * |y|))
    (fun l => integrable_exp_abs_gaussianReal h), ?_⟩
  rw [integral_fintype_prod_eq_prod (f := fun l y => Real.exp (lam l * |y|))]
  apply Finset.prod_le_prod₀ (fun l _ => integral_nonneg fun y => (Real.exp_pos _).le)
  intro l _
  exact integral_exp_abs_gaussianReal_le h


/- `ℓ¹` norm. -/
def nrm {n : ℕ} (e : Fin n → ℝ) : ℝ := ∑ k, |e k|

lemma nrm_nonneg {n : ℕ} (e : Fin n → ℝ) : 0 ≤ nrm e :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma continuous_nrm {n : ℕ} : Continuous (nrm : (Fin n → ℝ) → ℝ) := by
  unfold nrm; fun_prop

/- Species noise increments `ΔE_k = ∑ l, Γ l k ΔB_l`. -/
def dE (Γ : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ l, Γ l k * y l

def gw (Γ : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) : ℝ := ∑ k, |Γ l k|

lemma gw_nonneg (Γ : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) : 0 ≤ gw Γ l :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma nrm_dE_le (Γ : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    nrm (dE Γ y) ≤ ∑ l, gw Γ l * |y l| := by
  unfold nrm dE gw
  calc ∑ k, |∑ l, Γ l k * y l| ≤ ∑ k, ∑ l, |Γ l k| * |y l| :=
        Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
    _ = ∑ l, (∑ k, |Γ l k|) * |y l| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]

def K3 (Γ : Matrix (Fin n) (Fin n) ℝ) : ℝ := 6 * ∏ l, (2 * Real.exp (gw Γ l ^ 2 / 2))
def K1 (Γ : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∏ l, (2 * Real.exp (2 * gw Γ l ^ 2))

lemma pi_moment3 (Γ : Matrix (Fin n) (Fin n) ℝ) {h : ℝ≥0} (hh : 0 < h) :
    Integrable (fun y : Fin n → ℝ => nrm (dE Γ y) ^ 3) (Measure.pi fun _ => gaussianReal 0 h) ∧
    ∫ y, nrm (dE Γ y) ^ 3 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 h) ≤
      K3 Γ * (Real.sqrt h) ^ 3 := by
  set sh := Real.sqrt h with hsh
  have hs : 0 < sh := Real.sqrt_pos.2 (by exact_mod_cast hh)
  have hs2 : sh ^ 2 = h := Real.sq_sqrt (by positivity)
  obtain ⟨hI, hle⟩ := pi_exp_abs_le (n := n) h (fun l => gw Γ l / sh)
  have pt : ∀ y : Fin n → ℝ, nrm (dE Γ y) ^ 3 ≤
      (6 * sh ^ 3) * Real.exp (∑ l, gw Γ l / sh * |y l|) := by
    intro y
    set z := ∑ l, gw Γ l * |y l|
    have hz0 : 0 ≤ nrm (dE Γ y) := nrm_nonneg _
    have hz : nrm (dE Γ y) ≤ z := nrm_dE_le Γ y
    have hzz : 0 ≤ z / sh := div_nonneg (hz0.trans hz) hs.le
    have e1 := Real.pow_div_factorial_le_exp (z / sh) hzz 3
    have hsum : ∑ l, gw Γ l / sh * |y l| = z / sh := by
      simp only [z, Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]
    have : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [this] at e1
    calc nrm (dE Γ y) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hz0 hz 3
      _ = 6 * sh ^ 3 * ((z / sh) ^ 3 / 6) := by field_simp
      _ ≤ 6 * sh ^ 3 * Real.exp (z / sh) := mul_le_mul_of_nonneg_left e1 (by positivity)
  have hmeas : AEStronglyMeasurable (fun y : Fin n → ℝ => nrm (dE Γ y) ^ 3)
      (Measure.pi fun _ => gaussianReal 0 h) := by
    apply Continuous.aestronglyMeasurable
    exact (continuous_nrm.comp (by unfold dE; fun_prop)).pow 3
  have hI3 : Integrable (fun y : Fin n → ℝ => nrm (dE Γ y) ^ 3)
      (Measure.pi fun _ => gaussianReal 0 h) := by
    refine (hI.const_mul (6 * sh ^ 3)).mono' hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (nrm_nonneg _) 3)]
    exact pt y
  refine ⟨hI3, ?_⟩
  calc ∫ y, nrm (dE Γ y) ^ 3 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 h)
      ≤ ∫ y, (6 * sh ^ 3) * Real.exp (∑ l, gw Γ l / sh * |y l|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 h) :=
        integral_mono hI3 (hI.const_mul _) pt
    _ = (6 * sh ^ 3) * ∫ y, Real.exp (∑ l, gw Γ l / sh * |y l|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 h) := integral_const_mul _ _
    _ ≤ (6 * sh ^ 3) * ∏ l, (2 * Real.exp (h * (gw Γ l / sh) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = K3 Γ * sh ^ 3 := by
        simp only [K3]
        have : ∀ l, (h:ℝ) * (gw Γ l / sh) ^ 2 / 2 = gw Γ l ^ 2 / 2 := fun l => by
          rw [div_pow, ← hs2]; field_simp
        simp only [this]; ring

lemma pi_moment1 (Γ : Matrix (Fin n) (Fin n) ℝ) {h : ℝ≥0} (hh : 0 < h) (hh1 : h ≤ 1) :
    Integrable (fun y : Fin n → ℝ => nrm (dE Γ y) * Real.exp (nrm (dE Γ y)))
        (Measure.pi fun _ => gaussianReal 0 h) ∧
    ∫ y, nrm (dE Γ y) * Real.exp (nrm (dE Γ y)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 h) ≤
      K1 Γ * Real.sqrt h := by
  set sh := Real.sqrt h with hsh
  have hs : 0 < sh := Real.sqrt_pos.2 (by exact_mod_cast hh)
  have hs2 : sh ^ 2 = h := Real.sq_sqrt (by positivity)
  have hs1 : sh ≤ 1 := by
    rw [hsh]; exact Real.sqrt_le_one.mpr (by exact_mod_cast hh1)
  obtain ⟨hI, hle⟩ := pi_exp_abs_le (n := n) h (fun l => 2 * gw Γ l / sh)
  have pt : ∀ y : Fin n → ℝ, nrm (dE Γ y) * Real.exp (nrm (dE Γ y)) ≤
      sh * Real.exp (∑ l, 2 * gw Γ l / sh * |y l|) := by
    intro y
    set z := ∑ l, gw Γ l * |y l|
    have hz0 : 0 ≤ nrm (dE Γ y) := nrm_nonneg _
    have hz : nrm (dE Γ y) ≤ z := nrm_dE_le Γ y
    have hz00 : 0 ≤ z := hz0.trans hz
    have hzz : 0 ≤ z / sh := div_nonneg hz00 hs.le
    have hsum : ∑ l, 2 * gw Γ l / sh * |y l| = 2 * (z / sh) := by
      simp only [z, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]
    have e1 : z / sh ≤ Real.exp (z / sh) := by linarith [Real.add_one_le_exp (z / sh)]
    have e2 : z ≤ z / sh := by rw [le_div_iff₀ hs]; nlinarith
    calc nrm (dE Γ y) * Real.exp (nrm (dE Γ y)) ≤ z * Real.exp z :=
          mul_le_mul hz (Real.exp_le_exp.2 hz) (Real.exp_pos _).le hz00
      _ = sh * (z / sh) * Real.exp z := by field_simp
      _ ≤ sh * Real.exp (z / sh) * Real.exp (z / sh) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left e1 hs.le) (Real.exp_le_exp.2 e2)
            (Real.exp_pos _).le (by positivity)
      _ = sh * Real.exp (2 * (z / sh)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hmeas : AEStronglyMeasurable (fun y : Fin n → ℝ => nrm (dE Γ y) * Real.exp (nrm (dE Γ y)))
      (Measure.pi fun _ => gaussianReal 0 h) := by
    apply Continuous.aestronglyMeasurable
    have : Continuous fun y : Fin n → ℝ => nrm (dE Γ y) := continuous_nrm.comp
        (by unfold dE; fun_prop)
    exact this.mul (Real.continuous_exp.comp this)
  have hI1 : Integrable (fun y : Fin n → ℝ => nrm (dE Γ y) * Real.exp (nrm (dE Γ y)))
      (Measure.pi fun _ => gaussianReal 0 h) := by
    refine (hI.const_mul sh).mono' hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nrm_nonneg _) (Real.exp_pos _).le)]
    exact pt y
  refine ⟨hI1, ?_⟩
  calc _ ≤ ∫ y, sh * Real.exp (∑ l, 2 * gw Γ l / sh * |y l|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 h) := integral_mono hI1 (hI.const_mul _) pt
    _ = sh * ∫ y, Real.exp (∑ l, 2 * gw Γ l / sh * |y l|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 h) := integral_const_mul _ _
    _ ≤ sh * ∏ l, (2 * Real.exp (h * (2 * gw Γ l / sh) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hle hs.le
    _ = K1 Γ * sh := by
        simp only [K1]
        have : ∀ l, (h:ℝ) * (2 * gw Γ l / sh) ^ 2 / 2 = 2 * gw Γ l ^ 2 := fun l => by
          rw [div_pow, ← hs2]; field_simp
        simp only [this]; ring

omit [IsProbabilityMeasure P] in
lemma isGaussianProcess_joint (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) :
    IsGaussianProcess (fun (q : Fin n × ℝ≥0) ω => B q.1 q.2 ω) P := by
  classical
  refine ⟨fun I => ?_⟩
  let J : Finset ℝ≥0 := I.image Prod.snd
  have hZ : HasGaussianLaw (fun ω => fun l : Fin n => J.restrict (fun t => B l t ω)) P := by
    apply iIndepFun.hasGaussianLaw (X := fun l ω => J.restrict (fun t => B l t ω))
    · intro l; exact (hB l).isGaussianProcess.hasGaussianLaw J
    · exact hBindep.comp (fun _ path => J.restrict path) (fun _ => Finset.measurable_restrict J)
  let L0 : (Fin n → J → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun z q => z q.1.1 ⟨q.1.2, Finset.mem_image_of_mem _ q.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have : (fun ω => I.restrict (fun q : Fin n × ℝ≥0 => B q.1 q.2 ω)) =
      (LinearMap.toContinuousLinearMap L0) ∘ (fun ω => fun l => J.restrict (fun t => B l t ω)) := by
    ext ω q; rfl
  rw [this]
  exact hZ.map _

lemma indep_past (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) {u v : ℝ≥0} (huv : u ≤ v) :
    IndepFun (dB B u v) (fun ω (q : Fin n × Set.Iic u) => B q.1 q.2.1 ω) P := by
  classical
  have hG := isGaussianProcess_joint hB hBindep
  have mem2 : ∀ l t, MemLp (B l t) 2 P := fun l t =>
    ((hB l).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun l ω => B l v ω - B l u ω)
    (Y := fun (q : Fin n × Set.Iic u) ω => B q.1 q.2.1 ω)
  · apply hG.of_isGaussianProcess
    rintro (l | ⟨l, d⟩)
    · refine ⟨{(l, v), (l, u)}, LinearMap.toContinuousLinearMap
        { toFun := fun x => x ⟨(l, v), by simp⟩ - x ⟨(l, u), by simp⟩
          map_add' := fun x y => by simp; ring
          map_smul' := fun c x => by simp; ring }, fun ω => ?_⟩
      simp
    · refine ⟨{(l, d.1)}, LinearMap.toContinuousLinearMap
        { toFun := fun x => x ⟨(l, d.1), by simp⟩
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }, fun ω => ?_⟩
      simp
  · intro l; exact ((hB l).aemeasurable v).sub ((hB l).aemeasurable u)
  · intro q; exact (hB q.1).aemeasurable _
  · rintro l ⟨m, d, hd⟩
    simp only
    by_cases hlm : l = m
    · subst hlm
      have hd' : d ≤ u := hd
      rw [covariance_fun_sub_left (mem2 l v) (mem2 l u) (mem2 l d),
        (hB l).covariance_fun_eval, (hB l).covariance_fun_eval, min_eq_right (hd'.trans huv),
        min_eq_right hd', sub_self]
    · have hind : IndepFun (fun ω => B l v ω - B l u ω) (fun ω => B m d ω) P :=
        (hBindep.indepFun hlm).comp (φ := fun path : ℝ≥0 → ℝ => path v - path u)
          (ψ := fun path : ℝ≥0 → ℝ => path d) (by fun_prop) (by fun_prop)
      exact hind.covariance_eq_zero ((mem2 l v).sub (mem2 l u)) (mem2 m d)
end Brownian

/-! ## Part 4: solutions, adaptedness and the pathwise representation -/

open WantedExt.Biology.StochasticFoodChainWanted
open Domains.Biology.Ecology.StochasticFoodChain.FoodChainFlow (noise shiftPath IsSolution)

section Solutions

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]


variable {P : Measure Ω} [IsProbabilityMeasure P] {a : Coefficients n}
  {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → State n → Ω → State n}

omit [IsProbabilityMeasure P] in
lemma ae_good (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X)
    {x : State n} (hx : x ∈ closedOrthant n) :
    ∀ᵐ ω ∂P, (∀ l, Continuous (fun t => B l t ω)) ∧ IsSolution a Γ (noise Γ B ω) x
        (fun t => X t x ω) := by
  have h1 : ∀ᵐ ω ∂P, ∀ l, Continuous (fun t => B l t ω) := ae_all_iff.2 fun l => (hB l).cont
  filter_upwards [h1, hX.2.2 x hx] with ω h1 h2
  exact ⟨h1, h2⟩

omit [MeasurableSpace Ω] in
lemma continuous_noise {ω : Ω} (h : ∀ l, Continuous (fun t => B l t ω)) :
    Continuous (noise Γ B ω) := by
  unfold noise
  exact continuous_pi fun k => by fun_prop

lemma indep_X (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (flow : State n → (ℝ≥0 → Fin n → ℝ) → ℝ≥0 → State n)
    (hmeas : ∀ t : ℝ≥0, ∃ D : Set ℝ≥0, D.Countable ∧ D ⊆ Set.Icc 0 t ∧
      ∃ G : State n × (D → (Fin n → ℝ)) → State n, Measurable G ∧
        ∀ x w, flow x w t = G (x, fun d => w d))
    (hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
      ∀ t, flow x w t = y t)
    {x : State n} (hx : x ∈ closedOrthant n) {u v : ℝ≥0} (huv : u ≤ v) :
    IndepFun (X u x) (dB B u v) P := by
  obtain ⟨D, -, hDsub, G, hGm, hGeq⟩ := hmeas u
  let Ψ : (Fin n × Set.Iic u → ℝ) → State n := fun z =>
    G (x, fun d : D => fun k => ∑ l, Γ l k * z (l, ⟨d.1, (hDsub d.2).2⟩))
  have hΨ : Measurable Ψ := by
    apply hGm.comp
    apply measurable_const.prodMk
    refine Measurable.of_eval fun d => ?_
    refine Measurable.of_eval fun k => ?_
    exact Finset.measurable_sum _ fun l _ => (measurable_pi_apply _).const_mul _
  have hind := ((indep_past hB hBindep huv).symm.comp hΨ measurable_id)
  refine hind.congr ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [ae_good hB hX hx] with ω ⟨hc, hsol⟩
  have e1 := hid (noise Γ B ω) x (fun t => X t x ω) (continuous_noise hc) hx hsol u
  rw [← e1, hGeq]
  rfl

end Solutions

section Pathwise

variable {n : ℕ}

lemma continuous_coordinate (m : ℕ) : Continuous fun ξ : State n => coordinate ξ m := by
  unfold coordinate; split_ifs <;> fun_prop

lemma continuous_logDrift (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Continuous fun ξ : State n => logDrift a Γ ξ k := by
  unfold logDrift
  have h1 := continuous_coordinate (n := n) (k.val + 1)
  have h2 := continuous_coordinate (n := n) (k.val - 1)
  split_ifs <;> fun_prop

/- The integrated log drift along a path. -/
def Adr (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (y : ℝ≥0 → State n) (k : Fin n)
    (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, logDrift a Γ (y s.toNNReal) k

/- Log-coordinate noise recovered from the path, on the positive coordinates. -/
def Et (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (x : State n) (y : ℝ≥0 → State n)
    (t : ℝ≥0) (k : Fin n) : ℝ :=
  if 0 < x k then Real.log (y t k) - Real.log (x k) - Adr a Γ y k t else 0

variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {w : ℝ≥0 → Fin n → ℝ}
  {x : State n} {y : ℝ≥0 → State n}

lemma continuous_drift_path (hy : Continuous y) (k : Fin n) :
    Continuous fun s : ℝ => logDrift a Γ (y s.toNNReal) k :=
  (continuous_logDrift a Γ k).comp (hy.comp continuous_real_toNNReal)

lemma hasDerivAt_Adr (hy : Continuous y) (k : Fin n) (r : ℝ) :
    HasDerivAt (Adr a Γ y k) (logDrift a Γ (y r.toNNReal) k) r := by
  have hc := continuous_drift_path (a := a) (Γ := Γ) hy k
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma sol_rep (hx : x ∈ closedOrthant n) (hsol : IsSolution a Γ w x y) (t : ℝ≥0) (k : Fin n) :
    y t k = x k * Real.exp (Adr a Γ y k t + w t k) := by
  obtain ⟨-, -, h⟩ := hsol
  rcases (hx k).eq_or_lt with h0 | h0
  · rw [(h t k).1 h0.symm, ← h0, zero_mul]
  · obtain ⟨hp, hl⟩ := (h t k).2 h0
    rw [← Real.exp_log hp, hl, ← Real.exp_log h0, ← Real.exp_add, Real.exp_log h0]
    simp only [Adr]; ring_nf

lemma Et_eq (hsol : IsSolution a Γ w x y) (t : ℝ≥0) {k : Fin n} (hk : 0 < x k) :
    Et a Γ x y t k = w t k := by
  obtain ⟨-, -, h⟩ := hsol
  simp only [Et, ite_eq_left hk, Adr, ((h t k).2 hk).2]; ring

lemma sol_nonneg (hx : x ∈ closedOrthant n) (hsol : IsSolution a Γ w x y) (t : ℝ≥0) (k : Fin n) :
    0 ≤ y t k := by
  rw [sol_rep hx hsol t k]; exact mul_nonneg (hx k) (Real.exp_pos _).le

/- **Pathwise step identity.** -/
theorem step_identity {F F1 F2 F3 : ℝ → ℝ} {C : ℝ} (hF : GoodF F F1 F2 F3 C) (c : Fin n → ℝ)
    (hc : ∀ k, 0 ≤ c k) (hx : x ∈ closedOrthant n) (hsol : IsSolution a Γ w x y)
    {u v : ℝ≥0} (huv : u ≤ v) :
    F (1 + ∑ k, c k * y v k) - F (1 + ∑ k, c k * y u k * Real.exp (w v k - w u k)) =
      ∫ r in (u : ℝ)..(v : ℝ),
        F1 (1 + ∑ k, c k * y r.toNNReal k *
            Real.exp (Et a Γ x y v k - Et a Γ x y r.toNNReal k)) *
          ∑ k, c k * y r.toNNReal k * Real.exp (Et a Γ x y v k - Et a Γ x y r.toNNReal k) *
            logDrift a Γ (y r.toNNReal) k := by
  have hy : Continuous y := hsol.1
  let Z : Fin n → ℝ → ℝ := fun k r => x k * Real.exp (Adr a Γ y k r + w v k)
  have dZ : ∀ k r, HasDerivAt (Z k) (Z k r * logDrift a Γ (y r.toNNReal) k) r := by
    intro k r
    have := (((hasDerivAt_Adr (a := a) (Γ := Γ) hy k r).add_const (w v k)).exp).const_mul (x k)
    exact this.congr_deriv (by simp only [Z]; ring)
  have hZ0 : ∀ k r, 0 ≤ Z k r := fun k r => mul_nonneg (hx k) (Real.exp_pos _).le
  let W : ℝ → ℝ := fun r => 1 + ∑ k, c k * Z k r
  have hW : ∀ r, 1 ≤ W r := fun r => by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => mul_nonneg (hc k) (hZ0 k r)
    simp only [W]; linarith
  have dW : ∀ r, HasDerivAt W (∑ k, c k * (Z k r * logDrift a Γ (y r.toNNReal) k)) r := by
    intro r
    exact (HasDerivAt.fun_sum fun k _ => (dZ k r).const_mul (c k)).const_add 1
  let G' : ℝ → ℝ := fun r => F1 (W r) * ∑ k, c k * (Z k r * logDrift a Γ (y r.toNNReal) k)
  have dG : ∀ r, HasDerivAt (fun r => F (W r)) (G' r) r := by
    intro r
    have := (hF.d0 (W r) (by linarith [hW r])).comp r (dW r)
    exact this.congr_deriv (by simp only [G'])
  have hG'c : Continuous G' := by
    rw [continuous_iff_continuousAt]
    intro r
    have hWc : Continuous W := by
      rw [continuous_iff_continuousAt]; exact fun r => (dW r).continuousAt
    have h1 : ContinuousAt (fun r => F1 (W r)) r :=
      ((hF.d1 (W r) (by linarith [hW r])).continuousAt).comp hWc.continuousAt
    have h2 : Continuous fun r => ∑ k, c k * (Z k r * logDrift a Γ (y r.toNNReal) k) := by
      have hZc : ∀ k, Continuous (Z k) := fun k => by
        rw [continuous_iff_continuousAt]; exact fun r => (dZ k r).continuousAt
      have hdc := fun k => continuous_drift_path (a := a) (Γ := Γ) hy k
      fun_prop
    exact h1.mul h2.continuousAt
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dG r)
    (hG'c.intervalIntegrable (u : ℝ) v)
  have eZv : ∀ k, Z k v = y v k := fun k => by
    simp only [Z]; rw [sol_rep hx hsol v k]
  have eZu : ∀ k, Z k u = y u k * Real.exp (w v k - w u k) := fun k => by
    simp only [Z]; rw [sol_rep hx hsol u k, mul_assoc, ← Real.exp_add]; congr 2; ring
  have eZr : ∀ r : ℝ, 0 ≤ r → ∀ k, Z k r =
      y r.toNNReal k * Real.exp (Et a Γ x y v k - Et a Γ x y r.toNNReal k) := by
    intro r hr k
    have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr
    rcases (hx k).eq_or_lt with h0 | h0
    · simp only [Z]; rw [← h0, zero_mul, sol_rep hx hsol, ← h0, zero_mul, zero_mul]
    · simp only [Z]
      rw [sol_rep hx hsol r.toNNReal k, Et_eq hsol v h0, Et_eq hsol _ h0, mul_assoc,
        ← Real.exp_add, hrr]
      congr 2; ring
  have hWv : W v = 1 + ∑ k, c k * y v k := by
    simp only [W]; congr 1; exact Finset.sum_congr rfl fun k _ => by rw [eZv]
  have hWu : W u = 1 + ∑ k, c k * y u k * Real.exp (w v k - w u k) := by
    simp only [W]; congr 1; exact Finset.sum_congr rfl fun k _ => by rw [eZu]; ring
  have eW : ∀ r, W r = 1 + ∑ k, c k * Z k r := fun r => rfl
  rw [← hWv, ← hWu, ← key]
  apply intervalIntegral.integral_congr
  intro r hr
  have hr0 : 0 ≤ r := by
    rw [Set.uIcc_of_le (by exact_mod_cast huv)] at hr; exact (NNReal.coe_nonneg u).trans hr.1
  have s1 : ∑ k, c k * Z k r = ∑ k, c k * y r.toNNReal k *
      Real.exp (Et a Γ x y v k - Et a Γ x y r.toNNReal k) :=
    Finset.sum_congr rfl fun k _ => by rw [eZr r hr0 k]; ring
  have s2 : ∑ k, c k * (Z k r * logDrift a Γ (y r.toNNReal) k) = ∑ k, c k * y r.toNNReal k *
      Real.exp (Et a Γ x y v k - Et a Γ x y r.toNNReal k) * logDrift a Γ (y r.toNNReal) k :=
    Finset.sum_congr rfl fun k _ => by rw [eZr r hr0 k]; ring
  change F1 (W r) * ∑ k, c k * (Z k r * logDrift a Γ (y r.toNNReal) k) = _
  rw [eW, s1, s2]

end Pathwise

/-! ## Part 5: clamped functionals and their bounds -/

section Clamped

variable {n : ℕ}

def pos (ξ : State n) : State n := fun k => max (ξ k) 0

lemma pos_nonneg (ξ : State n) (k : Fin n) : 0 ≤ pos ξ k := le_max_right _ _

lemma pos_of_mem {ξ : State n} (h : ξ ∈ closedOrthant n) : pos ξ = ξ :=
  funext fun k => max_eq_left (h k)

lemma continuous_pos : Continuous (pos : State n → State n) := by unfold pos; fun_prop

lemma pos_mem (ξ : State n) : pos ξ ∈ closedOrthant n := fun k => pos_nonneg ξ k

def Vp (c : Fin n → ℝ) (ξ : State n) : ℝ := 1 + ∑ k, c k * pos ξ k
def Wp (c : Fin n → ℝ) (ξ : State n) (e : Fin n → ℝ) : ℝ :=
  1 + ∑ k, c k * pos ξ k * Real.exp (e k)
def psi (F1 : ℝ → ℝ) (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (ξ : State n) (e : Fin n → ℝ) : ℝ :=
  F1 (Wp c ξ e) * ∑ k, c k * pos ξ k * Real.exp (e k) * logDrift a Γ (pos ξ) k
def Lq (Γ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (ξ : State n) : ℝ :=
  ∑ l, (∑ k, c k * pos ξ k * Γ l k) ^ 2
def Ld (Γ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (ξ : State n) : ℝ :=
  ∑ k, c k * pos ξ k * ∑ l, Γ l k ^ 2
def L2 (F1 F2 : ℝ → ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (ξ : State n) : ℝ :=
  (F2 (Vp c ξ) * Lq Γ c ξ + F1 (Vp c ξ) * Ld Γ c ξ) / 2
def SG (Γ : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ l, gw Γ l ^ 2

variable {c : Fin n → ℝ} {F F1 F2 F3 : ℝ → ℝ} {C : ℝ}

lemma sum_cpos_nonneg (hc : ∀ k, 0 ≤ c k) (ξ : State n) : 0 ≤ ∑ k, c k * pos ξ k :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (pos_nonneg ξ k)

lemma one_le_Vp (hc : ∀ k, 0 ≤ c k) (ξ : State n) : 1 ≤ Vp c ξ := by
  simp only [Vp]; linarith [sum_cpos_nonneg hc ξ]

lemma one_le_Wp (hc : ∀ k, 0 ≤ c k) (ξ : State n) (e : Fin n → ℝ) : 1 ≤ Wp c ξ e := by
  simp only [Wp]
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
    mul_nonneg (mul_nonneg (hc k) (pos_nonneg ξ k)) (Real.exp_pos (e k)).le
  linarith

lemma Wp_zero (ξ : State n) : Wp c ξ 0 = Vp c ξ := by simp [Wp, Vp]

lemma continuous_Vp : Continuous (Vp (n := n) c) := by
  unfold Vp; have := continuous_pos (n := n); fun_prop

lemma continuous_Wp : Continuous fun p : State n × (Fin n → ℝ) => Wp c p.1 p.2 := by
  unfold Wp; have := continuous_pos (n := n); fun_prop

lemma GoodF.contAt0 (hF : GoodF F F1 F2 F3 C) {w : ℝ} (hw : 0 < w) : ContinuousAt F w :=
  (hF.d0 w hw).continuousAt
lemma GoodF.contAt1 (hF : GoodF F F1 F2 F3 C) {w : ℝ} (hw : 0 < w) : ContinuousAt F1 w :=
  (hF.d1 w hw).continuousAt
lemma GoodF.contAt2 (hF : GoodF F F1 F2 F3 C) {w : ℝ} (hw : 0 < w) : ContinuousAt F2 w :=
  (hF.d2 w hw).continuousAt

lemma comp_continuous_of_ge_one {G : ℝ → ℝ} {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hG : ∀ w, 0 < w → ContinuousAt G w) (hf : Continuous f) (h1 : ∀ z, 1 ≤ f z) :
    Continuous fun z => G (f z) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (hG (f z) (by linarith [h1 z])).comp hf.continuousAt

variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {Cβ : ℝ}

lemma abs_F_Vp_le (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) (ξ : State n) :
    |F (Vp c ξ)| ≤ C := hF.b0 _ (one_le_Vp hc ξ)

lemma abs_F_Wp_le (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) (ξ : State n) (e) :
    |F (Wp c ξ e)| ≤ C := hF.b0 _ (one_le_Wp hc ξ e)

lemma abs_psi_zero_le (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) (hCβ : 0 ≤ Cβ)
    (hβ : ∀ ξ ∈ closedOrthant n, ∀ k, |logDrift a Γ ξ k| ≤ Cβ * (1 + ∑ k, c k * ξ k))
    (ξ : State n) : |psi F1 a Γ c ξ 0| ≤ C * Cβ := by
  have hV := one_le_Vp hc ξ
  have e : psi F1 a Γ c ξ 0 = F1 (Vp c ξ) * ∑ k, c k * pos ξ k * logDrift a Γ (pos ξ) k := by
    simp [psi, Wp_zero]
  rw [e, abs_mul]
  have hs : |∑ k, c k * pos ξ k * logDrift a Γ (pos ξ) k| ≤ Cβ * Vp c ξ ^ 2 := by
    calc |∑ k, c k * pos ξ k * logDrift a Γ (pos ξ) k|
        ≤ ∑ k, c k * pos ξ k * (Cβ * Vp c ξ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hc k) (pos_nonneg ξ k))]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hc k) (pos_nonneg ξ k))
          have := hβ (pos ξ) (pos_mem ξ) k
          simpa [Vp] using this
      _ = Cβ * Vp c ξ * ∑ k, c k * pos ξ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ Cβ * Vp c ξ * Vp c ξ := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCβ (by linarith))
          simp only [Vp]; linarith
      _ = Cβ * Vp c ξ ^ 2 := by ring
  calc |F1 (Vp c ξ)| * |∑ k, c k * pos ξ k * logDrift a Γ (pos ξ) k|
      ≤ |F1 (Vp c ξ)| * (Cβ * Vp c ξ ^ 2) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = (|F1 (Vp c ξ)| * Vp c ξ ^ 2) * Cβ := by ring
    _ ≤ C * Cβ := mul_le_mul_of_nonneg_right (hF.b1 _ hV) hCβ

lemma abs_psi_sub_le (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) (hCβ : 0 ≤ Cβ)
    (hβ : ∀ ξ ∈ closedOrthant n, ∀ k, |logDrift a Γ ξ k| ≤ Cβ * (1 + ∑ k, c k * ξ k))
    (ξ : State n) (e : Fin n → ℝ) :
    |psi F1 a Γ c ξ e - psi F1 a Γ c ξ 0| ≤ 2 * C * Cβ * nrm e * Real.exp (nrm e) := by
  have := drift_lip hF (a := fun k => c k * pos ξ k) (e := e)
    (b := fun k => logDrift a Γ (pos ξ) k) (m := nrm e) (Cb := Cβ)
    (fun k => mul_nonneg (hc k) (pos_nonneg ξ k)) (nrm_nonneg e) hCβ
    (fun k _ => Finset.single_le_sum (f := fun k => |e k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k))
    (fun k => by simpa using hβ (pos ξ) (pos_mem ξ) k)
  simpa [psi, Wp] using this

lemma abs_L2_le (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) (ξ : State n) :
    |L2 F1 F2 Γ c ξ| ≤ C * SG Γ := by
  set V := Vp c ξ
  have hV : 1 ≤ V := one_le_Vp hc ξ
  have hS0 : 0 ≤ ∑ k, c k * pos ξ k := sum_cpos_nonneg hc ξ
  have hSV : ∑ k, c k * pos ξ k ≤ V := by simp only [V, Vp]; linarith
  have hSG : 0 ≤ SG Γ := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hb : ∀ l, |∑ k, c k * pos ξ k * Γ l k| ≤ gw Γ l * V := by
    intro l
    calc |∑ k, c k * pos ξ k * Γ l k| ≤ ∑ k, c k * pos ξ k * |Γ l k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun k _ => by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hc k) (pos_nonneg ξ k))]
      _ ≤ ∑ k, V * |Γ l k| := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact (Finset.single_le_sum (f := fun k => c k * pos ξ k)
            (fun k _ => mul_nonneg (hc k) (pos_nonneg ξ k)) (Finset.mem_univ k)).trans hSV
      _ = gw Γ l * V := by rw [← Finset.mul_sum]; simp only [gw]; ring
  have hLq : |Lq Γ c ξ| ≤ SG Γ * V ^ 2 := by
    simp only [Lq, SG]
    rw [abs_of_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    calc (∑ k, c k * pos ξ k * Γ l k) ^ 2 = |∑ k, c k * pos ξ k * Γ l k| ^ 2 := (sq_abs _).symm
      _ ≤ (gw Γ l * V) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb l) 2
      _ = gw Γ l ^ 2 * V ^ 2 := by ring
  have hLd : |Ld Γ c ξ| ≤ SG Γ * V := by
    simp only [Ld]
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hc k)
      (pos_nonneg ξ k)) (Finset.sum_nonneg fun l _ => sq_nonneg _))]
    have hk : ∀ k, ∑ l, Γ l k ^ 2 ≤ SG Γ := fun k => by
      simp only [SG]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Finset.single_le_sum (f := fun k => |Γ l k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ k)) 2
    calc ∑ k, c k * pos ξ k * ∑ l, Γ l k ^ 2 ≤ ∑ k, c k * pos ξ k * SG Γ :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hk k) (mul_nonneg (hc k) (pos_nonneg ξ k))
      _ = SG Γ * ∑ k, c k * pos ξ k := by rw [← Finset.sum_mul]; ring
      _ ≤ SG Γ * V := mul_le_mul_of_nonneg_left hSV hSG
  have b2 : |F2 V| * V ^ 2 ≤ C := by
    have := hF.b2 V hV
    have : V ^ 2 ≤ V ^ 3 := pow_le_pow_right₀ hV (by norm_num)
    nlinarith [abs_nonneg (F2 V)]
  have b1 : |F1 V| * V ≤ C := by
    have := hF.b1 V hV
    have : V ≤ V ^ 2 := by nlinarith
    nlinarith [abs_nonneg (F1 V)]
  simp only [L2]
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have : |F2 V * Lq Γ c ξ + F1 V * Ld Γ c ξ| ≤ C * SG Γ + C * SG Γ := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      calc |F2 V| * |Lq Γ c ξ| ≤ |F2 V| * (SG Γ * V ^ 2) :=
            mul_le_mul_of_nonneg_left hLq (abs_nonneg _)
        _ = (|F2 V| * V ^ 2) * SG Γ := by ring
        _ ≤ C * SG Γ := mul_le_mul_of_nonneg_right b2 hSG
    · rw [abs_mul]
      calc |F1 V| * |Ld Γ c ξ| ≤ |F1 V| * (SG Γ * V) :=
            mul_le_mul_of_nonneg_left hLd (abs_nonneg _)
        _ = (|F1 V| * V) * SG Γ := by ring
        _ ≤ C * SG Γ := mul_le_mul_of_nonneg_right b1 hSG
  linarith

end Clamped

/-! ## Part 6: one-step expectations -/

lemma lin_expand {n : ℕ} (A : Fin n → ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    ∑ k, A k * dE Γ y k = ∑ l, (∑ k, A k * Γ l k) * y l := by
  unfold dE
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

lemma quad_expand {n : ℕ} (A2 A1 : ℝ) (A : Fin n → ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    A2 * (∑ k, A k * dE Γ y k) ^ 2 + A1 * ∑ k, A k * dE Γ y k ^ 2 =
      ∑ l, ∑ m, (A2 * (∑ k, A k * Γ l k) * (∑ k, A k * Γ m k) +
        A1 * ∑ k, A k * Γ l k * Γ m k) * (y l * y m) := by
  rw [lin_expand, sq, Finset.sum_mul_sum]
  have h2 : ∑ k, A k * dE Γ y k ^ 2 =
      ∑ l, ∑ m, (∑ k, A k * Γ l k * Γ m k) * (y l * y m) := by
    unfold dE
    simp only [sq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

section Prob

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State n → Ω → State n}

omit [IsProbabilityMeasure P] in
lemma measurable_X2 (hX : IsFoodChain P a Γ B X) (x : State n) :
    Measurable (fun p : ℝ≥0 × Ω => X p.1 x p.2) :=
  hX.1.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

omit [IsProbabilityMeasure P] in
lemma measurable_Xt (hX : IsFoodChain P a Γ B X) (t : ℝ≥0) (x : State n) :
    Measurable (X t x) :=
  (measurable_X2 hX x).comp (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure P] in
lemma memLp_dB (hB : ∀ k, IsBrownianReal (B k) P) (u v : ℝ≥0) (l : Fin n) :
    MemLp (fun ω => dB B u v ω l) 2 P :=
  ((hB l).isGaussianProcess.hasGaussianLaw_eval v).memLp_two.sub
    ((hB l).isGaussianProcess.hasGaussianLaw_eval u).memLp_two

lemma integrable_dB (hB : ∀ k, IsBrownianReal (B k) P) (u v : ℝ≥0) (l : Fin n) :
    Integrable (fun ω => dB B u v ω l) P :=
  (memLp_dB hB u v l).integrable one_le_two

omit [IsProbabilityMeasure P] in
lemma integral_dB (hB : ∀ k, IsBrownianReal (B k) P) (u v : ℝ≥0) (l : Fin n) :
    ∫ ω, dB B u v ω l ∂P = 0 := by
  simp only [dB]
  rw [integral_sub ((hB l).integrable_eval v) ((hB l).integrable_eval u),
    (hB l).integral_eval, (hB l).integral_eval, sub_zero]

omit [IsProbabilityMeasure P] in
lemma integrable_dB_mul (hB : ∀ k, IsBrownianReal (B k) P) (u v : ℝ≥0) (l m : Fin n) :
    Integrable (fun ω => dB B u v ω l * dB B u v ω m) P :=
  (memLp_dB hB u v l).integrable_mul (memLp_dB hB u v m)

lemma integral_dB_mul (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) {u v : ℝ≥0} (huv : u ≤ v)
    (l m : Fin n) :
    ∫ ω, dB B u v ω l * dB B u v ω m ∂P = if l = m then ((v - u : ℝ≥0) : ℝ) else 0 := by
  split_ifs with hlm
  · subst hlm
    have hlaw : HasLaw (fun ω => dB B u v ω l) (gaussianReal 0 (v - u)) P := by
      have := (hB l).hasLaw_sub v u
      have hd : nndist v.1 u.1 = v - u := by
        rw [← NNReal.coe_inj]; simp [Real.dist_eq, abs_of_nonneg, huv]
      rw [hd] at this
      exact this
    have h0 := integral_dB hB u v l
    have := variance_of_integral_eq_zero hlaw.aemeasurable h0
    rw [hlaw.variance_eq, variance_id_gaussianReal] at this
    rw [this]; simp only [sq]
  · have hind : IndepFun (fun ω => dB B u v ω l) (fun ω => dB B u v ω m) P :=
      (hBindep.indepFun hlm).comp (φ := fun path : ℝ≥0 → ℝ => path v - path u)
        (ψ := fun path : ℝ≥0 → ℝ => path v - path u) (by fun_prop) (by fun_prop)
    rw [hind.integral_fun_mul_eq_mul_integral (integrable_dB hB u v l).aestronglyMeasurable
      (integrable_dB hB u v m).aestronglyMeasurable, integral_dB hB u v l, zero_mul]

lemma integral_nrm_dE_cube (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) {u v : ℝ≥0} (huv : u < v) :
    Integrable (fun ω => nrm (dE Γ (dB B u v ω)) ^ 3) P ∧
      ∫ ω, nrm (dE Γ (dB B u v ω)) ^ 3 ∂P ≤ K3 Γ * Real.sqrt (v - u : ℝ≥0) ^ 3 := by
  have hmap := map_dB hB hBindep huv.le
  have hh : 0 < v - u := tsub_pos_of_lt huv
  obtain ⟨hI, hle⟩ := pi_moment3 (n := n) Γ hh
  have hc : Continuous fun y : Fin n → ℝ => nrm (dE Γ y) ^ 3 :=
    (continuous_nrm.comp (by unfold dE; fun_prop)).pow 3
  have hm := aemeasurable_dB hB u v
  rw [← hmap] at hI hle
  refine ⟨(integrable_map_measure hc.aestronglyMeasurable hm).1 hI, ?_⟩
  rwa [integral_map hm hc.aestronglyMeasurable] at hle

lemma integral_nrm_dE_exp (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) {u v : ℝ≥0} (huv : u < v)
    (hh1 : v - u ≤ 1) :
    Integrable (fun ω => nrm (dE Γ (dB B u v ω)) * Real.exp (nrm (dE Γ (dB B u v ω)))) P ∧
      ∫ ω, nrm (dE Γ (dB B u v ω)) * Real.exp (nrm (dE Γ (dB B u v ω))) ∂P ≤
        K1 Γ * Real.sqrt (v - u : ℝ≥0) := by
  have hmap := map_dB hB hBindep huv.le
  have hh : 0 < v - u := tsub_pos_of_lt huv
  obtain ⟨hI, hle⟩ := pi_moment1 (n := n) Γ hh hh1
  have h0 : Continuous fun y : Fin n → ℝ => nrm (dE Γ y) :=
    continuous_nrm.comp (by unfold dE; fun_prop)
  have hc : Continuous fun y : Fin n → ℝ => nrm (dE Γ y) * Real.exp (nrm (dE Γ y)) :=
    h0.mul (Real.continuous_exp.comp h0)
  have hm := aemeasurable_dB hB u v
  rw [← hmap] at hI hle
  refine ⟨(integrable_map_measure hc.aestronglyMeasurable hm).1 hI, ?_⟩
  rwa [integral_map hm hc.aestronglyMeasurable] at hle


variable {c : Fin n → ℝ} {F F1 F2 F3 : ℝ → ℝ} {C : ℝ}

lemma measurable_F1_Vp (hF : GoodF F F1 F2 F3 C) : Measurable fun ξ : State n => F1 (Vp c ξ) :=
  hF.m1.comp continuous_Vp.measurable

lemma measurable_F2_Vp (hF : GoodF F F1 F2 F3 C) : Measurable fun ξ : State n => F2 (Vp c ξ) :=
  hF.m2.comp continuous_Vp.measurable

lemma abs_sum_A_Γ_le (hc : ∀ k, 0 ≤ c k) (ξ : State n) (l : Fin n) :
    |∑ k, c k * pos ξ k * Γ l k| ≤ gw Γ l * Vp c ξ := by
  have hS0 := sum_cpos_nonneg hc ξ
  have hSV : ∑ k, c k * pos ξ k ≤ Vp c ξ := by simp only [Vp]; linarith
  calc |∑ k, c k * pos ξ k * Γ l k| ≤ ∑ k, c k * pos ξ k * |Γ l k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun k _ => by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hc k) (pos_nonneg ξ k))]
    _ ≤ ∑ k, Vp c ξ * |Γ l k| := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact (Finset.single_le_sum (f := fun k => c k * pos ξ k)
          (fun k _ => mul_nonneg (hc k) (pos_nonneg ξ k)) (Finset.mem_univ k)).trans hSV
    _ = gw Γ l * Vp c ξ := by rw [← Finset.mul_sum]; simp only [gw]; ring

lemma abs_sum_A_ΓΓ_le (hc : ∀ k, 0 ≤ c k) (ξ : State n) (l m : Fin n) :
    |∑ k, c k * pos ξ k * Γ l k * Γ m k| ≤ gw Γ l * gw Γ m * Vp c ξ := by
  have hS0 := sum_cpos_nonneg hc ξ
  have hSV : ∑ k, c k * pos ξ k ≤ Vp c ξ := by simp only [Vp]; linarith
  have hg : ∀ k, |Γ l k| * |Γ m k| ≤ gw Γ l * gw Γ m := fun k =>
    mul_le_mul (Finset.single_le_sum (f := fun k => |Γ l k|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ k))
      (Finset.single_le_sum (f := fun k => |Γ m k|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ k)) (abs_nonneg _) (gw_nonneg Γ l)
  calc |∑ k, c k * pos ξ k * Γ l k * Γ m k| ≤ ∑ k, c k * pos ξ k * (|Γ l k| * |Γ m k|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun k _ => by
          rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hc k) (pos_nonneg ξ k))]; ring
    _ ≤ ∑ k, c k * pos ξ k * (gw Γ l * gw Γ m) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hg k)
          (mul_nonneg (hc k) (pos_nonneg ξ k))
    _ = gw Γ l * gw Γ m * ∑ k, c k * pos ξ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ gw Γ l * gw Γ m * Vp c ξ :=
        mul_le_mul_of_nonneg_left hSV (mul_nonneg (gw_nonneg Γ l) (gw_nonneg Γ m))

/- **Expectation of the noise step.** -/
theorem D2_bound (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (flow : State n → (ℝ≥0 → Fin n → ℝ) → ℝ≥0 → State n)
    (hmeas : ∀ t : ℝ≥0, ∃ D : Set ℝ≥0, D.Countable ∧ D ⊆ Set.Icc 0 t ∧
      ∃ G : State n × (D → (Fin n → ℝ)) → State n, Measurable G ∧
        ∀ x w, flow x w t = G (x, fun d => w d))
    (hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
      ∀ t, flow x w t = y t)
    (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k)
    {x : State n} (hx : x ∈ closedOrthant n) {u v : ℝ≥0} (huv : u < v) :
    |∫ ω, (F (Wp c (X u x ω) (dE Γ (dB B u v ω))) - F (Vp c (X u x ω))) ∂P -
        ((v - u : ℝ≥0) : ℝ) * ∫ ω, L2 F1 F2 Γ c (X u x ω) ∂P| ≤
      5 * C / 6 * (K3 Γ * Real.sqrt (v - u : ℝ≥0) ^ 3) := by
  have hind := indep_X hB hBindep hX flow hmeas hid hx huv.le
  have hξm : Measurable (X u x) := measurable_Xt hX u x
  have hym : AEMeasurable (dB B u v) P := aemeasurable_dB hB u v
  have hC := hF.C_nonneg
  let A : State n → Fin n → ℝ := fun ξ k => c k * pos ξ k
  let g : Fin n → State n → ℝ := fun l ξ => F1 (Vp c ξ) * ∑ k, A ξ k * Γ l k
  let f : Fin n → Fin n → State n → ℝ := fun l m ξ =>
    F2 (Vp c ξ) * (∑ k, A ξ k * Γ l k) * (∑ k, A ξ k * Γ m k) +
      F1 (Vp c ξ) * ∑ k, A ξ k * Γ l k * Γ m k
  have hAm : ∀ k, Measurable fun ξ : State n => A ξ k := fun k => by
    simp only [A, pos]; fun_prop
  have hgm : ∀ l, Measurable (g l) := fun l => by
    simp only [g]
    exact (measurable_F1_Vp hF).mul (Finset.measurable_sum _ fun k _ => (hAm k).mul_const _)
  have hfm : ∀ l m, Measurable (f l m) := fun l m => by
    simp only [f]
    refine (((measurable_F2_Vp hF).mul ?_).mul ?_).add ((measurable_F1_Vp hF).mul ?_)
    · exact Finset.measurable_sum _ fun k _ => (hAm k).mul_const _
    · exact Finset.measurable_sum _ fun k _ => (hAm k).mul_const _
    · exact Finset.measurable_sum _ fun k _ => ((hAm k).mul_const _).mul_const _
  have hgb : ∀ l ξ, ‖g l ξ‖ ≤ C * gw Γ l := fun l ξ => by
    simp only [g, A, Real.norm_eq_abs]
    rw [abs_mul]
    have h1 := abs_sum_A_Γ_le (Γ := Γ) hc ξ l
    have hV := one_le_Vp hc ξ
    have hb1 : |F1 (Vp c ξ)| * Vp c ξ ≤ C := by
      have := hF.b1 _ hV
      have : Vp c ξ ≤ Vp c ξ ^ 2 := by nlinarith
      nlinarith [abs_nonneg (F1 (Vp c ξ))]
    calc |F1 (Vp c ξ)| * |∑ k, c k * pos ξ k * Γ l k| ≤ |F1 (Vp c ξ)| * (gw Γ l * Vp c ξ) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (|F1 (Vp c ξ)| * Vp c ξ) * gw Γ l := by ring
      _ ≤ C * gw Γ l := mul_le_mul_of_nonneg_right hb1 (gw_nonneg Γ l)
  have hfb : ∀ l m ξ, ‖f l m ξ‖ ≤ 2 * C * (gw Γ l * gw Γ m) := fun l m ξ => by
    simp only [f, A, Real.norm_eq_abs]
    have h1 := abs_sum_A_Γ_le (Γ := Γ) hc ξ l
    have h2 := abs_sum_A_Γ_le (Γ := Γ) hc ξ m
    have h3 := abs_sum_A_ΓΓ_le (Γ := Γ) hc ξ l m
    have hV := one_le_Vp hc ξ
    have hb1 : |F1 (Vp c ξ)| * Vp c ξ ≤ C := by
      have := hF.b1 _ hV
      have : Vp c ξ ≤ Vp c ξ ^ 2 := by nlinarith
      nlinarith [abs_nonneg (F1 (Vp c ξ))]
    have hb2 : |F2 (Vp c ξ)| * Vp c ξ ^ 2 ≤ C := by
      have := hF.b2 _ hV
      have : Vp c ξ ^ 2 ≤ Vp c ξ ^ 3 := pow_le_pow_right₀ hV (by norm_num)
      nlinarith [abs_nonneg (F2 (Vp c ξ))]
    have hgl := gw_nonneg Γ l
    have hgm := gw_nonneg Γ m
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have e1 : |F2 (Vp c ξ)| * |∑ k, c k * pos ξ k * Γ l k| * |∑ k, c k * pos ξ k * Γ m k| ≤
        C * (gw Γ l * gw Γ m) := by
      calc _ ≤ |F2 (Vp c ξ)| * (gw Γ l * Vp c ξ) * (gw Γ m * Vp c ξ) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
            exact mul_nonneg (abs_nonneg _) (mul_nonneg hgl (by linarith))
        _ = (|F2 (Vp c ξ)| * Vp c ξ ^ 2) * (gw Γ l * gw Γ m) := by ring
        _ ≤ C * (gw Γ l * gw Γ m) := mul_le_mul_of_nonneg_right hb2 (mul_nonneg hgl hgm)
    have e2 : |F1 (Vp c ξ)| * |∑ k, c k * pos ξ k * Γ l k * Γ m k| ≤ C * (gw Γ l * gw Γ m) := by
      calc _ ≤ |F1 (Vp c ξ)| * (gw Γ l * gw Γ m * Vp c ξ) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = (|F1 (Vp c ξ)| * Vp c ξ) * (gw Γ l * gw Γ m) := by ring
        _ ≤ C * (gw Γ l * gw Γ m) := mul_le_mul_of_nonneg_right hb1 (mul_nonneg hgl hgm)
    linarith
  -- the three pieces
  let Φn : State n × (Fin n → ℝ) → ℝ := fun p => F (Wp c p.1 p.2) - F (Vp c p.1)
  have hΦn : Measurable Φn :=
    (hF.m0.comp continuous_Wp.measurable).sub (hF.m0.comp
        (continuous_Vp.measurable.comp measurable_fst))
  have hpair : AEMeasurable (fun ω => (X u x ω, dE Γ (dB B u v ω))) P :=
    hξm.aemeasurable.prodMk
      ((show Continuous (dE (n := n) Γ) by unfold dE; fun_prop).measurable.comp_aemeasurable hym)
  let D2 : Ω → ℝ := fun ω => Φn (X u x ω, dE Γ (dB B u v ω))
  let T1 : Ω → ℝ := fun ω => ∑ l, g l (X u x ω) * dB B u v ω l
  let T2 : Ω → ℝ := fun ω => ∑ l, ∑ m, f l m (X u x ω) * (dB B u v ω l * dB B u v ω m)
  have hT1i : ∀ l, Integrable (fun ω => g l (X u x ω) * dB B u v ω l) P := fun l =>
    by
      have := (integrable_dB hB u v l).bdd_mul ((hgm l).comp hξm).aestronglyMeasurable
        (Eventually.of_forall fun ω => hgb l (X u x ω))
      exact this
  have hT2i : ∀ l m, Integrable (fun ω => f l m (X u x ω) * (dB B u v ω l * dB B u v ω m)) P :=
    fun l m => (integrable_dB_mul hB u v l m).bdd_mul ((hfm l m).comp hξm).aestronglyMeasurable
      (Eventually.of_forall fun ω => hfb l m (X u x ω))
  have hT1int : Integrable T1 P := integrable_finsetSum _ fun l _ => hT1i l
  have hT2int : Integrable T2 P :=
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => hT2i l m
  have hD2m : AEStronglyMeasurable D2 P := (hΦn.comp_aemeasurable hpair).aestronglyMeasurable
  have hD2int : Integrable D2 P := by
    refine (integrable_const (2 * C)).mono' hD2m (Eventually.of_forall fun ω => ?_)
    simp only [D2, Φn, Real.norm_eq_abs]
    have := abs_F_Wp_le hF hc (X u x ω) (dE Γ (dB B u v ω))
    have := abs_F_Vp_le hF hc (X u x ω)
    refine (abs_sub _ _).trans ?_
    linarith
  -- expectations of T1 and T2
  have hET1 : ∫ ω, T1 ω ∂P = 0 := by
    simp only [T1]
    rw [integral_finsetSum _ fun l _ => hT1i l]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hil : IndepFun (fun ω => g l (X u x ω)) (fun ω => dB B u v ω l) P :=
      hind.comp (hgm l) (measurable_pi_apply l)
    rw [hil.integral_fun_mul_eq_mul_integral ((hgm l).comp hξm).aestronglyMeasurable
      (integrable_dB hB u v l).aestronglyMeasurable, integral_dB hB u v l, mul_zero]
  have hET2 : ∫ ω, T2 ω ∂P = 2 * (((v - u : ℝ≥0) : ℝ) * ∫ ω, L2 F1 F2 Γ c (X u x ω) ∂P) := by
    simp only [T2]
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => hT2i l m]
    have hterm : ∀ l m, ∫ ω, f l m (X u x ω) * (dB B u v ω l * dB B u v ω m) ∂P =
        (∫ ω, f l m (X u x ω) ∂P) * (if l = m then ((v - u : ℝ≥0) : ℝ) else 0) := by
      intro l m
      have hil : IndepFun (fun ω => f l m (X u x ω)) (fun ω => dB B u v ω l * dB B u v ω m) P :=
        hind.comp (hfm l m) ((measurable_pi_apply l).mul (measurable_pi_apply m))
      rw [hil.integral_fun_mul_eq_mul_integral ((hfm l m).comp hξm).aestronglyMeasurable
        (integrable_dB_mul hB u v l m).aestronglyMeasurable, integral_dB_mul hB hBindep huv.le]
    simp_rw [integral_finsetSum _ fun m _ => hT2i _ m, hterm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hfi : ∀ l, Integrable (fun ω => f l l (X u x ω)) P := fun l =>
      (integrable_const (2 * C * (gw Γ l * gw Γ l))).mono' ((hfm l l).comp hξm).aestronglyMeasurable
        (Eventually.of_forall fun ω => hfb l l (X u x ω))
    rw [← Finset.sum_mul, ← integral_finsetSum _ fun l _ => hfi l]
    have hsum : ∀ ξ, ∑ l, f l l ξ = 2 * L2 F1 F2 Γ c ξ := by
      intro ξ
      simp only [f, L2, Lq, Ld, A]
      rw [Finset.sum_add_distrib]
      have e1 : ∑ l, F2 (Vp c ξ) * (∑ k, c k * pos ξ k * Γ l k) * (∑ k, c k * pos ξ k * Γ l k) =
          F2 (Vp c ξ) * ∑ l, (∑ k, c k * pos ξ k * Γ l k) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      have e2 : ∑ l, F1 (Vp c ξ) * ∑ k, c k * pos ξ k * Γ l k * Γ l k =
          F1 (Vp c ξ) * ∑ k, c k * pos ξ k * ∑ l, Γ l k ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [e1, e2]; ring
    simp_rw [hsum]
    rw [integral_const_mul]; ring
  -- the remainder
  have hR : ∀ ω, |D2 ω - T1 ω - T2 ω / 2| ≤ 5 * C * nrm (dE Γ (dB B u v ω)) ^ 3 / 6 := by
    intro ω
    set ξ := X u x ω
    set y := dB B u v ω
    have := noise_taylor hF (a := fun k => c k * pos ξ k) (e := dE Γ y)
      (m := nrm (dE Γ y)) (fun k => mul_nonneg (hc k) (pos_nonneg ξ k)) (nrm_nonneg _)
      (fun k _ => Finset.single_le_sum (f := fun k => |dE Γ y k|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ k))
    have eT1 : T1 ω = F1 (Vp c ξ) * ∑ k, c k * pos ξ k * dE Γ y k := by
      simp only [T1, g, A]
      rw [lin_expand (fun k => c k * pos ξ k) Γ y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have eT2 : T2 ω = F2 (Vp c ξ) * (∑ k, c k * pos ξ k * dE Γ y k) ^ 2 +
        F1 (Vp c ξ) * ∑ k, c k * pos ξ k * dE Γ y k ^ 2 := by
      simp only [T2, f, A]
      rw [quad_expand (F2 (Vp c ξ)) (F1 (Vp c ξ)) (fun k => c k * pos ξ k) Γ y]
    simp only [D2, Φn, eT1, eT2, Wp, Vp]
    convert this using 2
  have hRint : Integrable (fun ω => D2 ω - T1 ω - T2 ω / 2) P :=
    (hD2int.sub hT1int).sub (hT2int.div_const 2)
  obtain ⟨hI3, hle3⟩ := integral_nrm_dE_cube (Γ := Γ) hB hBindep huv
  have hfinal : ∫ ω, D2 ω ∂P - ((v - u : ℝ≥0) : ℝ) * ∫ ω, L2 F1 F2 Γ c (X u x ω) ∂P =
      ∫ ω, (D2 ω - T1 ω - T2 ω / 2) ∂P := by
    rw [integral_sub (f := fun ω => D2 ω - T1 ω) (g := fun ω => T2 ω / 2)
      (hD2int.sub hT1int) (hT2int.div_const 2),
      integral_sub (f := D2) (g := T1) hD2int hT1int, integral_div, hET1, hET2]; ring
  change |∫ ω, D2 ω ∂P - _| ≤ _
  rw [hfinal]
  calc |∫ ω, (D2 ω - T1 ω - T2 ω / 2) ∂P| ≤ ∫ ω, |D2 ω - T1 ω - T2 ω / 2| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, 5 * C * nrm (dE Γ (dB B u v ω)) ^ 3 / 6 ∂P :=
        integral_mono hRint.abs ((hI3.const_mul (5 * C)).div_const 6) hR
    _ = 5 * C / 6 * ∫ ω, nrm (dE Γ (dB B u v ω)) ^ 3 ∂P := by
        rw [integral_div, integral_const_mul]; ring
    _ ≤ 5 * C / 6 * (K3 Γ * Real.sqrt (v - u : ℝ≥0) ^ 3) :=
        mul_le_mul_of_nonneg_left hle3 (by positivity)

omit [IsProbabilityMeasure P] in
lemma measurable_Adr (hX : IsFoodChain P a Γ B X) (x : State n) (k : Fin n) :
    Measurable fun p : ℝ≥0 × Ω => Adr a Γ (fun s => X s x p.2) k p.1 := by
  have hX2 := measurable_X2 hX x
  have hd : Measurable fun q : ℝ × Ω => logDrift a Γ (X q.1.toNNReal x q.2) k :=
    (continuous_logDrift a Γ k).measurable.comp
      (hX2.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  let S : Set ((ℝ≥0 × Ω) × ℝ) := {q | q.2 ∈ Set.Ioc (0:ℝ) q.1.1}
  let g : (ℝ≥0 × Ω) × ℝ → ℝ :=
    S.indicator fun q => logDrift a Γ (X q.2.toNNReal x q.1.2) k
  have hS : MeasurableSet S := by
    simp only [S, Set.mem_Ioc, Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp
          (measurable_fst.comp measurable_fst)))
  have hg : Measurable g :=
    (hd.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hS
  have := (hg.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have heq : (fun p : ℝ≥0 × Ω => Adr a Γ (fun s => X s x p.2) k p.1) =
      fun p => ∫ s, g (p, s) := by
    funext p
    simp only [Adr]
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg p.1),
      ← integral_indicator measurableSet_Ioc]
    congr 1
  rw [heq]
  exact this

omit [IsProbabilityMeasure P] in
lemma measurable_Et (hX : IsFoodChain P a Γ B X) (x : State n) (k : Fin n) :
    Measurable fun p : ℝ≥0 × Ω => Et a Γ x (fun s => X s x p.2) p.1 k := by
  simp only [Et]
  by_cases hk : 0 < x k
  · simp only [hk, ite_true]
    have h1 : Measurable fun p : ℝ≥0 × Ω => X p.1 x p.2 k :=
      (measurable_pi_apply k).comp (measurable_X2 hX x)
    exact ((Real.measurable_log.comp h1).sub measurable_const).sub (measurable_Adr hX x k)
  · simp only [hk, ite_false]; exact measurable_const

lemma measurable_psi (hF : GoodF F F1 F2 F3 C) :
    Measurable fun p : State n × (Fin n → ℝ) => psi F1 a Γ c p.1 p.2 := by
  unfold psi
  refine (hF.m1.comp continuous_Wp.measurable).mul ?_
  have := continuous_pos (n := n)
  have hl := fun k => continuous_logDrift a Γ k
  apply Continuous.measurable
  have hl' : ∀ k, Continuous fun p : State n × (Fin n → ℝ) => logDrift a Γ (pos p.1) k :=
    fun k => (hl k).comp (continuous_pos.comp continuous_fst)
  have hp' : ∀ k, Continuous fun p : State n × (Fin n → ℝ) => pos p.1 k :=
    fun k => (continuous_apply k).comp (continuous_pos.comp continuous_fst)
  fun_prop

omit [MeasurableSpace Ω] in
lemma dE_dB_eq (Γ : Matrix (Fin n) (Fin n) ℝ) (u v : ℝ≥0) (ω : Ω) (k : Fin n) :
    dE Γ (dB B u v ω) k = noise Γ B ω v k - noise Γ B ω u k := by
  simp [dE, dB, noise, mul_sub, Finset.sum_sub_distrib]

set_option maxHeartbeats 400000 in
-- The partition bookkeeping in this proof needs more than the default heartbeats.
/- **Expectation of the drift step.** -/
theorem D1_bound (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) {Cβ : ℝ} (hCβ : 0 ≤ Cβ)
    (hβ : ∀ ξ ∈ closedOrthant n, ∀ k, |logDrift a Γ ξ k| ≤ Cβ * (1 + ∑ k, c k * ξ k))
    {x : State n} (hx : x ∈ closedOrthant n) {u v : ℝ≥0} (huv : u < v) (hh1 : v - u ≤ 1) :
    |∫ ω, (F (Vp c (X v x ω)) - F (Wp c (X u x ω) (dE Γ (dB B u v ω)))) ∂P -
        ∫ r in (u:ℝ)..(v:ℝ), (∫ ω, psi F1 a Γ c (X r.toNNReal x ω) 0 ∂P)| ≤
      2 * C * Cβ * K1 Γ * Real.sqrt (v - u : ℝ≥0) * ((v - u : ℝ≥0) : ℝ) := by
  have huv' : (u:ℝ) ≤ v := by exact_mod_cast huv.le
  set μr : Measure ℝ := volume.restrict (Set.Ioc (u:ℝ) v) with hμr
  have hC := hF.C_nonneg
  set K : ℝ := 2 * C * Cβ * K1 Γ * Real.sqrt (v - u : ℝ≥0) with hK
  have hK1 : 0 ≤ K1 Γ := Finset.prod_nonneg fun l _ => by positivity
  have hK0 : 0 ≤ K := by positivity
  -- the processes on `ℝ × Ω`
  have hXr : Measurable fun p : ℝ × Ω => X p.1.toNNReal x p.2 :=
    (measurable_X2 hX x).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let dEt : ℝ × Ω → Fin n → ℝ := fun p k =>
    Et a Γ x (fun s => X s x p.2) v k - Et a Γ x (fun s => X s x p.2) p.1.toNNReal k
  have hdEt : Measurable dEt := by
    refine Measurable.of_eval fun k => ?_
    have hp1 : Measurable fun p : ℝ × Ω => ((v : ℝ≥0), p.2) :=
      measurable_const.prodMk measurable_snd
    have hp2 : Measurable fun p : ℝ × Ω => (p.1.toNNReal, p.2) :=
      (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
    have h1 : Measurable fun p : ℝ × Ω => Et a Γ x (fun s => X s x p.2) v k := by
      have := (measurable_Et hX x k).comp hp1; exact this
    have h2 : Measurable fun p : ℝ × Ω => Et a Γ x (fun s => X s x p.2) p.1.toNNReal k := by
      have := (measurable_Et hX x k).comp hp2; exact this
    exact h1.sub h2
  let ψ0 : ℝ × Ω → ℝ := fun p => psi F1 a Γ c (X p.1.toNNReal x p.2) 0
  let ψ1 : ℝ × Ω → ℝ := fun p => psi F1 a Γ c (X p.1.toNNReal x p.2) (dEt p)
  let q : ℝ × Ω → ℝ := fun p => 2 * C * Cβ * nrm (dEt p) * Real.exp (nrm (dEt p))
  have hψ0m : Measurable ψ0 := by
    have := (measurable_psi (a := a) (Γ := Γ) (c := c) hF).comp
      (hXr.prodMk (measurable_const (a := (0 : Fin n → ℝ))))
    exact this
  have hψ1m : Measurable ψ1 := by
    have := (measurable_psi (a := a) (Γ := Γ) (c := c) hF).comp (hXr.prodMk hdEt)
    exact this
  have hqm : Measurable q := by
    have h0 : Measurable fun p => nrm (dEt p) := continuous_nrm.measurable.comp hdEt
    exact ((measurable_const.mul h0).mul (Real.measurable_exp.comp h0))
  have hq0 : ∀ p, 0 ≤ q p := fun p => by
    have := nrm_nonneg (dEt p); have := Real.exp_pos (nrm (dEt p)); positivity
  have hψ01 : ∀ p, |ψ1 p - ψ0 p| ≤ q p := fun p =>
    abs_psi_sub_le hF hc hCβ hβ (X p.1.toNNReal x p.2) (dEt p)
  have hψ0b : ∀ p, |ψ0 p| ≤ C * Cβ := fun p => abs_psi_zero_le hF hc hCβ hβ _
  -- good paths
  have hgood := ae_good hB hX hx
  -- (a) sections of q
  have hqsec : ∀ r ∈ Set.Ioc (u:ℝ) v, Integrable (fun ω => q (r, ω)) P ∧
      ∫ ω, q (r, ω) ∂P ≤ K := by
    intro r hr
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg u).trans hr.1.le
    have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
    have hqsm : Measurable fun ω => q (r, ω) := hqm.comp (measurable_const.prodMk measurable_id)
    rcases hr.2.lt_or_eq with hrv | hrv
    · have hrv' : r.toNNReal < v := by rw [← NNReal.coe_lt_coe, hrr]; exact hrv
      have hur : u ≤ r.toNNReal := by rw [← NNReal.coe_le_coe, hrr]; exact hr.1.le
      have hh1' : v - r.toNNReal ≤ 1 := (tsub_le_tsub_left hur v).trans hh1
      obtain ⟨hI, hle⟩ := integral_nrm_dE_exp (Γ := Γ) hB hBindep hrv' hh1'
      have hdom : ∀ᵐ ω ∂P, q (r, ω) ≤ 2 * C * Cβ * (nrm (dE Γ (dB B r.toNNReal v ω)) *
          Real.exp (nrm (dE Γ (dB B r.toNNReal v ω)))) := by
        filter_upwards [hgood] with ω ⟨hcB, hsol⟩
        have hn : nrm (dEt (r, ω)) ≤ nrm (dE Γ (dB B r.toNNReal v ω)) := by
          unfold nrm
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [dEt]
          by_cases hk : 0 < x k
          · rw [Et_eq hsol v hk, Et_eq hsol _ hk, dE_dB_eq]
          · simp only [Et, hk, ite_false, sub_self, abs_zero]; exact abs_nonneg _
        simp only [q]
        have h1 := nrm_nonneg (dEt (r, ω))
        have : nrm (dEt (r, ω)) * Real.exp (nrm (dEt (r, ω))) ≤
            nrm (dE Γ (dB B r.toNNReal v ω)) * Real.exp (nrm (dE Γ (dB B r.toNNReal v ω))) :=
          mul_le_mul hn (Real.exp_le_exp.2 hn) (Real.exp_pos _).le (h1.trans hn)
        have h2 : 0 ≤ 2 * C * Cβ := by positivity
        nlinarith
      have hIq : Integrable (fun ω => q (r, ω)) P := by
        refine (hI.const_mul (2 * C * Cβ)).mono' hqsm.aestronglyMeasurable ?_
        filter_upwards [hdom] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (hq0 _)]; exact hω
      refine ⟨hIq, ?_⟩
      calc ∫ ω, q (r, ω) ∂P ≤ ∫ ω, 2 * C * Cβ * (nrm (dE Γ (dB B r.toNNReal v ω)) *
            Real.exp (nrm (dE Γ (dB B r.toNNReal v ω)))) ∂P :=
            integral_mono_ae hIq (hI.const_mul _) hdom
        _ = 2 * C * Cβ * ∫ ω, nrm (dE Γ (dB B r.toNNReal v ω)) *
            Real.exp (nrm (dE Γ (dB B r.toNNReal v ω))) ∂P := integral_const_mul _ _
        _ ≤ 2 * C * Cβ * (K1 Γ * Real.sqrt (v - r.toNNReal : ℝ≥0)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ K := by
            rw [hK]
            have : Real.sqrt (v - r.toNNReal : ℝ≥0) ≤ Real.sqrt (v - u : ℝ≥0) :=
              Real.sqrt_le_sqrt (by exact_mod_cast tsub_le_tsub_left hur v)
            have : 0 ≤ 2 * C * Cβ * K1 Γ := by positivity
            nlinarith
    · subst hrv
      have hz : ∀ ω, q ((v:ℝ), ω) = 0 := fun ω => by
        simp only [q, dEt, Real.toNNReal_coe, sub_self]
        simp [nrm]
      simp only [hz, integral_zero]
      exact ⟨integrable_zero _ _ _, hK0⟩
  -- (b) integrability on the product
  have hqI : Integrable q (μr.prod P) := by
    rw [integrable_prod_iff hqm.aestronglyMeasurable]
    constructor
    · rw [hμr, ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun r hr => (hqsec r hr).1
    · have hsm : AEStronglyMeasurable (fun r => ∫ ω, ‖q (r, ω)‖ ∂P) μr :=
        ((hqm.norm.stronglyMeasurable.integral_prod_right' (ν := P))).aestronglyMeasurable
      refine (integrable_const K).mono' hsm ?_
      rw [hμr, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun r hr => ?_
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
      simp only [abs_of_nonneg (hq0 _)]
      exact (hqsec r hr).2
  have hψ0I : Integrable ψ0 (μr.prod P) :=
    (integrable_const (C * Cβ)).mono' hψ0m.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hψ0b p)
  have hψ1I : Integrable ψ1 (μr.prod P) := by
    refine (hψ0I.abs.add hqI).mono' hψ1m.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    have := hψ01 p
    have : |ψ1 p| ≤ |ψ0 p| + |ψ1 p - ψ0 p| := by
      calc |ψ1 p| = |ψ0 p + (ψ1 p - ψ0 p)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    simp only [Pi.add_apply]; linarith
  -- (e) the pathwise identity
  have hD1 : ∀ᵐ ω ∂P, F (Vp c (X v x ω)) - F (Wp c (X u x ω) (dE Γ (dB B u v ω))) =
      ∫ r, ψ1 (r, ω) ∂μr := by
    filter_upwards [hgood] with ω ⟨hcB, hsol⟩
    have hst := step_identity (a := a) (Γ := Γ) hF c hc hx hsol huv.le
    have hpos : ∀ t, pos (X t x ω) = X t x ω := fun t =>
      pos_of_mem fun k => sol_nonneg hx hsol t k
    have e1 : Vp c (X v x ω) = 1 + ∑ k, c k * X v x ω k := by simp only [Vp, hpos]
    have e2 : Wp c (X u x ω) (dE Γ (dB B u v ω)) =
        1 + ∑ k, c k * X u x ω k * Real.exp (noise Γ B ω v k - noise Γ B ω u k) := by
      simp only [Wp, hpos, dE_dB_eq]
    rw [e1, e2, hst, intervalIntegral.integral_of_le huv']
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    simp only [ψ1, psi, Wp, hpos, dEt]
  -- (f)-(h)
  have hint1 : ∫ ω, (F (Vp c (X v x ω)) - F (Wp c (X u x ω) (dE Γ (dB B u v ω)))) ∂P =
      ∫ r, ∫ ω, ψ1 (r, ω) ∂P ∂μr := by
    rw [integral_congr_ae hD1]
    exact (integral_integral_swap (f := fun r ω => ψ1 (r, ω)) hψ1I).symm
  have hint0 : ∫ r in (u:ℝ)..(v:ℝ), (∫ ω, psi F1 a Γ c (X r.toNNReal x ω) 0 ∂P) =
      ∫ r, ∫ ω, ψ0 (r, ω) ∂P ∂μr := by
    rw [intervalIntegral.integral_of_le huv']
  rw [hint1, hint0, ← integral_sub hψ1I.integral_prod_left hψ0I.integral_prod_left]
  have hbd : ∀ᵐ r ∂μr, ‖∫ ω, ψ1 (r, ω) ∂P - ∫ ω, ψ0 (r, ω) ∂P‖ ≤ K := by
    filter_upwards [hψ1I.prod_right_ae, hψ0I.prod_right_ae, ae_restrict_mem measurableSet_Ioc]
      with r h1 h0 hr
    rw [← integral_sub h1 h0, Real.norm_eq_abs]
    calc |∫ ω, (ψ1 (r, ω) - ψ0 (r, ω)) ∂P| ≤ ∫ ω, |ψ1 (r, ω) - ψ0 (r, ω)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, q (r, ω) ∂P := integral_mono (h1.sub h0).abs (hqsec r hr).1 fun ω => hψ01 _
      _ ≤ K := (hqsec r hr).2
  have := norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [hμr, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  rw [hK, NNReal.coe_sub huv.le]
end Prob


/-! ## Part 7: the Dynkin formula -/

lemma riemann_unif {g : ℝ → ℝ} (hg : Continuous g) {s t : ℝ} (hst : s < t) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ N : ℕ, 0 < N → (t - s) / N < δ →
      |∑ i ∈ Finset.range N, (t - s) / N * g (s + i * ((t - s) / N)) - ∫ r in s..t, g r| ≤
        (t - s) * η := by
  have huc := (isCompact_Icc (a := s) (b := t)).uniformContinuousOn_of_continuous
    hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδg⟩ := huc η hη
  refine ⟨δ, hδ, fun N hN hNδ => ?_⟩
  set h := (t - s) / N with hh
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hh0 : 0 < h := div_pos (by linarith) hN'
  let tp : ℕ → ℝ := fun i => s + i * h
  have htN : tp N = t := by simp only [tp, hh]; field_simp; ring
  have ht0 : tp 0 = s := by simp [tp]
  have hII : ∀ i < N, IntervalIntegrable g volume (tp i) (tp (i + 1)) :=
    fun i _ => hg.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hII
  rw [ht0, htN] at hsum
  rw [← hsum, ← Finset.sum_sub_distrib]
  have hstep : ∀ i ∈ Finset.range N,
      |h * g (s + i * h) - ∫ r in tp i..tp (i + 1), g r| ≤ h * η := by
    intro i hi
    have hi' : i < N := Finset.mem_range.1 hi
    have hlen : tp (i + 1) - tp i = h := by simp only [tp]; push_cast; ring
    have hle : tp i ≤ tp (i + 1) := by linarith
    have hconst : ∫ r in tp i..tp (i + 1), g (s + i * h) = h * g (s + i * h) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hg.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := tp i) (b := tp (i + 1))
      (C := η) (f := fun r => g (s + i * h) - g r) ?_
    · rw [Real.norm_eq_abs, hlen, abs_of_pos hh0] at this; linarith
    · intro r hr
      rw [Set.uIoc_of_le hle] at hr
      have hti : tp i ∈ Set.Icc s t := by
        constructor
        · simp only [tp]; have : (0:ℝ) ≤ i * h := by positivity
          linarith
        · have : tp (i + 1) ≤ t := by
            rw [← htN]; simp only [tp]
            have : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi'
            nlinarith
          linarith
      have hr' : r ∈ Set.Icc s t := by
        constructor
        · linarith [hti.1, hr.1]
        · have : tp (i + 1) ≤ t := by
            rw [← htN]; simp only [tp]
            have : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi'
            nlinarith
          linarith [hr.2]
      have hd : dist (tp i) r < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.1])]
        linarith [hr.2, hlen]
      have := hδg _ hti _ hr' hd
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact this.le
  calc |∑ i ∈ Finset.range N, (h * g (s + i * h) - ∫ r in tp i..tp (i + 1), g r)|
      ≤ ∑ i ∈ Finset.range N, |h * g (s + i * h) - ∫ r in tp i..tp (i + 1), g r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, h * η := Finset.sum_le_sum hstep
    _ = (t - s) * η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh]; field_simp

section Dynkin

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State n → Ω → State n} {c : Fin n → ℝ} {F F1 F2 F3 : ℝ → ℝ} {C : ℝ}

lemma continuous_psi_zero (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) :
    Continuous fun ξ : State n => psi F1 a Γ c ξ 0 := by
  unfold psi
  have h1 : Continuous fun ξ : State n => F1 (Wp c ξ 0) := by
    refine comp_continuous_of_ge_one (fun w hw => hF.contAt1 hw) ?_ (fun ξ => one_le_Wp hc ξ 0)
    have := (continuous_Wp (c := c) (n := n)).comp
      (continuous_id.prodMk (continuous_const (y := (0 : Fin n → ℝ))))
    exact this
  have hl : ∀ k, Continuous fun ξ : State n => logDrift a Γ (pos ξ) k := fun k => by
    have := (continuous_logDrift a Γ k).comp (continuous_pos (n := n)); exact this
  have hp : ∀ k, Continuous fun ξ : State n => pos ξ k := fun k => by
    have := (continuous_apply k).comp (continuous_pos (n := n)); exact this
  refine h1.mul ?_
  fun_prop

lemma continuous_L2 (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) :
    Continuous fun ξ : State n => L2 F1 F2 Γ c ξ := by
  unfold L2 Lq Ld
  have h1 : Continuous fun ξ : State n => F1 (Vp c ξ) :=
    comp_continuous_of_ge_one (fun w hw => hF.contAt1 hw) continuous_Vp (one_le_Vp hc)
  have h2 : Continuous fun ξ : State n => F2 (Vp c ξ) :=
    comp_continuous_of_ge_one (fun w hw => hF.contAt2 hw) continuous_Vp (one_le_Vp hc)
  have hp : ∀ k, Continuous fun ξ : State n => pos ξ k := fun k => by
    have := (continuous_apply k).comp (continuous_pos (n := n)); exact this
  refine ((h2.mul ?_).add (h1.mul ?_)).div_const 2
  · exact continuous_finsetSum _ fun l _ => (continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (hp k)).mul continuous_const).pow 2
  · exact continuous_finsetSum _ fun k _ => (continuous_const.mul (hp k)).mul continuous_const

lemma continuous_F_Vp (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) :
    Continuous fun ξ : State n => F (Vp c ξ) :=
  comp_continuous_of_ge_one (fun _ hw => hF.contAt0 hw) continuous_Vp (one_le_Vp hc)

/- Continuity in time of the expectation of a bounded continuous functional. -/
lemma continuous_expect (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X)
    {x : State n} (hx : x ∈ closedOrthant n) {G : State n → ℝ} (hG : Continuous G) {K : ℝ}
    (hGb : ∀ ξ, |G ξ| ≤ K) :
    Continuous fun r : ℝ => ∫ ω, G (X r.toNNReal x ω) ∂P := by
  refine continuous_of_dominated (bound := fun _ => K) (fun r => ?_) (fun r => ?_)
    (integrable_const K) ?_
  · exact (hG.measurable.comp (measurable_Xt hX _ x)).aestronglyMeasurable
  · exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hGb _
  · filter_upwards [ae_good hB hX hx] with ω ⟨_, hsol⟩
    exact hG.comp (hsol.1.comp continuous_real_toNNReal)

end Dynkin

section Dynkin2

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State n → Ω → State n} {c : Fin n → ℝ} {F F1 F2 F3 : ℝ → ℝ} {C : ℝ}

lemma integrable_F_Vp (hX : IsFoodChain P a Γ B X) (hF : GoodF F F1 F2 F3 C)
    (hc : ∀ k, 0 ≤ c k) (t : ℝ≥0) (x : State n) :
    Integrable (fun ω => F (Vp c (X t x ω))) P := by
  refine (integrable_const C).mono' ?_ (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact abs_F_Vp_le hF hc _)
  have := (continuous_F_Vp hF hc).measurable.comp (measurable_Xt hX t x)
  exact this.aestronglyMeasurable

lemma integrable_F_Wp (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X)
    (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) (u v : ℝ≥0) (x : State n) :
    Integrable (fun ω => F (Wp c (X u x ω) (dE Γ (dB B u v ω)))) P := by
  refine (integrable_const C).mono' ?_ (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact abs_F_Wp_le hF hc _ _)
  have hpair : AEMeasurable (fun ω => (X u x ω, dE Γ (dB B u v ω))) P :=
    (measurable_Xt hX u x).aemeasurable.prodMk
      ((show Continuous (dE (n := n) Γ) by unfold dE; fun_prop).measurable.comp_aemeasurable
        (aemeasurable_dB hB u v))
  have := (hF.m0.comp (continuous_Wp (c := c) (n := n)).measurable).comp_aemeasurable hpair
  exact this.aestronglyMeasurable

/- One step of the partition, in real time. -/
theorem step_bound (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (flow : State n → (ℝ≥0 → Fin n → ℝ) → ℝ≥0 → State n)
    (hmeas : ∀ t : ℝ≥0, ∃ D : Set ℝ≥0, D.Countable ∧ D ⊆ Set.Icc 0 t ∧
      ∃ G : State n × (D → (Fin n → ℝ)) → State n, Measurable G ∧
        ∀ x w, flow x w t = G (x, fun d => w d))
    (hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
      ∀ t, flow x w t = y t)
    (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) {Cβ : ℝ} (hCβ : 0 ≤ Cβ)
    (hβ : ∀ ξ ∈ closedOrthant n, ∀ k, |logDrift a Γ ξ k| ≤ Cβ * (1 + ∑ k, c k * ξ k))
    {x : State n} (hx : x ∈ closedOrthant n) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ < t₂)
    (hh : t₂ - t₁ ≤ 1) :
    |(∫ ω, F (Vp c (X t₂.toNNReal x ω)) ∂P) - (∫ ω, F (Vp c (X t₁.toNNReal x ω)) ∂P) -
        (∫ r in t₁..t₂, ∫ ω, psi F1 a Γ c (X r.toNNReal x ω) 0 ∂P) -
        (t₂ - t₁) * ∫ ω, L2 F1 F2 Γ c (X t₁.toNNReal x ω) ∂P| ≤
      (2 * C * Cβ * K1 Γ + 5 * C / 6 * K3 Γ) * (t₂ - t₁) * Real.sqrt (t₂ - t₁) := by
  set u := t₁.toNNReal with hu
  set v := t₂.toNNReal with hv
  have hu' : (u : ℝ) = t₁ := Real.coe_toNNReal _ h1
  have hv' : (v : ℝ) = t₂ := Real.coe_toNNReal _ (by linarith)
  have huv : u < v := by rw [← NNReal.coe_lt_coe, hu', hv']; exact h12
  have hvu : ((v - u : ℝ≥0) : ℝ) = t₂ - t₁ := by rw [NNReal.coe_sub huv.le, hu', hv']
  have hvu1 : v - u ≤ 1 := by rw [← NNReal.coe_le_coe, hvu]; simpa using hh
  have hD1 := D1_bound hB hBindep hX hF hc hCβ hβ hx huv hvu1
  have hD2 := D2_bound hB hBindep hX flow hmeas hid hF hc hx huv
  rw [hvu, hu', hv'] at hD1
  rw [hvu] at hD2
  have hsplit : (∫ ω, F (Vp c (X v x ω)) ∂P) - (∫ ω, F (Vp c (X u x ω)) ∂P) =
      (∫ ω, (F (Vp c (X v x ω)) - F (Wp c (X u x ω) (dE Γ (dB B u v ω)))) ∂P) +
        ∫ ω, (F (Wp c (X u x ω) (dE Γ (dB B u v ω))) - F (Vp c (X u x ω))) ∂P := by
    rw [integral_sub (integrable_F_Vp hX hF hc v x) (integrable_F_Wp hB hX hF hc u v x),
      integral_sub (integrable_F_Wp hB hX hF hc u v x) (integrable_F_Vp hX hF hc u x)]
    ring
  rw [hsplit]
  have hsq : Real.sqrt (t₂ - t₁) ^ 3 = (t₂ - t₁) * Real.sqrt (t₂ - t₁) := by
    rw [pow_succ, Real.sq_sqrt (by linarith)]
  rw [hsq] at hD2
  have hK3 : 0 ≤ K3 Γ := by unfold K3; positivity
  calc _ ≤ |(∫ ω, (F (Vp c (X v x ω)) - F (Wp c (X u x ω) (dE Γ (dB B u v ω)))) ∂P) -
          ∫ r in t₁..t₂, ∫ ω, psi F1 a Γ c (X r.toNNReal x ω) 0 ∂P| +
        |(∫ ω, (F (Wp c (X u x ω) (dE Γ (dB B u v ω))) - F (Vp c (X u x ω))) ∂P) -
          (t₂ - t₁) * ∫ ω, L2 F1 F2 Γ c (X u x ω) ∂P| := by
        refine le_trans (le_of_eq ?_) (abs_add_le _ _); congr 1; ring
    _ ≤ 2 * C * Cβ * K1 Γ * Real.sqrt (t₂ - t₁) * (t₂ - t₁) +
        5 * C / 6 * (K3 Γ * ((t₂ - t₁) * Real.sqrt (t₂ - t₁))) := add_le_add hD1 hD2
    _ = _ := by ring

end Dynkin2

section Dynkin3

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State n → Ω → State n} {c : Fin n → ℝ} {F F1 F2 F3 : ℝ → ℝ} {C : ℝ}

/- **Dynkin's formula** for the clamped Lyapunov functional. -/
theorem dynkin (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (flow : State n → (ℝ≥0 → Fin n → ℝ) → ℝ≥0 → State n)
    (hmeas : ∀ t : ℝ≥0, ∃ D : Set ℝ≥0, D.Countable ∧ D ⊆ Set.Icc 0 t ∧
      ∃ G : State n × (D → (Fin n → ℝ)) → State n, Measurable G ∧
        ∀ x w, flow x w t = G (x, fun d => w d))
    (hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
      ∀ t, flow x w t = y t)
    (hF : GoodF F F1 F2 F3 C) (hc : ∀ k, 0 ≤ c k) {Cβ : ℝ} (hCβ : 0 ≤ Cβ)
    (hβ : ∀ ξ ∈ closedOrthant n, ∀ k, |logDrift a Γ ξ k| ≤ Cβ * (1 + ∑ k, c k * ξ k))
    {x : State n} (hx : x ∈ closedOrthant n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ ω, F (Vp c (X t.toNNReal x ω)) ∂P) - (∫ ω, F (Vp c (X s.toNNReal x ω)) ∂P) =
      ∫ r in s..t, ((∫ ω, psi F1 a Γ c (X r.toNNReal x ω) 0 ∂P) +
        ∫ ω, L2 F1 F2 Γ c (X r.toNNReal x ω) ∂P) := by
  set m1 : ℝ → ℝ := fun r => ∫ ω, psi F1 a Γ c (X r.toNNReal x ω) 0 ∂P with hm1
  set m2 : ℝ → ℝ := fun r => ∫ ω, L2 F1 F2 Γ c (X r.toNNReal x ω) ∂P with hm2
  set mΦ : ℝ → ℝ := fun r => ∫ ω, F (Vp c (X r.toNNReal x ω)) ∂P with hmΦ
  have hC := hF.C_nonneg
  have hm1c : Continuous m1 :=
    continuous_expect hB hX hx (continuous_psi_zero hF hc) (abs_psi_zero_le hF hc hCβ hβ)
  have hm2c : Continuous m2 :=
    continuous_expect hB hX hx (continuous_L2 hF hc) (abs_L2_le hF hc)
  change mΦ t - mΦ s = ∫ r in s..t, (m1 r + m2 r)
  rcases hst.eq_or_lt with heq | hlt
  · subst heq; simp
  rw [intervalIntegral.integral_add (hm1c.intervalIntegrable _ _) (hm2c.intervalIntegrable _ _)]
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hT0 : 0 < t - s := by linarith
  set Kc := 2 * C * Cβ * K1 Γ + 5 * C / 6 * K3 Γ with hKc
  have hK1 : 0 ≤ K1 Γ := Finset.prod_nonneg fun l _ => by positivity
  have hK3 : 0 ≤ K3 Γ := by unfold K3; positivity
  have hKc0 : 0 ≤ Kc := by positivity
  obtain ⟨δ, hδ, hR⟩ := riemann_unif hm2c hlt (η := ε / (2 * (t - s))) (by positivity)
  set ρ := min (min 1 (δ / 2)) ((ε / (2 * (t - s) * (Kc + 1))) ^ 2) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min one_pos (by linarith)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t - s) / ρ)
  have hN0 : 0 < N := by
    have : (0:ℝ) < N := lt_trans (div_pos hT0 hρ0) hN
    exact_mod_cast this
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  set h := (t - s) / N with hh
  have hh0 : 0 < h := div_pos hT0 hN'
  have hhρ : h < ρ := by
    rw [hh, div_lt_iff₀ hN']
    rw [div_lt_iff₀ hρ0] at hN
    linarith
  have hh1 : h ≤ 1 := (hhρ.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hhδ : h < δ := by
    have : h < δ / 2 := lt_of_lt_of_le hhρ ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hsq : Real.sqrt h ≤ ε / (2 * (t - s) * (Kc + 1)) := by
    have : h ≤ (ε / (2 * (t - s) * (Kc + 1))) ^ 2 := hhρ.le.trans (min_le_right _ _)
    calc Real.sqrt h ≤ Real.sqrt ((ε / (2 * (t - s) * (Kc + 1))) ^ 2) := Real.sqrt_le_sqrt this
      _ = ε / (2 * (t - s) * (Kc + 1)) := Real.sqrt_sq (by positivity)
  let tp : ℕ → ℝ := fun i => s + i * h
  have htN : tp N = t := by simp only [tp, hh]; field_simp; ring
  have ht0 : tp 0 = s := by simp [tp]
  have htel : mΦ t - mΦ s = ∑ i ∈ Finset.range N, (mΦ (tp (i + 1)) - mΦ (tp i)) := by
    rw [Finset.sum_range_sub (fun i => mΦ (tp i)), htN, ht0]
  have hint : ∫ r in s..t, m1 r = ∑ i ∈ Finset.range N, ∫ r in tp i..tp (i + 1), m1 r := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hm1c.intervalIntegrable _ _),
      ht0, htN]
  have hstep : ∀ i ∈ Finset.range N,
      |mΦ (tp (i + 1)) - mΦ (tp i) - (∫ r in tp i..tp (i + 1), m1 r) - h * m2 (tp i)| ≤
        Kc * h * Real.sqrt h := by
    intro i hi
    have hlen : tp (i + 1) - tp i = h := by simp only [tp]; push_cast; ring
    have hti : 0 ≤ tp i := by simp only [tp]; positivity
    have := step_bound hB hBindep hX flow hmeas hid hF hc hCβ hβ hx hti
      (by linarith : tp i < tp (i + 1)) (by rw [hlen]; exact hh1)
    rw [hlen] at this
    simp only [hmΦ, hm1, hm2, hKc]
    exact this
  have hsum : |mΦ t - mΦ s - (∫ r in s..t, m1 r) -
      ∑ i ∈ Finset.range N, h * m2 (tp i)| ≤ (t - s) * Kc * Real.sqrt h := by
    have hEq : mΦ t - mΦ s - (∫ r in s..t, m1 r) - ∑ i ∈ Finset.range N, h * m2 (tp i) =
        ∑ i ∈ Finset.range N,
          (mΦ (tp (i + 1)) - mΦ (tp i) - (∫ r in tp i..tp (i + 1), m1 r) - h * m2 (tp i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      linarith [htel, hint]
    rw [hEq]
    calc _ ≤ ∑ i ∈ Finset.range N,
          |mΦ (tp (i + 1)) - mΦ (tp i) - (∫ r in tp i..tp (i + 1), m1 r) - h * m2 (tp i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, Kc * h * Real.sqrt h := Finset.sum_le_sum hstep
      _ = (t - s) * Kc * Real.sqrt h := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh]; field_simp
  have hR' := hR N hN0 hhδ
  rw [Real.dist_eq]
  have e1 : (t - s) * Kc * Real.sqrt h ≤ ε / 2 := by
    calc (t - s) * Kc * Real.sqrt h ≤ (t - s) * (Kc + 1) * Real.sqrt h := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left (by linarith) hT0.le
      _ ≤ (t - s) * (Kc + 1) * (ε / (2 * (t - s) * (Kc + 1))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ε / 2 := by field_simp
  have e2 : (t - s) * (ε / (2 * (t - s))) = ε / 2 := by field_simp
  have hR'' : |∑ i ∈ Finset.range N, h * m2 (tp i) - ∫ r in s..t, m2 r| ≤ ε / 2 := by
    rw [← e2]; exact hR'
  calc |mΦ t - mΦ s - ((∫ r in s..t, m1 r) + ∫ r in s..t, m2 r)|
      ≤ |mΦ t - mΦ s - (∫ r in s..t, m1 r) - ∑ i ∈ Finset.range N, h * m2 (tp i)| +
        |∑ i ∈ Finset.range N, h * m2 (tp i) - ∫ r in s..t, m2 r| := by
        refine le_trans (le_of_eq ?_) (abs_add_le _ _); congr 1; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add (hsum.trans e1) hR''
    _ = ε := by ring

end Dynkin3


/-! ## Part 8: the food-chain Lyapunov weights and drift bounds -/

section Weights

variable {n : ℕ}

def cw (a : Coefficients n) : ℕ → ℝ
  | 0 => 1
  | k + 1 => cw a k * coordinate a.attack k / coordinate a.efficiency (k + 1)

def cc (a : Coefficients n) : Fin n → ℝ := fun k => cw a k.val

lemma coordinate_fin (x : State n) (k : Fin n) : coordinate x k.val = x k := by
  simp [coordinate, k.isLt]

lemma coordinate_ge (x : State n) {m : ℕ} (h : n ≤ m) : coordinate x m = 0 := by
  simp [coordinate, not_lt.2 h]

variable {a : Coefficients n}

lemma attack_coord_pos (ha : a.Positive) {m : ℕ} (hm : m + 1 < n) :
    0 < coordinate a.attack m := by
  have := ha.2.2.2.1 ⟨m, by omega⟩ (by simpa using hm)
  rwa [show m = (⟨m, by omega⟩ : Fin n).val from rfl, coordinate_fin]

lemma eff_coord_pos (ha : a.Positive) {m : ℕ} (hm : m + 1 < n) :
    0 < coordinate a.efficiency (m + 1) := by
  have := ha.2.2.1 ⟨m + 1, hm⟩ (by simp)
  rwa [show m + 1 = (⟨m + 1, hm⟩ : Fin n).val from rfl, coordinate_fin]

lemma cw_pos (ha : a.Positive) : ∀ m, m < n → 0 < cw a m
  | 0, _ => by simp [cw]
  | m + 1, h => by
    simp only [cw]
    have h1 := cw_pos ha m (by omega)
    have h2 := attack_coord_pos ha h
    have h3 := eff_coord_pos ha h
    positivity

lemma cc_pos (ha : a.Positive) (k : Fin n) : 0 < cc a k := cw_pos ha k.val k.isLt

lemma cw_rel (ha : a.Positive) {j : ℕ} (hj : j + 1 < n) :
    cw a (j + 1) * coordinate a.efficiency (j + 1) = cw a j * coordinate a.attack j := by
  have h3 := eff_coord_pos ha hj
  simp only [cw]; field_simp

lemma telescope (N : ℕ) (f e α ξ : ℕ → ℝ) (hrel : ∀ j, j + 1 < N → f (j + 1) * e
    (j + 1) = f j * α j)
    (hξ : ξ N = 0) :
    ∑ k ∈ Finset.range N, f k * ξ k * (if k = 0 then 0 else e k * ξ (k - 1)) =
      ∑ k ∈ Finset.range N, f k * ξ k * (α k * ξ (k + 1)) := by
  rcases N with _ | m
  · simp
  rw [Finset.sum_range_succ', Finset.sum_range_succ, hξ]
  simp only [ite_true, mul_zero, add_zero, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ite_false]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k + 1 < m + 1 := by simp at hk; omega
  have := hrel k hk'
  calc f (k + 1) * ξ (k + 1) * (e (k + 1) * ξ k) = (f (k + 1) * e (k + 1)) * ξ (k + 1) * ξ k := by
        ring
    _ = f k * ξ k * (α k * ξ (k + 1)) := by rw [this]; ring

lemma covariance_diag (Γ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    noiseVariance Γ k.val = ∑ l, Γ l k ^ 2 := by
  simp only [noiseVariance, coordinate_fin, WantedExt.Biology.StochasticFoodChainWanted.covariance,
    Matrix.mul_apply, Matrix.transpose_apply, sq]

lemma logDrift_add (Γ : Matrix (Fin n) (Fin n) ℝ) (ξ : State n) (k : Fin n) :
    logDrift a Γ ξ k + (∑ l, Γ l k ^ 2) / 2 =
      (if k.val = 0 then coordinate a.rates 0 - a.selfLimitation * ξ k else -a.rates k) -
        a.attack k * coordinate ξ (k.val + 1) +
        (if k.val = 0 then 0 else a.efficiency k * coordinate ξ (k.val - 1)) := by
  rw [← covariance_diag]
  simp only [logDrift, correctedGrowth, preyGrowth, predatorDeath]
  by_cases hk : k.val = 0
  · simp only [hk, ite_true]
    ring
  · simp only [hk, ite_false, coordinate_fin]; ring

/- **Cancellation of the interaction terms.** -/
lemma drift_identity (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) (ξ : State n) :
    ∑ k, cc a k * ξ k * (logDrift a Γ ξ k + (∑ l, Γ l k ^ 2) / 2) =
      ∑ k, cc a k * ξ k *
        (if k.val = 0 then coordinate a.rates 0 - a.selfLimitation * ξ k else -a.rates k) := by
  simp only [logDrift_add]
  have hsplit : ∀ k : Fin n, cc a k * ξ k *
      ((if k.val = 0 then coordinate a.rates 0 - a.selfLimitation * ξ k else -a.rates k) -
        a.attack k * coordinate ξ (k.val + 1) +
        (if k.val = 0 then 0 else a.efficiency k * coordinate ξ (k.val - 1))) =
      cc a k * ξ k *
        (if k.val = 0 then coordinate a.rates 0 - a.selfLimitation * ξ k else -a.rates k) -
      cc a k * ξ k * (a.attack k * coordinate ξ (k.val + 1)) +
      cc a k * ξ k * (if k.val = 0 then 0 else a.efficiency k * coordinate ξ (k.val - 1)) :=
    fun k => by ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hA : ∑ k : Fin n, cc a k * ξ k * (a.attack k * coordinate ξ (k.val + 1)) =
      ∑ m ∈ Finset.range n, cw a m * coordinate ξ m * (coordinate a.attack m * coordinate ξ
          (m + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]; simp only [cc, coordinate_fin]
  have hE : ∑ k : Fin n, cc a k * ξ k *
      (if k.val = 0 then 0 else a.efficiency k * coordinate ξ (k.val - 1)) =
      ∑ m ∈ Finset.range n, cw a m * coordinate ξ m *
        (if m = 0 then 0 else coordinate a.efficiency m * coordinate ξ (m - 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => cw a m * coordinate ξ m *
        (if m = 0 then 0 else coordinate a.efficiency m * coordinate ξ (m - 1)))]
    simp only [cc, coordinate_fin]
  rw [hA, hE, telescope n (cw a) (coordinate a.efficiency) (coordinate a.attack) (coordinate ξ)
    (fun j hj => cw_rel ha hj) (coordinate_ge ξ le_rfl)]
  ring

def rmin (a : Coefficients n) : ℝ := 1 / (1 + ∑ k, 1 / a.rates k)

lemma rmin_pos (ha : a.Positive) : 0 < rmin a := by
  unfold rmin
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (one_div_pos.2 (ha.2.1 k)).le
  exact div_pos one_pos (by linarith)

lemma rmin_le (ha : a.Positive) (k : Fin n) : rmin a ≤ a.rates k := by
  unfold rmin
  have hk := ha.2.1 k
  have hs : 1 / a.rates k ≤ ∑ j, 1 / a.rates j :=
    Finset.single_le_sum (f := fun j => 1 / a.rates j)
      (fun j _ => (one_div_pos.2 (ha.2.1 j)).le) (Finset.mem_univ k)
  have hpos : 0 < 1 + ∑ j, 1 / a.rates j := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (one_div_pos.2 (ha.2.1 j)).le
    linarith
  rw [div_le_iff₀ hpos]
  have : a.rates k * (1 / a.rates k) = 1 := by field_simp
  nlinarith

/- The constant `A` of the drift bound `D ≤ A - γ V`. -/
def Adr0 (a : Coefficients n) : ℝ :=
  (coordinate a.rates 0 + rmin a) ^ 2 / (4 * a.selfLimitation) + rmin a

lemma drift_bound (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) {ξ : State n}
    (hξ : ξ ∈ closedOrthant n) :
    ∑ k, cc a k * ξ k * (logDrift a Γ ξ k + (∑ l, Γ l k ^ 2) / 2) ≤
      Adr0 a - rmin a * (1 + ∑ k, cc a k * ξ k) := by
  rw [drift_identity ha]
  set γ := rmin a
  set s := a.selfLimitation
  have hs : 0 < s := ha.1
  have hγ := rmin_pos ha
  set A0 := (coordinate a.rates 0 + γ) ^ 2 / (4 * s)
  have hA0 : 0 ≤ A0 := by positivity
  have hterm : ∀ k : Fin n, cc a k * ξ k *
      (if k.val = 0 then coordinate a.rates 0 - s * ξ k else -a.rates k) ≤
      (if k.val = 0 then A0 else 0) - γ * (cc a k * ξ k) := by
    intro k
    have hcx : 0 ≤ cc a k * ξ k := mul_nonneg (cc_pos ha k).le (hξ k)
    by_cases hk : k.val = 0
    · simp only [hk, ite_true]
      have hc1 : cc a k = 1 := by simp [cc, hk, cw]
      rw [hc1]
      have hsq : s * (ξ k - (coordinate a.rates 0 + γ) / (2 * s)) ^ 2 =
          s * ξ k ^ 2 - (coordinate a.rates 0 + γ) * ξ k + A0 := by
        simp only [A0]; field_simp; ring
      nlinarith [mul_nonneg hs.le (sq_nonneg (ξ k - (coordinate a.rates 0 + γ) / (2 * s)))]
    · simp only [hk, ite_false]
      have := rmin_le ha k
      nlinarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hite : ∑ k : Fin n, (if k.val = 0 then A0 else 0) ≤ A0 := by
    have h := Fin.sum_univ_eq_sum_range (fun m => if m = 0 then A0 else 0) n
    rw [h, Finset.sum_ite_eq']
    split_ifs <;> linarith
  simp only [Adr0]
  linarith

def cmin (a : Coefficients n) : ℝ := 1 / (1 + ∑ k, 1 / cc a k)

lemma cmin_pos (ha : a.Positive) : 0 < cmin a := by
  unfold cmin
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (one_div_pos.2 (cc_pos ha k)).le
  exact div_pos one_pos (by linarith)

lemma cmin_le (ha : a.Positive) (k : Fin n) : cmin a ≤ cc a k := by
  unfold cmin
  have hk := cc_pos ha k
  have hs : 1 / cc a k ≤ ∑ j, 1 / cc a j :=
    Finset.single_le_sum (f := fun j => 1 / cc a j)
      (fun j _ => (one_div_pos.2 (cc_pos ha j)).le) (Finset.mem_univ k)
  have hpos : 0 < 1 + ∑ j, 1 / cc a j := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (one_div_pos.2 (cc_pos ha j)).le
    linarith
  rw [div_le_iff₀ hpos]
  have : cc a k * (1 / cc a k) = 1 := by field_simp
  nlinarith

lemma sum_le_cmin (ha : a.Positive) {ξ : State n} (hξ : ξ ∈ closedOrthant n) :
    ∑ k, ξ k ≤ (1 / cmin a) * ∑ k, cc a k * ξ k := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := cmin_le ha k
  have h2 := cmin_pos ha
  calc ξ k = (1 / cmin a) * (cmin a * ξ k) := by field_simp
    _ ≤ (1 / cmin a) * (cc a k * ξ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hξ k)) (by positivity)

end Weights

section Gen

variable {n : ℕ} {a : Coefficients n}

lemma abs_coordinate_le {ξ : State n} (hξ : ξ ∈ closedOrthant n) (m : ℕ) :
    |coordinate ξ m| ≤ ∑ k, ξ k := by
  unfold coordinate
  split_ifs with h
  · rw [abs_of_nonneg (hξ _)]
    exact Finset.single_le_sum (f := fun k => ξ k) (fun k _ => hξ k) (Finset.mem_univ _)
  · simp only [abs_zero]; exact Finset.sum_nonneg fun k _ => hξ k

lemma logDrift_bound (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Cβ, 0 ≤ Cβ ∧ ∀ ξ ∈ closedOrthant n, ∀ k,
      |logDrift a Γ ξ k| ≤ Cβ * (1 + ∑ k, cc a k * ξ k) := by
  set G0 := ∑ k : Fin n, |correctedGrowth a Γ k.val|
  set G1 := ∑ k : Fin n, (|a.attack k| + |a.efficiency k|) + |a.selfLimitation|
  have hcm := cmin_pos ha
  have hG0 : 0 ≤ G0 := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hG1 : 0 ≤ G1 := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
      add_nonneg (abs_nonneg (a.attack k)) (abs_nonneg (a.efficiency k))
    have := abs_nonneg a.selfLimitation
    linarith
  refine ⟨G0 + G1 * (1 / cmin a), by positivity, fun ξ hξ k => ?_⟩
  set S := ∑ k, ξ k
  set T := ∑ k, cc a k * ξ k
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hξ k
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (cc_pos ha k).le (hξ k)
  have hST : S ≤ 1 / cmin a * T := sum_le_cmin ha hξ
  have hcg : |correctedGrowth a Γ k.val| ≤ G0 :=
    Finset.single_le_sum (f := fun k : Fin n => |correctedGrowth a Γ k.val|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  have hae : |a.attack k| + |a.efficiency k| ≤ ∑ k : Fin n, (|a.attack k| + |a.efficiency k|) :=
    Finset.single_le_sum (f := fun k : Fin n => |a.attack k| + |a.efficiency k|)
      (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
  have hc1 := abs_coordinate_le hξ (k.val + 1)
  have hc2 := abs_coordinate_le hξ (k.val - 1)
  have hxk : |ξ k| ≤ S := by
    rw [abs_of_nonneg (hξ k)]
    exact Finset.single_le_sum (f := fun k => ξ k) (fun k _ => hξ k) (Finset.mem_univ _)
  have hb : |logDrift a Γ ξ k| ≤ G0 + G1 * S := by
    unfold logDrift
    have e1 : |a.attack k * coordinate ξ (k.val + 1)| ≤ |a.attack k| * S := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
    have e2 : |(if k.val = 0 then -a.selfLimitation * ξ k
        else a.efficiency k * coordinate ξ (k.val - 1))| ≤
        (|a.selfLimitation| + |a.efficiency k|) * S := by
      split_ifs
      · rw [abs_mul, abs_neg]
        calc |a.selfLimitation| * |ξ k| ≤ |a.selfLimitation| * S :=
              mul_le_mul_of_nonneg_left hxk (abs_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (a.efficiency k)]) hS0
      · rw [abs_mul]
        calc |a.efficiency k| * |coordinate ξ (k.val - 1)| ≤ |a.efficiency k| * S :=
              mul_le_mul_of_nonneg_left hc2 (abs_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a.selfLimitation]) hS0
    have := abs_add_le (correctedGrowth a Γ k.val - a.attack k * coordinate ξ (k.val + 1))
      (if k.val = 0 then -a.selfLimitation * ξ k else a.efficiency k * coordinate ξ (k.val - 1))
    have := abs_sub (correctedGrowth a Γ k.val) (a.attack k * coordinate ξ (k.val + 1))
    have h3 : (|a.attack k| + (|a.selfLimitation| + |a.efficiency k|)) * S ≤ G1 * S :=
      mul_le_mul_of_nonneg_right (by linarith) hS0
    nlinarith
  calc |logDrift a Γ ξ k| ≤ G0 + G1 * S := hb
    _ ≤ G0 + G1 * (1 / cmin a * T) := by gcongr
    _ ≤ (G0 + G1 * (1 / cmin a)) * (1 + T) := by
        have : 0 ≤ G1 * (1 / cmin a) := by positivity
        nlinarith

lemma Lq_le {c : Fin n → ℝ} (hc : ∀ k, 0 ≤ c k) (Γ : Matrix (Fin n) (Fin n) ℝ) (ξ : State n) :
    0 ≤ Lq Γ c ξ ∧ Lq Γ c ξ ≤ SG Γ * Vp c ξ ^ 2 := by
  refine ⟨Finset.sum_nonneg fun l _ => sq_nonneg _, ?_⟩
  simp only [Lq, SG]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  calc (∑ k, c k * pos ξ k * Γ l k) ^ 2 = |∑ k, c k * pos ξ k * Γ l k| ^ 2 := (sq_abs _).symm
    _ ≤ (gw Γ l * Vp c ξ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_A_Γ_le hc ξ l) 2
    _ = gw Γ l ^ 2 * Vp c ξ ^ 2 := by ring

lemma Adr0_pos (ha : a.Positive) : 0 < Adr0 a := by
  unfold Adr0
  have := rmin_pos ha
  have := ha.1
  positivity

/- **The generator inequality for the truncated power of the Lyapunov function.** -/
lemma gen_total (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) {M p : ℝ} (hM : 1 ≤ M)
    (hp1 : 1 ≤ p) (hσ : (p - 1) * SG Γ ≤ rmin a) (ξ : State n) :
    psi (tF1 M p) a Γ (cc a) ξ 0 + L2 (tF1 M p) (tF2 M p) Γ (cc a) ξ ≤
      p * Adr0 a * (max 1 (4 * Adr0 a / rmin a)) ^ p -
        p * rmin a / 4 * tG M p (Vp (cc a) ξ) := by
  have hc : ∀ k, 0 ≤ cc a k := fun k => (cc_pos ha k).le
  set η := pos ξ
  have hη : η ∈ closedOrthant n := pos_mem ξ
  set V := Vp (cc a) ξ
  have hV : 1 ≤ V := one_le_Vp hc ξ
  have hVη : V = 1 + ∑ k, cc a k * η k := rfl
  set D := ∑ k, cc a k * η k * (logDrift a Γ η k + (∑ l, Γ l k ^ 2) / 2)
  have hD : D ≤ Adr0 a - rmin a * V := by rw [hVη]; exact drift_bound ha Γ hη
  have hQ := Lq_le hc Γ ξ
  have hSG : 0 ≤ SG Γ := Finset.sum_nonneg fun l _ => sq_nonneg _
  have key := gen_bound (M := M) (p := p) (A := Adr0 a) (γ := rmin a) (σb := SG Γ) (w := V)
    (D := D) (Q := Lq Γ (cc a) ξ) hM hp1 (Adr0_pos ha) (rmin_pos ha) hσ hV hD hQ.1 hQ.2
  have hexp : psi (tF1 M p) a Γ (cc a) ξ 0 + L2 (tF1 M p) (tF2 M p) Γ (cc a) ξ =
      tF1 M p V * D + tF2 M p V / 2 * Lq Γ (cc a) ξ := by
    simp only [psi, L2, Wp_zero, Pi.zero_apply, Real.exp_zero, mul_one, Ld, D]
    have : ∑ k, cc a k * η k * (logDrift a Γ η k + (∑ l, Γ l k ^ 2) / 2) =
        ∑ k, cc a k * η k * logDrift a Γ η k + (∑ k, cc a k * η k * ∑ l, Γ l k ^ 2) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  rw [hexp]; exact key

end Gen


/-! ## Part 9: Gronwall and the limit of the truncations -/

/- **A Gronwall-type lemma.** -/
lemma gronwall_sup {m : ℝ → ℝ} {C₁ γ₁ : ℝ} (hγ : 0 < γ₁) (hC : 0 ≤ C₁) (hm0 : ∀ r, 0 ≤ m r)
    (hint : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable m volume a b)
    (h : ∀ s t, 0 ≤ s → s ≤ t → m t + γ₁ * ∫ r in s..t, m r ≤ m s + C₁ * (t - s))
    {t : ℝ} (ht : 0 ≤ t) : m t ≤ max (m 0) (C₁ / γ₁) := by
  set K := max (m 0) (C₁ / γ₁)
  set S : Set ℝ := {u | u ∈ Set.Icc 0 t ∧ m u ≤ K}
  have h0S : (0:ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, le_max_left _ _⟩
  have hbdd : BddAbove S := ⟨t, fun u hu => hu.1.2⟩
  set s₀ := sSup S
  have hs₀t : s₀ ≤ t := csSup_le ⟨0, h0S⟩ fun u hu => hu.1.2
  have hs₀0 : 0 ≤ s₀ := le_csSup hbdd h0S
  have hgt : ∀ r, s₀ < r → r ≤ t → C₁ / γ₁ ≤ m r := by
    intro r hr hrt
    by_contra hcon
    push Not at hcon
    have : r ∈ S := ⟨⟨by linarith, hrt⟩, le_trans hcon.le (le_max_right _ _)⟩
    exact absurd (le_csSup hbdd this) (not_le.2 hr)
  have hlow : (t - s₀) * (C₁ / γ₁) ≤ ∫ r in s₀..t, m r := by
    rw [intervalIntegral.integral_of_le hs₀t]
    have hc : ∫ r in Set.Ioc s₀ t, (C₁ / γ₁) = (t - s₀) * (C₁ / γ₁) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
        smul_eq_mul]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const (by simp))
      ((hint s₀ t hs₀0 hs₀t).1) measurableSet_Ioc fun r hr => hgt r hr.1 hr.2
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hεC : 0 < ε / (C₁ + 1) := by positivity
  obtain ⟨u, huS, hu⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
    (show s₀ - ε / (C₁ + 1) < s₀ by linarith)
  have hus : u ≤ s₀ := le_csSup hbdd huS
  have hu0 : 0 ≤ u := huS.1.1
  have hut : u ≤ t := huS.1.2
  have hkey := h u t hu0 hut
  have hsplit : ∫ r in u..t, m r = (∫ r in u..s₀, m r) + ∫ r in s₀..t, m r :=
    (intervalIntegral.integral_add_adjacent_intervals (hint u s₀ hu0 hus)
      (hint s₀ t hs₀0 hs₀t)).symm
  have hpos : 0 ≤ ∫ r in u..s₀, m r := intervalIntegral.integral_nonneg hus fun r _ => hm0 r
  have hmu : m u ≤ K := huS.2
  have e1 : γ₁ * ((t - s₀) * (C₁ / γ₁)) = C₁ * (t - s₀) := by field_simp
  have e2 : C₁ * (s₀ - u) < ε := by
    have : s₀ - u < ε / (C₁ + 1) := by linarith
    calc C₁ * (s₀ - u) ≤ C₁ * (ε / (C₁ + 1)) := mul_le_mul_of_nonneg_left this.le hC
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hlow hγ.le, mul_le_mul_of_nonneg_left hpos hγ.le]

lemma qN_props (u : ℝ) (hu : 0 ≤ u) :
    Monotone (fun N : ℕ => ((N:ℝ) + 1) / (((N:ℝ) + 1) + u)) ∧
    (∀ N : ℕ, 0 ≤ ((N:ℝ) + 1) / (((N:ℝ) + 1) + u) ∧ ((N:ℝ) + 1) / (((N:ℝ) + 1) + u) ≤ 1) ∧
    Tendsto (fun N : ℕ => ((N:ℝ) + 1) / (((N:ℝ) + 1) + u)) atTop (𝓝 1) := by
  refine ⟨fun N N' hNN' => ?_, fun N => ⟨by positivity, ?_⟩, ?_⟩
  · have h1 : (N:ℝ) ≤ N' := by exact_mod_cast hNN'
    simp only
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_le_one (by positivity)]; linarith
  · have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) u
    have h2 := this.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    simp only [Function.comp_apply]; push_cast; ring_nf

section Main

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State n → Ω → State n}

lemma tF_eq (M p w : ℝ) : tF M p w = w ^ p * (M / (M + w ^ p)) := by
  simp only [tF, tH0]; ring

lemma tG_eq (M p w : ℝ) : tG M p w = w ^ p * (M / (M + w ^ p)) ^ 2 := by
  simp only [tG, tH1, div_pow]; ring

lemma tG_bound {M p w : ℝ} (hM : 0 < M) (hw : 0 < w) : 0 ≤ tG M p w ∧ tG M p w ≤ M := by
  have hu : 0 < w ^ p := Real.rpow_pos_of_pos hw p
  have hMu : 0 < M + w ^ p := by linarith
  have e : tG M p w = M * (M / (M + w ^ p)) * (w ^ p / (M + w ^ p)) := by
    simp only [tG, tH1]; field_simp
  rw [e]
  have h1 : M / (M + w ^ p) ≤ 1 := by rw [div_le_one hMu]; linarith
  have h2 : w ^ p / (M + w ^ p) ≤ 1 := by rw [div_le_one hMu]; linarith
  have h1' : 0 ≤ M / (M + w ^ p) := by positivity
  have h2' : 0 ≤ w ^ p / (M + w ^ p) := by positivity
  refine ⟨by positivity, ?_⟩
  calc M * (M / (M + w ^ p)) * (w ^ p / (M + w ^ p)) ≤ M * 1 * 1 := by gcongr
    _ = M := by ring

lemma contAt_tG {M p : ℝ} (hM : 0 < M) {w : ℝ} (hw : 0 < w) : ContinuousAt (tG M p) w := by
  have hr : ContinuousAt (fun w : ℝ => w ^ p) w := Real.continuousAt_rpow_const w p (Or.inl hw.ne')
  have hu : 0 < w ^ p := Real.rpow_pos_of_pos hw p
  unfold tG tH1
  refine ContinuousAt.mul ?_ hr
  refine ContinuousAt.div continuousAt_const ((continuousAt_const.add hr).pow 2) ?_
  have : 0 < M + w ^ p := by linarith
  exact pow_ne_zero 2 this.ne'

/- The integrated generator inequality for one truncation level. -/
theorem int_ineq (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X)
    (flow : State n → (ℝ≥0 → Fin n → ℝ) → ℝ≥0 → State n)
    (hmeas : ∀ t : ℝ≥0, ∃ D : Set ℝ≥0, D.Countable ∧ D ⊆ Set.Icc 0 t ∧
      ∃ G : State n × (D → (Fin n → ℝ)) → State n, Measurable G ∧
        ∀ x w, flow x w t = G (x, fun d => w d))
    (hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
      ∀ t, flow x w t = y t)
    (ha : a.Positive) {M p : ℝ} (hM : 1 ≤ M) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hσ : (p - 1) * SG Γ ≤ rmin a) {x : State n} (hx : x ∈ closedOrthant n) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ ω, tF M p (Vp (cc a) (X t.toNNReal x ω)) ∂P) +
        p * rmin a / 4 * ∫ r in s..t, (∫ ω, tG M p (Vp (cc a) (X r.toNNReal x ω)) ∂P) ≤
      (∫ ω, tF M p (Vp (cc a) (X s.toNNReal x ω)) ∂P) +
        p * Adr0 a * (max 1 (4 * Adr0 a / rmin a)) ^ p * (t - s) := by
  have hc : ∀ k, 0 ≤ cc a k := fun k => (cc_pos ha k).le
  have hM0 : 0 < M := by linarith
  have hF := goodF_trunc hM hp1 hp2
  obtain ⟨Cβ, hCβ, hβ⟩ := logDrift_bound ha Γ
  set C₁ := p * Adr0 a * (max 1 (4 * Adr0 a / rmin a)) ^ p
  set γ₁ := p * rmin a / 4
  have hdyn := dynkin hB hBindep hX flow hmeas hid hF hc hCβ hβ hx hs hst
  set g : ℝ → ℝ := fun r => ∫ ω, tG M p (Vp (cc a) (X r.toNNReal x ω)) ∂P with hg
  have hGc : Continuous fun ξ : State n => tG M p (Vp (cc a) ξ) :=
    comp_continuous_of_ge_one (fun w hw => contAt_tG hM0 hw) continuous_Vp (one_le_Vp hc)
  have hGb : ∀ ξ : State n, |tG M p (Vp (cc a) ξ)| ≤ M := fun ξ => by
    have := tG_bound (p := p) hM0 (lt_of_lt_of_le one_pos (one_le_Vp hc ξ))
    rw [abs_of_nonneg this.1]; exact this.2
  have hgc : Continuous g := continuous_expect hB hX hx hGc hGb
  have hm1c := continuous_expect (P := P) hB hX hx (continuous_psi_zero (a := a) (Γ := Γ) hF hc)
    (abs_psi_zero_le hF hc hCβ hβ)
  have hm2c := continuous_expect (P := P) hB hX hx (continuous_L2 (Γ := Γ) hF hc)
    (abs_L2_le hF hc)
  have hpt : ∀ r, (∫ ω, psi (tF1 M p) a Γ (cc a) (X r.toNNReal x ω) 0 ∂P) +
      (∫ ω, L2 (tF1 M p) (tF2 M p) Γ (cc a) (X r.toNNReal x ω) ∂P) ≤ C₁ - γ₁ * g r := by
    intro r
    have hXm := measurable_Xt hX r.toNNReal x
    have hI1 : Integrable (fun ω => psi (tF1 M p) a Γ (cc a) (X r.toNNReal x ω) 0) P :=
      (integrable_const (_ * Cβ)).mono'
        ((continuous_psi_zero hF hc).measurable.comp hXm).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_psi_zero_le hF hc hCβ hβ _)
    have hI2 : Integrable (fun ω => L2 (tF1 M p) (tF2 M p) Γ (cc a) (X r.toNNReal x ω)) P :=
      (integrable_const (_ * SG Γ)).mono'
        ((continuous_L2 hF hc).measurable.comp hXm).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_L2_le hF hc _)
    have hI3 : Integrable (fun ω => tG M p (Vp (cc a) (X r.toNNReal x ω))) P :=
      (integrable_const M).mono' (hGc.measurable.comp hXm).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hGb _)
    rw [← integral_add hI1 hI2]
    have : C₁ - γ₁ * g r = ∫ ω, (C₁ - γ₁ * tG M p (Vp (cc a) (X r.toNNReal x ω))) ∂P := by
      rw [integral_sub (integrable_const _) (hI3.const_mul _), integral_const, integral_const_mul]
      simp [hg]
    rw [this]
    exact integral_mono (hI1.add hI2) ((integrable_const _).sub (hI3.const_mul _))
      fun ω => gen_total ha Γ hM hp1 hσ _
  have hmono : ∫ r in s..t, ((∫ ω, psi (tF1 M p) a Γ (cc a) (X r.toNNReal x ω) 0 ∂P) +
      ∫ ω, L2 (tF1 M p) (tF2 M p) Γ (cc a) (X r.toNNReal x ω) ∂P) ≤
      ∫ r in s..t, (C₁ - γ₁ * g r) :=
    intervalIntegral.integral_mono_on hst ((hm1c.add hm2c).intervalIntegrable _ _)
      ((continuous_const.sub (continuous_const.mul hgc)).intervalIntegrable _ _)
      fun r _ => hpt r
  have hcalc : ∫ r in s..t, (C₁ - γ₁ * g r) = C₁ * (t - s) - γ₁ * ∫ r in s..t, g r := by
    rw [intervalIntegral.integral_sub (f := fun _ => C₁) (g := fun r => γ₁ * g r)
      intervalIntegrable_const ((continuous_const.mul hgc).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]; ring
  rw [hcalc, ← hdyn] at hmono
  simp only [tF] at hmono ⊢
  linarith

end Main

section MCT

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def qN (N : ℕ) (u : ℝ) : ℝ := ((N:ℝ) + 1) / (((N:ℝ) + 1) + u)

lemma measurable_qN (N : ℕ) : Measurable (qN N) := by
  unfold qN; fun_prop

lemma mul_qN_pow_le {u : ℝ} (hu : 0 ≤ u) (N k : ℕ) : 0 ≤ u * qN N u ^ k ∧ u * qN N u ^ k ≤ u := by
  obtain ⟨-, h01, -⟩ := qN_props u hu
  have h0 := (h01 N).1
  have h1 := (h01 N).2
  exact ⟨by unfold qN at *; positivity,
    by calc u * qN N u ^ k ≤ u * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) hu
      _ = u := mul_one u⟩

lemma mul_qN_le_N {u : ℝ} (hu : 0 ≤ u) (N k : ℕ) (hk : 1 ≤ k) : u * qN N u ^ k ≤ (N:ℝ) + 1 := by
  obtain ⟨-, h01, -⟩ := qN_props u hu
  have h0 := (h01 N).1
  have h1 := (h01 N).2
  have hNu : 0 < ((N:ℝ) + 1) + u := by positivity
  calc u * qN N u ^ k ≤ u * qN N u ^ 1 := by
        apply mul_le_mul_of_nonneg_left _ hu
        exact pow_le_pow_of_le_one h0 h1 hk
    _ = ((N:ℝ) + 1) * (u / (((N:ℝ) + 1) + u)) := by simp only [qN, pow_one]; ring
    _ ≤ ((N:ℝ) + 1) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one hNu]; linarith
    _ = (N:ℝ) + 1 := mul_one _

lemma integrable_mul_qN {U : Ω → ℝ} (hUm : Measurable U) (hU0 : ∀ ω, 0 ≤ U ω) (N k : ℕ)
    (hk : 1 ≤ k) : Integrable (fun ω => U ω * qN N (U ω) ^ k) P := by
  refine (integrable_const ((N:ℝ) + 1)).mono'
    (hUm.mul (((measurable_qN N).comp hUm).pow_const k)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_qN_pow_le (hU0 ω) N k).1]
  exact mul_qN_le_N (hU0 ω) N k hk

lemma tendsto_mul_qN {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    Tendsto (fun N => u * qN N u ^ k) atTop (𝓝 u) := by
  obtain ⟨-, -, ht⟩ := qN_props u hu
  have := (ht.pow k).const_mul u
  simpa [qN] using this

lemma monotone_mul_qN {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : Monotone fun N => u * qN N u ^ k := by
  obtain ⟨hm, h01, -⟩ := qN_props u hu
  intro N N' h
  apply mul_le_mul_of_nonneg_left _ hu
  exact pow_le_pow_left₀ (h01 N).1 (hm h) k

lemma mct_integrable {U : Ω → ℝ} (hUm : Measurable U) (hU0 : ∀ ω, 0 ≤ U ω) {Bd : ℝ}
    (hB : ∀ N, ∫ ω, U ω * qN N (U ω) ^ 1 ∂P ≤ Bd) : Integrable U P ∧ ∫ ω, U ω ∂P ≤ Bd := by
  have hBd : 0 ≤ Bd := le_trans (integral_nonneg fun ω => (mul_qN_pow_le (hU0 ω) 0 1).1) (hB 0)
  let f : ℕ → Ω → ℝ≥0∞ := fun N ω => ENNReal.ofReal (U ω * qN N (U ω) ^ 1)
  have hfm : ∀ N, Measurable (f N) := fun N =>
    ENNReal.measurable_ofReal.comp (hUm.mul (((measurable_qN N).comp hUm).pow_const 1))
  have hfmono : Monotone f := fun N N' h ω =>
    ENNReal.ofReal_le_ofReal (monotone_mul_qN (hU0 ω) 1 h)
  have hsup : ∀ ω, ⨆ N, f N ω = ENNReal.ofReal (U ω) := fun ω =>
    iSup_eq_of_tendsto (fun N N' h => hfmono h ω) (ENNReal.tendsto_ofReal (tendsto_mul_qN
        (hU0 ω) 1))
  have hlin : ∫⁻ ω, ENNReal.ofReal (U ω) ∂P = ⨆ N, ∫⁻ ω, f N ω ∂P := by
    rw [← lintegral_iSup hfm hfmono]; simp only [hsup]
  have hle : ∫⁻ ω, ENNReal.ofReal (U ω) ∂P ≤ ENNReal.ofReal Bd := by
    rw [hlin]
    refine iSup_le fun N => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mul_qN hUm hU0 N 1 le_rfl)
      (Eventually.of_forall fun ω => (mul_qN_pow_le (hU0 ω) N 1).1)]
    exact ENNReal.ofReal_le_ofReal (hB N)
  have hfin : ∫⁻ ω, ENNReal.ofReal (U ω) ∂P < ⊤ := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hI : Integrable U P :=
    ⟨hUm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hU0)).2 hfin⟩
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hU0) hUm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hBd hle

lemma mct_tendsto {U : Ω → ℝ} (hUm : Measurable U) (hU0 : ∀ ω, 0 ≤ U ω) (hUi : Integrable U P)
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun N => ∫ ω, U ω * qN N (U ω) ^ k ∂P) atTop (𝓝 (∫ ω, U ω ∂P)) :=
  integral_tendsto_of_tendsto_of_monotone (fun N => integrable_mul_qN hUm hU0 N k hk) hUi
    (Eventually.of_forall fun ω => monotone_mul_qN (hU0 ω) k)
    (Eventually.of_forall fun ω => tendsto_mul_qN (hU0 ω) k)

end MCT


/-! ## Part 10: the moment bound -/

section Final

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 1000000 in
-- Assembling the Dynkin formula, monotone convergence and Gronwall exceeds the default budget.
/- **Uniform-in-time `(1 + δ)`-moment bound for the stochastic food chain.** -/
theorem moment_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Coefficients n) (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P)
    (X : ℝ≥0 → State n → Ω → State n) (hX : IsFoodChain P a Γ B X)
    (flow : State n → (ℝ≥0 → Fin n → ℝ) → ℝ≥0 → State n)
    (hmeas : ∀ t : ℝ≥0, ∃ D : Set ℝ≥0, D.Countable ∧ D ⊆ Set.Icc 0 t ∧
      ∃ G : State n × (D → (Fin n → ℝ)) → State n, Measurable G ∧
        ∀ x w, flow x w t = G (x, fun d => w d))
    (hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
      ∀ t, flow x w t = y t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedOrthant n, ∃ K : ℝ, ∀ t : ℝ≥0,
      Integrable (fun ω => (1 + ∑ k, X t x ω k) ^ (1 + δ)) P ∧
      ∫ ω, (1 + ∑ k, X t x ω k) ^ (1 + δ) ∂P ≤ K := by
  have hγ := rmin_pos ha
  have hSG : 0 ≤ SG Γ := Finset.sum_nonneg fun l _ => sq_nonneg _
  set δ := min 1 (rmin a / (SG Γ + 1)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  set p := 1 + δ with hpdef
  have hp1 : 1 ≤ p := by linarith
  have hp2 : p ≤ 2 := by have := min_le_left 1 (rmin a / (SG Γ + 1)); linarith
  have hσ : (p - 1) * SG Γ ≤ rmin a := by
    have e : p - 1 = δ := by ring
    rw [e]
    calc δ * SG Γ ≤ rmin a / (SG Γ + 1) * SG Γ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hSG
      _ ≤ rmin a := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hc : ∀ k, 0 ≤ cc a k := fun k => (cc_pos ha k).le
  set C₁ := p * Adr0 a * (max 1 (4 * Adr0 a / rmin a)) ^ p with hC₁
  set γ₁ := p * rmin a / 4 with hγ₁
  have hC₁0 : 0 ≤ C₁ := by
    have := Adr0_pos ha
    have : 0 < max 1 (4 * Adr0 a / rmin a) := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  have hγ₁0 : 0 < γ₁ := by positivity
  set U : ℝ → Ω → ℝ := fun r ω => Vp (cc a) (X r.toNNReal x ω) ^ p with hU
  have hU0 : ∀ r ω, 0 ≤ U r ω := fun r ω =>
    Real.rpow_nonneg (by linarith [one_le_Vp hc (X r.toNNReal x ω)]) p
  have hUm : ∀ r, Measurable (U r) := fun r =>
    (continuous_Vp.measurable.comp (measurable_Xt hX _ x)).pow_const p
  set m : ℝ → ℝ := fun r => ∫ ω, U r ω ∂P with hm
  have hFq : ∀ (N : ℕ) r ω, tF ((N:ℝ) + 1) p (Vp (cc a) (X r.toNNReal x ω)) =
      U r ω * qN N (U r ω) ^ 1 := by
    intro N r ω; rw [tF_eq]; simp [qN, hU]
  have hGq : ∀ (N : ℕ) r ω, tG ((N:ℝ) + 1) p (Vp (cc a) (X r.toNNReal x ω)) =
      U r ω * qN N (U r ω) ^ 2 := by
    intro N r ω; rw [tG_eq]; simp [qN, hU]
  have hineq : ∀ (N : ℕ) (s t : ℝ), 0 ≤ s → s ≤ t →
      (∫ ω, U t ω * qN N (U t ω) ^ 1 ∂P) +
          γ₁ * ∫ r in s..t, (∫ ω, U r ω * qN N (U r ω) ^ 2 ∂P) ≤
        (∫ ω, U s ω * qN N (U s ω) ^ 1 ∂P) + C₁ * (t - s) := by
    intro N s t hs hst
    have := int_ineq hB hBindep hX flow hmeas hid ha (M := (N:ℝ) + 1)
      (by have := N.cast_nonneg (α := ℝ); linarith) hp1 hp2 hσ hx hs hst
    simp only [hFq, hGq] at this
    exact this
  -- the initial value
  have hX0 : ∀ᵐ ω ∂P, X 0 x ω = x := by
    filter_upwards [ae_good hB hX hx] with ω ⟨_, hsol⟩
    exact hsol.2.1
  set V0 := Vp (cc a) x ^ p with hV0
  have hV00 : 0 ≤ V0 := Real.rpow_nonneg (by linarith [one_le_Vp hc x]) p
  have hF0 : ∀ N : ℕ, ∫ ω, U 0 ω * qN N (U 0 ω) ^ 1 ∂P ≤ V0 := by
    intro N
    have : (fun ω => U 0 ω * qN N (U 0 ω) ^ 1) =ᵐ[P] fun _ => V0 * qN N V0 ^ 1 := by
      filter_upwards [hX0] with ω hω
      simp only [hU, Real.toNNReal_zero, hω]
      rfl
    rw [integral_congr_ae this, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact (mul_qN_pow_le hV00 N 1).2
  have hGN0 : ∀ (N : ℕ) r, 0 ≤ ∫ ω, U r ω * qN N (U r ω) ^ 2 ∂P := fun N r =>
    integral_nonneg fun ω => (mul_qN_pow_le (hU0 r ω) N 2).1
  have hstep1 : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → ∫ ω, U t ω * qN N (U t ω) ^ 1 ∂P ≤ V0 + C₁ * t := by
    intro N t ht
    have h := hineq N 0 t le_rfl ht
    have hI : 0 ≤ ∫ r in (0:ℝ)..t, ∫ ω, U r ω * qN N (U r ω) ^ 2 ∂P :=
      intervalIntegral.integral_nonneg ht (fun r _ => hGN0 N r)
    have := mul_nonneg hγ₁0.le hI
    have := hF0 N
    simp only [sub_zero] at h
    linarith
  have hUint : ∀ t : ℝ, 0 ≤ t → Integrable (U t) P ∧ m t ≤ V0 + C₁ * t := fun t ht =>
    mct_integrable (hUm t) (hU0 t) (fun N => hstep1 N t ht)
  have hUneg : ∀ r, U r = U (max r 0) := by
    intro r
    funext ω
    simp only [hU]
    rcases le_total r 0 with h | h
    · rw [max_eq_right h, Real.toNNReal_of_nonpos h, Real.toNNReal_zero]
    · rw [max_eq_left h]
  have hUi : ∀ r, Integrable (U r) P := fun r => by
    rw [hUneg r]; exact (hUint _ (le_max_right _ _)).1
  have hm0 : ∀ r, 0 ≤ m r := fun r => integral_nonneg (hU0 r)
  have hlim1 : ∀ r, Tendsto (fun N => ∫ ω, U r ω * qN N (U r ω) ^ 1 ∂P) atTop (𝓝 (m r)) :=
    fun r => mct_tendsto (hUm r) (hU0 r) (hUi r) 1 le_rfl
  have hlim2 : ∀ r, Tendsto (fun N => ∫ ω, U r ω * qN N (U r ω) ^ 2 ∂P) atTop (𝓝 (m r)) :=
    fun r => mct_tendsto (hUm r) (hU0 r) (hUi r) 2 (by norm_num)
  have hGc : ∀ N : ℕ, Continuous fun r => ∫ ω, U r ω * qN N (U r ω) ^ 2 ∂P := by
    intro N
    have hM0 : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have hGc' : Continuous fun ξ : State n => tG ((N:ℝ) + 1) p (Vp (cc a) ξ) :=
      comp_continuous_of_ge_one (fun w hw => contAt_tG hM0 hw) continuous_Vp (one_le_Vp hc)
    have hGb : ∀ ξ : State n, |tG ((N:ℝ) + 1) p (Vp (cc a) ξ)| ≤ (N:ℝ) + 1 := fun ξ => by
      have := tG_bound (p := p) hM0 (lt_of_lt_of_le one_pos (one_le_Vp hc ξ))
      rw [abs_of_nonneg this.1]; exact this.2
    have := continuous_expect hB hX hx hGc' hGb
    simp only [hGq] at this
    exact this
  have hmmeas : Measurable m :=
    measurable_of_tendsto_metrizable (fun N => (hGc N).measurable) (tendsto_pi_nhds.2 hlim2)
  have hmb : ∀ r, 0 ≤ r → m r ≤ V0 + C₁ * r := fun r hr => (hUint r hr).2
  have hGle : ∀ (N : ℕ) r, ∫ ω, U r ω * qN N (U r ω) ^ 2 ∂P ≤ m r := fun N r =>
    integral_mono (integrable_mul_qN (hUm r) (hU0 r) N 2 (by norm_num)) (hUi r)
      fun ω => (mul_qN_pow_le (hU0 r ω) N 2).2
  have hmint : ∀ s t : ℝ, 0 ≤ s → s ≤ t → IntervalIntegrable m volume s t := by
    intro s t hs hst
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hmmeas.aestronglyMeasurable
      (V0 + C₁ * t) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun r hr => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hm0 r)]
    have := hmb r (by linarith [hr.1])
    have : C₁ * r ≤ C₁ * t := mul_le_mul_of_nonneg_left hr.2 hC₁0
    linarith
  have hIlim : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Tendsto (fun N : ℕ => ∫ r in s..t, ∫ ω, U r ω * qN N (U r ω) ^ 2 ∂P) atTop
        (𝓝 (∫ r in s..t, m r)) := by
    intro s t hs hst
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => V0 + C₁ * t) (Eventually.of_forall fun N => (hGc N).aestronglyMeasurable)
      (Eventually.of_forall fun N => ?_) intervalIntegrable_const
      (Eventually.of_forall fun r _ => hlim2 r)
    refine Eventually.of_forall fun r hr => ?_
    rw [Set.uIoc_of_le hst] at hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hGN0 N r)]
    have := hmb r (by linarith [hr.1])
    have : C₁ * r ≤ C₁ * t := mul_le_mul_of_nonneg_left hr.2 hC₁0
    have := hGle N r
    linarith
  have hlimineq : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      m t + γ₁ * ∫ r in s..t, m r ≤ m s + C₁ * (t - s) := by
    intro s t hs hst
    exact le_of_tendsto_of_tendsto' ((hlim1 t).add ((hIlim s t hs hst).const_mul γ₁))
      ((hlim1 s).add_const _) fun N => hineq N s t hs hst
  have hgron : ∀ t : ℝ, 0 ≤ t → m t ≤ max (m 0) (C₁ / γ₁) := fun t ht =>
    gronwall_sup hγ₁0 hC₁0 hm0 hmint hlimineq ht
  -- conclusion
  set κ := max 1 (1 / cmin a) with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  refine ⟨κ ^ p * max (m 0) (C₁ / γ₁), fun t => ?_⟩
  have htt : ((t:ℝ)).toNNReal = t := Real.toNNReal_coe
  have hbound : ∀ᵐ ω ∂P, ‖(1 + ∑ k, X t x ω k) ^ p‖ ≤ κ ^ p * U t ω := by
    filter_upwards [ae_good hB hX hx] with ω ⟨_, hsol⟩
    have hXo : X t x ω ∈ closedOrthant n := fun k => sol_nonneg hx hsol t k
    have hS0 : 0 ≤ ∑ k, X t x ω k := Finset.sum_nonneg fun k _ => hXo k
    have hT0 : 0 ≤ ∑ k, cc a k * X t x ω k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (hXo k)
    have hle : 1 + ∑ k, X t x ω k ≤ κ * Vp (cc a) (X t x ω) := by
      simp only [Vp, pos_of_mem hXo]
      have h1 := sum_le_cmin ha hXo
      have h2 : 1 / cmin a * ∑ k, cc a k * X t x ω k ≤ κ * ∑ k, cc a k * X t x ω k :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hT0
      nlinarith
    have hV1 := one_le_Vp hc (X t x ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    simp only [hU, htt]
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) hle (by linarith)
  have hmeasF : AEStronglyMeasurable (fun ω => (1 + ∑ k, X t x ω k) ^ p) P := by
    have hk : ∀ k, Measurable fun ω => X t x ω k := fun k =>
      (measurable_pi_apply k).comp (measurable_Xt hX t x)
    have : Measurable fun ω => 1 + ∑ k, X t x ω k := by fun_prop
    exact (this.pow_const p).aestronglyMeasurable
  have hIF : Integrable (fun ω => (1 + ∑ k, X t x ω k) ^ p) P :=
    ((hUi t).const_mul (κ ^ p)).mono' hmeasF hbound
  refine ⟨hIF, ?_⟩
  have hκp : 0 ≤ κ ^ p := Real.rpow_nonneg (by linarith) p
  calc ∫ ω, (1 + ∑ k, X t x ω k) ^ p ∂P ≤ ∫ ω, κ ^ p * U t ω ∂P := by
        refine integral_mono_ae hIF ((hUi t).const_mul _) ?_
        filter_upwards [hbound] with ω hω
        rw [Real.norm_eq_abs] at hω
        exact (le_abs_self _).trans hω
    _ = κ ^ p * m t := integral_const_mul _ _
    _ ≤ κ ^ p * max (m 0) (C₁ / γ₁) :=
        mul_le_mul_of_nonneg_left (hgron t t.coe_nonneg) hκp

end Final

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainMoments
end

end
