/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The Legendre (Wronskian) relation for `₂F₁(1/4, 3/4; 1; x)`

Let `F(x) = ₂F₁(1/4, 3/4; 1; x) = ∑ aₙ xⁿ`, `aₙ = (1/4)ₙ (3/4)ₙ / (n!)²`. Here `₂F₁` is Mathlib's
`ordinaryHypergeometric` and `aₙ` its `ordinaryHypergeometricCoefficient`; `F` and `a` are local
names, definitionally equal to them. `legendre_relation_ordinaryHypergeometric`: for `0 < x < 1`,

  `x (1 - x) (F(x) F'(1 - x) + F(1 - x) F'(x)) = 1 / (√2 π)`.

Proof outline.
* `g(x) := x (1 - x) F'(x)` satisfies `g' = (3/16) F` (the Gauss ODE in self-adjoint form),
  proved coefficientwise from `(n+1)² aₙ₊₁ = (n² + n + 3/16) aₙ`.
* `W(x) := F(x) g(1-x) + F(1-x) g(x)` therefore has `W' = 0` on `(0,1)`, so `W` is constant.
* As `x → 0⁺`: `F(x) → 1`, `g(1-x) → L`, `x F(1-x) → 0`, so `W → L`, where
  `L = lim (n+1) aₙ₊₁ = 1/(Γ(1/4) Γ(3/4)) = 1/(√2 π)` (Euler's limit formula for `Γ` and the
  reflection formula), and the two boundary limits come from Abel's limit theorem.
-/

@[expose] public section

open Filter Topology Finset Real

noncomputable section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Legendre14

-- Mathlib's ordinary hypergeometric coefficient at the parameters of the quarter period.
abbrev a := ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1

theorem a_eq_ordinaryHypergeometricCoefficient :
    a = ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 := rfl

private lemma ascPochhammer_eval_eq_prod (s : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval s = ∏ j ∈ range n, (s + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

-- Product form of the coefficients: `aₙ = (1/4)ₙ (3/4)ₙ / (n!)²`.
theorem a_eq_prod (n : ℕ) :
    a n = (∏ j ∈ range n, ((1 / 4 : ℝ) + j)) * (∏ j ∈ range n, ((3 / 4 : ℝ) + j)) /
      ((Nat.factorial n : ℝ) ^ 2) := by
  change (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (3 / 4) *
    ((ascPochhammer ℝ n).eval 1)⁻¹ = _
  rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, ascPochhammer_eval_one]
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  field_simp

-- `F = ₂F₁(1/4, 3/4; 1; ·)`, Mathlib's `ordinaryHypergeometric` (`F_eq_ordinaryHypergeometric`
-- is `rfl`).
def F (x : ℝ) : ℝ := ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4 : ℝ) (1 : ℝ) x

-- `F` as the power series `∑ aₙ xⁿ`; `rw [F]` uses this equation.
theorem F_eq_tsum (x : ℝ) : F x = ∑' n : ℕ, a n * x ^ n := by
  change ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4 : ℝ) (1 : ℝ) x = _
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  exact tsum_congr fun n => smul_eq_mul _ _

attribute [eqns F_eq_tsum] F

-- The series `∑ aₙ xⁿ` folds back to `F x`.
@[simp] theorem tsum_a_mul_pow (x : ℝ) : ∑' n : ℕ, a n * x ^ n = F x := (F_eq_tsum x).symm

/- The termwise derivative series of `F`. -/
def F1 (x : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * a (n + 1) * x ^ n

lemma a_zero : a 0 = 1 := by simp [a_eq_prod]

lemma a_succ (n : ℕ) :
    a (n + 1) = a n * (((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) ^ 2) := by
  simp only [a_eq_prod, prod_range_succ, Nat.factorial_succ]
  push_cast
  have h1 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma a_rec (n : ℕ) : ((n : ℝ) + 1) ^ 2 * a (n + 1) = ((n : ℝ) ^ 2 + n + 3 / 16) * a n := by
  rw [a_succ]
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma a_nonneg (n : ℕ) : 0 ≤ a n := by
  rw [a_eq_prod]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg <;> apply prod_nonneg <;> intro j _ <;> positivity

private lemma a_le_one (n : ℕ) : a n ≤ 1 := by
  induction n with
  | zero => simp [a_zero]
  | succ n ih =>
    rw [a_succ]
    have hq0 : 0 ≤ ((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) ^ 2 := by positivity
    have hq1 : ((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    calc a n * _ ≤ 1 * 1 := mul_le_mul ih hq1 hq0 zero_le_one
      _ = 1 := by norm_num

/-! ### Generic facts on real power series with linearly bounded coefficients -/

lemma ps_summable (c : ℕ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1)) {x : ℝ}
    (hx : |x| < 1) : Summable (fun n => c n * x ^ n) := by
  have hx' : ‖|x|‖ < 1 := by simpa using hx
  have hs : Summable (fun n : ℕ => C * ((n : ℝ) ^ 1 * |x| ^ n) + C * ((n : ℝ) ^ 0 * |x| ^ n)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hx').mul_left C).add
      ((summable_pow_mul_geometric_of_norm_lt_one 0 hx').mul_left C)
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have := mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (abs_nonneg x) n)
  calc |c n| * |x| ^ n ≤ C * ((n : ℝ) + 1) * |x| ^ n := this
    _ = _ := by ring

private lemma ps_hasDerivAt (c : ℕ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1)) {x : ℝ}
    (hx : |x| < 1) :
    HasDerivAt (fun y => ∑' n : ℕ, c n * y ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * c (n + 1) * x ^ n) x := by
  have hC : 0 ≤ C := by
    have := hc 0
    simp only [CharP.cast_eq_zero, zero_add, mul_one] at this
    exact (abs_nonneg _).trans this
  set r : ℝ := (|x| + 1) / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hxr : |x| < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  set t : Set ℝ := Set.Ioo (-r) r
  have hxt : x ∈ t := ⟨by linarith [neg_abs_le x], lt_of_le_of_lt (le_abs_self x) hxr⟩
  set u : ℕ → ℝ := fun n => C * ((n : ℝ) + 1) * (n * r ^ (n - 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hs : Summable (fun n : ℕ => C * ((n : ℝ) ^ 2 * r ^ n) + 3 * C * ((n : ℝ) ^ 1 * r ^ n)
        + 2 * C * ((n : ℝ) ^ 0 * r ^ n)) :=
      (((summable_pow_mul_geometric_of_norm_lt_one 2 hr').mul_left C).add
        ((summable_pow_mul_geometric_of_norm_lt_one 1 hr').mul_left (3 * C))).add
        ((summable_pow_mul_geometric_of_norm_lt_one 0 hr').mul_left (2 * C))
    refine hs.congr (fun n => ?_)
    simp only [u, Nat.add_sub_cancel]
    push_cast
    ring
  have hg : ∀ n y, y ∈ t → HasDerivAt (fun z => c n * z ^ n) (c n * ((n : ℝ) * y ^ (n - 1))) y :=
    fun n y _ => (hasDerivAt_pow n y).const_mul (c n)
  have hg' : ∀ n y, y ∈ t → ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy
    have hy' : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |y| ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg y) hy' _
    have h2 : (n : ℝ) * |y| ^ (n - 1) ≤ n * r ^ (n - 1) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    exact mul_le_mul (hc n) h2 (by positivity) (by positivity)
  have hg0 : Summable (fun n => c n * x ^ n) := ps_summable c C hc hx
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hxt hg0
    hxt
  have hsum : Summable (fun n => c n * ((n : ℝ) * x ^ (n - 1))) :=
    Summable.of_norm_bounded hu (fun n => hg' n x hxt)
  rw [hsum.tsum_eq_zero_add] at key
  convert key using 1
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  congr 1
  ext n
  push_cast
  ring

/-! ### Derivative of `F` -/

lemma abs_a_le (n : ℕ) : |a n| ≤ 1 * ((n : ℝ) + 1) := by
  rw [abs_of_nonneg (a_nonneg n)]
  have := a_le_one n
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

lemma F_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt F (F1 x) x := by
  rw [show F = fun y => ∑' n : ℕ, a n * y ^ n from funext F_eq_tsum]
  exact ps_hasDerivAt a 1 abs_a_le hx

private lemma abs_b_le (n : ℕ) : |((n : ℝ) + 1) * a (n + 1)| ≤ 1 * ((n : ℝ) + 1) := by
  rw [abs_of_nonneg (by have := a_nonneg (n + 1); positivity)]
  have := a_le_one (n + 1)
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private lemma F1_hasDerivAt {x : ℝ} (hx : |x| < 1) :
    HasDerivAt F1
      (∑' n : ℕ, ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) * a (n + 1 + 1) * x ^ n) x := by
  have := ps_hasDerivAt (fun n => ((n : ℝ) + 1) * a (n + 1)) 1 abs_b_le hx
  exact this.congr_deriv (tsum_congr fun n => by ring)

lemma F_zero : F 0 = 1 := by
  rw [F_eq_tsum]
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp [a_zero]

/-! ### The self-adjoint Gauss ODE: `(x(1-x)F')' = (3/16) F` -/

/- `e n = n aₙ`. -/
def e (n : ℕ) : ℝ := n * a n

/- coefficients of `x (1 - x) F'(x)`. -/
private def d : ℕ → ℝ
  | 0 => 0
  | n + 1 => e (n + 1) - e n

private lemma d_zero : d 0 = 0 := rfl

private lemma d_succ (n : ℕ) : d (n + 1) = e (n + 1) - e n := rfl

private lemma abs_e_le (n : ℕ) : |e n| ≤ 1 * ((n : ℝ) + 1) := by
  unfold e
  rw [abs_of_nonneg (by have := a_nonneg n; positivity)]
  have := a_le_one n
  have := a_nonneg n
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private lemma abs_d_le (n : ℕ) : |d n| ≤ 2 * ((n : ℝ) + 1) := by
  cases n with
  | zero => simp [d]
  | succ n =>
    rw [d_succ]
    have h1 := abs_e_le (n + 1)
    have h2 := abs_e_le n
    push_cast at h1 ⊢
    calc |e (n + 1) - e n| ≤ |e (n + 1)| + |e n| := abs_sub _ _
      _ ≤ 2 * ((n : ℝ) + 1 + 1) := by linarith

private lemma tsum_e {x : ℝ} (hx : |x| < 1) : ∑' n : ℕ, e n * x ^ n = x * F1 x := by
  have hs : Summable (fun n => e n * x ^ n) := ps_summable e 1 abs_e_le hx
  rw [hs.tsum_eq_zero_add, F1, ← tsum_mul_left]
  simp only [e, Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_add]
  congr 1
  ext n
  push_cast
  ring

private lemma g_eq {x : ℝ} (hx : |x| < 1) : x * (1 - x) * F1 x = ∑' n : ℕ, d n * x ^ n := by
  have hs : Summable (fun n => d n * x ^ n) := ps_summable d 2 abs_d_le hx
  have hse : Summable (fun n => e n * x ^ n) := ps_summable e 1 abs_e_le hx
  have hse1 : Summable (fun n => e (n + 1) * x ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun n => e n * x ^ n) 1).mpr hse
  have hse2 : Summable (fun n => x * (e n * x ^ n)) := hse.mul_left x
  have h1 : ∑' n : ℕ, e (n + 1) * x ^ (n + 1) = x * F1 x := by
    rw [← tsum_e hx, hse.tsum_eq_zero_add]
    simp [e]
  rw [hs.tsum_eq_zero_add, d_zero, zero_mul, zero_add]
  have : (fun n : ℕ => d (n + 1) * x ^ (n + 1)) =
      fun n : ℕ => e (n + 1) * x ^ (n + 1) - x * (e n * x ^ n) := by
    funext n; rw [d_succ]; ring
  rw [this, hse1.tsum_sub hse2, h1, tsum_mul_left, tsum_e hx]
  ring

private lemma d_succ_mul (n : ℕ) : ((n : ℝ) + 1) * d (n + 1) = 3 / 16 * a n := by
  rw [d_succ]
  simp only [e]
  have := a_rec n
  push_cast
  nlinarith

/- `g(x) = x (1 - x) F'(x)`. -/
def g (x : ℝ) : ℝ := x * (1 - x) * F1 x

lemma g_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt g (3 / 16 * F x) x := by
  have hd := ps_hasDerivAt d 2 abs_d_le hx
  have heq : (fun y => ∑' n : ℕ, d n * y ^ n) =ᶠ[𝓝 x] g := by
    have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (g_eq hy).symm
  have hd' := hd.congr_of_eventuallyEq heq.symm
  convert hd' using 1
  rw [F, ← tsum_mul_left]
  congr 1
  ext n
  rw [d_succ_mul]
  ring

/-! ### The Wronskian is constant on `(0,1)` -/

/- `W(x) = F(x) g(1-x) + F(1-x) g(x)`. -/
private def W (x : ℝ) : ℝ := F x * g (1 - x) + F (1 - x) * g x

lemma abs_lt_one_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

lemma abs_one_sub_lt_one_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : |1 - x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma W_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt W 0 x := by
  have h1 := F_hasDerivAt (abs_lt_one_of_mem hx)
  have h2 := (g_hasDerivAt (abs_one_sub_lt_one_of_mem hx)).comp_const_sub 1 x
  have h3 := (F_hasDerivAt (abs_one_sub_lt_one_of_mem hx)).comp_const_sub 1 x
  have h4 := g_hasDerivAt (abs_lt_one_of_mem hx)
  have := (h1.mul h2).add (h3.mul h4)
  have hfun : W = ((F * fun x => g (1 - x)) + (fun x => F (1 - x)) * g) := by
    funext y; simp [W]
  rw [hfun]
  convert this using 1
  simp only [g]
  ring

private lemma W_const {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    W x = W y := by
  refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (W_hasDerivAt hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (W_hasDerivAt hz).deriv) hx hy

/-! ### The constant: `(n+1) aₙ₊₁ → 1/(√2 π)` -/

private lemma Gamma_quarter_mul_Gamma_three_quarter :
    Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = √2 * π := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hpi : π * (1 / 4) = π / 4 := by ring
  rw [h34, hpi, Real.sin_pi_div_four] at h
  rw [h]
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  have hs2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith [hs2]

private lemma prod_pos_of_pos {s : ℝ} (hs : 0 < s) (m : ℕ) : 0 < ∏ j ∈ range m, (s + j) :=
  prod_pos (fun j _ => by positivity)

private lemma b_eq (n : ℕ) (hn : n ≠ 0) :
    ((n : ℝ) + 1) * a (n + 1) =
      ((n : ℝ) / (n + 1)) / (Real.GammaSeq (1 / 4) n * Real.GammaSeq (3 / 4) n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hP1 := prod_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) (n + 1)
  have hP3 := prod_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) (n + 1)
  have hrp : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = n := by
    rw [← Real.rpow_add hn']
    norm_num
  have h14 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn' _
  have h34 : (0 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hn' _
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  simp only [a_eq_prod, Real.GammaSeq, Nat.factorial_succ]
  push_cast
  field_simp
  exact hrp

/- `L = 1/(√2 π)`. -/
lemma tendsto_b :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * a (n + 1)) atTop (𝓝 (1 / (√2 * π))) := by
  have hG1 := Real.GammaSeq_tendsto_Gamma (1 / 4)
  have hG3 := Real.GammaSeq_tendsto_Gamma (3 / 4)
  have hq : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hne : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) ≠ 0 := by
    rw [Gamma_quarter_mul_Gamma_three_quarter]; positivity
  have hlim := hq.div (hG1.mul hG3) hne
  rw [Gamma_quarter_mul_Gamma_three_quarter] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (b_eq n hn).symm

private lemma tendsto_a : Tendsto a atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := tendsto_b.mul (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  rw [mul_zero] at h
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-! ### Abel's limit in the form `(1 - y) ∑ bₙ yⁿ → lim bₙ` -/

private lemma abel_mul_one_sub (b : ℕ → ℝ) {L : ℝ} (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto (fun y => (1 - y) * ∑' n : ℕ, b n * y ^ n) (𝓝[<] 1) (𝓝 L) := by
  obtain ⟨B, hB⟩ := (isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto b hb))
  have hB' : ∀ n, |b n| ≤ B * ((n : ℝ) + 1) := by
    intro n
    have h := hB (b n) ⟨n, rfl⟩
    rw [Real.norm_eq_abs] at h
    have hB0 : 0 ≤ B := (abs_nonneg _).trans h
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  set f : ℕ → ℝ := fun n => b n - (if n = 0 then 0 else b (n - 1))
  have hf0 : f 0 = b 0 := by simp [f]
  have hf_succ : ∀ n, f (n + 1) = b (n + 1) - b n := fun n => by simp [f]
  have hpart : ∀ n, ∑ i ∈ range (n + 1), f i = b n := by
    intro n
    induction n with
    | zero => simp [f]
    | succ n ih => rw [sum_range_succ, ih]; simp [f]
  have hf : Tendsto (fun n => ∑ i ∈ range n, f i) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [hpart] using hb
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hf
  refine habel.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hmem] with y hy
  have hy1 : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hs : Summable (fun n => b n * y ^ n) := ps_summable b B hB' hy1
  -- `∑ f n yⁿ = (1 - y) ∑ b n yⁿ`
  have hS := hs.hasSum
  set S := ∑' n : ℕ, b n * y ^ n
  have h1 : HasSum (fun n => b (n + 1) * y ^ (n + 1)) (S - b 0) := by
    have := (hasSum_nat_add_iff' (f := fun n => b n * y ^ n) 1).mpr hS
    rw [Finset.sum_range_one, pow_zero, mul_one] at this
    exact this
  have h2 : HasSum (fun n => y * (b n * y ^ n)) (y * S) := hS.mul_left y
  have h3 : HasSum (fun n => f (n + 1) * y ^ (n + 1)) (S - b 0 - y * S) := by
    convert h1.sub h2 using 1
    funext n
    rw [hf_succ]
    ring
  have h3' : HasSum (fun n => f (n + 1) * y ^ (n + 1))
      ((1 - y) * S - ∑ i ∈ range 1, f i * y ^ i) := by
    rw [Finset.sum_range_one, pow_zero, mul_one, hf0]
    convert h3 using 1
    ring
  exact ((hasSum_nat_add_iff' (f := fun n => f n * y ^ n) 1).mp h3').tsum_eq

/-! ### Boundary behaviour at `x → 0⁺` -/

lemma tendsto_one_sub : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have : Tendsto (fun x : ℝ => 1 - x) (𝓝 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Set.mem_Iio]
    have : (0 : ℝ) < x := hx
    linarith

private lemma tendsto_W : Tendsto W (𝓝[>] 0) (𝓝 (1 / (√2 * π))) := by
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have := (F_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
    rw [F_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hF10 : Tendsto (fun x => (1 - x) * F1 x) (𝓝[>] 0) (𝓝 ((1 - 0) * F1 0)) := by
    have h := (F1_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
    exact ((tendsto_const_nhds.sub tendsto_id).mul h).mono_left nhdsWithin_le_nhds
  -- `(1 - y) F'(y) → L` and `(1 - y) F(y) → 0` as `y → 1⁻`
  have hAb := abel_mul_one_sub _ tendsto_b
  have hAa := abel_mul_one_sub _ tendsto_a
  have hg1 : Tendsto (fun y => g y) (𝓝[<] 1) (𝓝 (1 * (1 / (√2 * π)))) := by
    have hy : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine (hy.mul hAb).congr (fun y => ?_)
    simp only [g, F1]
    ring
  have hA := hg1.comp tendsto_one_sub
  have hB := hAa.comp tendsto_one_sub
  have hlim := (hF0.mul hA).add (hB.mul hF10)
  simp only [one_mul, zero_mul, add_zero] at hlim
  refine hlim.congr (fun x => ?_)
  simp only [Function.comp_apply, W, g, F_eq_tsum]
  ring

/-! ### Main theorem -/

private theorem W_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : W x = 1 / (√2 * π) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hev : (fun _ : ℝ => W (1 / 2)) =ᶠ[𝓝[>] 0] W := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
    exact W_const hhalf hy
  have h := tendsto_W.congr' hev.symm
  rw [W_const hx hhalf]
  exact tendsto_nhds_unique tendsto_const_nhds h

private lemma deriv_F {x : ℝ} (hx : |x| < 1) : deriv F x = F1 x := (F_hasDerivAt hx).deriv

-- Legendre's relation in terms of `F`; see `legendre_relation_ordinaryHypergeometric`.
theorem legendre_relation {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * (1 - x) * (F x * deriv F (1 - x) + F (1 - x) * deriv F x) = 1 / (√2 * π) := by
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  rw [deriv_F (abs_lt_one_of_mem hx), deriv_F (abs_one_sub_lt_one_of_mem hx), ← W_eq hx]
  simp only [W, g]
  ring

/-! ### The relation in Mathlib's notation -/

theorem F_eq_ordinaryHypergeometric :
    F = fun x : ℝ => ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4 : ℝ) (1 : ℝ) x := rfl

/-- **Legendre's relation** for `₂F₁(1/4, 3/4; 1; ·)` (Ramanujan's signature-4 theory):
for `0 < x < 1`,
`x (1 - x) (₂F₁(x) ₂F₁'(1 - x) + ₂F₁(1 - x) ₂F₁'(x)) = 1 / (√2 π)`,
where `₂F₁ = ₂F₁(1/4, 3/4; 1; ·)`. -/
theorem legendre_relation_ordinaryHypergeometric {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * (1 - x) * (₂F₁ (1 / 4 : ℝ) (3 / 4) 1 x * deriv (₂F₁ (1 / 4 : ℝ) (3 / 4) 1) (1 - x) +
      ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 - x) * deriv (₂F₁ (1 / 4 : ℝ) (3 / 4) 1) x) =
      1 / (√2 * π) :=
  legendre_relation hx0 hx1

end Legendre14

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
