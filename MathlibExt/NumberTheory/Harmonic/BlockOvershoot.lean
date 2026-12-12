/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small one-sided overshoots of harmonic blocks

Choose endpoints so the ratio $(2m+1)/(2n-1)$ approximates $e$ from above.
After odd rescaling, the logarithmic error offsets the second-order term in the
midpoint expansion of the harmonic block. A positive margin ensures that the block
actually reaches one before we pass to the least such endpoint.

## References

* Jeck Lim and Stefan Steinerberger, *On differences of two harmonic numbers*,
  [arXiv:2405.11354v3](https://arxiv.org/abs/2405.11354v3), Theorem 1 and §§2.2–2.6.
* Thomas F. Bloom, [Erdős Problem 314](https://www.erdosproblems.com/314).

## Scope of the original statement

Source: T. F. Bloom, Erdős Problems, Problem #314, https://www.erdosproblems.com/314 (status PROVED
(LEAN)); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
(1980), p. 41. UnsolvedMath record UM-30006822 (`EP-314`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

"How small" is open-ended; the liminf question is stated. As `ε(n) ≥ 0` (not proved here),
`liminf n² ε(n) = 0` is stated as: for every `δ > 0`, `n² ε(n) < δ` for infinitely many `n` (this
avoids `liminf` junk values). Compared with the formal-conjectures statement
`ErdosProblems/314.lean` (equivalent; no code imported).
-/

namespace MathlibExt.NumberTheory.HarmonicBlockOvershootErdosProblem314Wanted

open Filter Topology

@[expose] public section

/-- `∑_{n ≤ k ≤ m} 1/k` as a rational number. -/
def harmonicBlock (n m : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc n m, (1 : ℚ) / k

/-- The least `m` with `∑_{n ≤ k ≤ m} 1/k ≥ 1` (`0` if there is none; that one exists for every
`n ≥ 1` is not proved here). The sum is in `ℚ`, where `1/0 = 0`, so the least end for `n = 0` is
`1`. -/
noncomputable def leastBlockEnd (n : ℕ) : ℕ :=
  sInf {m | 1 ≤ harmonicBlock n m}

/-- `ε(n) = ∑_{n ≤ k ≤ m} 1/k - 1` for that least `m` (that `ε(n) ≥ 0` for `n ≥ 1` is not proved
here); with `1/0 = 0` in `ℚ` the least end for `n = 0` is `1`, so `ε(0) = 0`. -/
noncomputable def blockOvershoot (n : ℕ) : ℚ :=
  harmonicBlock n (leastBlockEnd n) - 1

/-- Erdős Problem 314: `liminf_n n² ε(n) = 0`, stated as: for every `δ > 0` infinitely many `n`
have `n² ε(n) < δ`. -/
def liminfSquaredOvershootZero : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * blockOvershoot n < δ

end

-- Odd upper approximants to the exponential.
open Filter MeasureTheory
open scoped Topology

private noncomputable def weight (n : ℕ) (x : ℝ) : ℝ := Real.exp x * (x * (1 - x)) ^ n

private lemma continuous_weight (n : ℕ) : Continuous (weight n) := by
  unfold weight
  fun_prop

private noncomputable def moment (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, weight n x

private noncomputable def err (n : ℕ) : ℝ := moment n / n.factorial

private lemma err_pos (n : ℕ) : 0 < err n := by
  apply div_pos _ (by exact_mod_cast n.factorial_pos)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_weight n).intervalIntegrable ..)
  · intro x hx
    exact mul_pos (Real.exp_pos x) (pow_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) _)
  · norm_num

private lemma err_zero : err 0 = Real.exp 1 - 1 := by
  simp [err, moment, weight, integral_exp]

private lemma err_one : err 1 = 3 - Real.exp 1 := by
  let F := fun x : ℝ => Real.exp x * (-(x ^ 2) + 3 * x - 3)
  have hd (x : ℝ) : HasDerivAt F (weight 1 x) x := by
    have h := (((hasDerivAt_id x).pow 2).neg.add ((hasDerivAt_id x).const_mul 3)).sub_const 3
    apply ((Real.hasDerivAt_exp x).mul h).congr_deriv
    simp [weight, id, Pi.pow_def]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_weight 1).intervalIntegrable (μ := volume) 0 1)
  simpa [err, moment, F] using h.trans (show F 1 - F 0 = 3 - Real.exp 1 by simp [F]; ring)

-- The primitive is exp(x) * (u'(x) - u(x)), where u(x) = (x*(1-x))^(n+2).
private lemma moment_step (n : ℕ) : moment (n + 2) =
    ((n : ℝ) + 2) * (n + 1) * moment n - ((n : ℝ) + 2) * (4 * n + 6) * moment (n + 1) := by
  let A : ℝ := (n + 2 : ℝ) * (n + 1)
  let B : ℝ := (n + 2 : ℝ) * (4 * n + 6)
  let w := fun x : ℝ => x * (1 - x)
  let F := fun x : ℝ => Real.exp x *
    (((n : ℝ) + 2) * w x ^ (n + 1) * (1 - 2 * x) - w x ^ (n + 2))
  have hd (x : ℝ) : HasDerivAt F
      (A * weight n x - B * weight (n + 1) x - weight (n + 2) x) x := by
    have hx := hasDerivAt_id x
    have hw : HasDerivAt w (1 - 2 * x) x :=
      (hx.mul (hx.const_sub 1)).congr_deriv (by simp; ring)
    have h := ((hw.pow (n + 1)).const_mul ((n : ℝ) + 2)).mul ((hx.const_mul 2).const_sub 1)
    apply ((Real.hasDerivAt_exp x).mul (h.sub (hw.pow (n + 2)))).congr_deriv
    simp only [w, A, B, weight, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, id_eq,
      Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
    ring
  have hint (k : ℕ) := (continuous_weight k).intervalIntegrable (μ := volume) 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((hint n).const_mul A |>.sub ((hint (n + 1)).const_mul B)).sub (hint (n + 2)))
  rw [intervalIntegral.integral_sub ((hint n).const_mul A |>.sub ((hint (n + 1)).const_mul B))
        (hint (n + 2)),
      intervalIntegral.integral_sub ((hint n).const_mul A) ((hint (n + 1)).const_mul B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  change A * moment n - B * moment (n + 1) - moment (n + 2) = _ at h
  simpa [F, w, pow_succ] using (eq_of_sub_eq_zero (by simpa [F, w, pow_succ] using h)).symm

private lemma err_step (n : ℕ) : err (n + 2) = err n - (4 * (n : ℝ) + 6) * err (n + 1) := by
  simp only [err, moment_step n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  field_simp
  ring

-- The two initial values distinguish numerator (s = 3) from denominator (s = 1).
private def seq (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => s
  | n + 2 => (4 * n + 6) * seq s (n + 1) + seq s n

private lemma seq_step (s n : ℕ) : seq s (n + 2) = (4 * n + 6) * seq s (n + 1) + seq s n := rfl

private lemma seq_odd {s : ℕ} (hs : Odd s) (n : ℕ) : Odd (seq s n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact odd_one
  | one => exact hs
  | more n ih _ =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨(2 * n + 3) * seq s (n + 1) + k, by rw [seq_step, hk]; ring⟩

private lemma denom_pos (n : ℕ) : 0 < seq 1 n := by
  obtain ⟨k, hk⟩ := seq_odd (s := 1) odd_one n
  omega

private lemma denom_ge (n : ℕ) : n ≤ seq 1 n := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      rw [seq_step]
      have h := Nat.mul_le_mul_left (4 * n + 6) (denom_pos (n + 1))
      omega

private lemma signed_error (n : ℕ) :
    (seq 3 n : ℝ) - Real.exp 1 * seq 1 n = (-1 : ℝ) ^ (n + 1) * err n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [seq, err_zero]
  | one => simp [seq, err_one]
  | more n ih ih' =>
    rw [seq_step 3, seq_step 1, err_step]
    push_cast
    simp only [pow_succ] at ih ih' ⊢
    linear_combination ih + (4 * (n : ℝ) + 6) * ih'

private lemma invariant (n : ℕ) :
    (seq 1 (n + 1) : ℝ) * err n + seq 1 n * err (n + 1) = 2 := by
  induction n with
  | zero => simp [seq, err_zero, err_one]; ring
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega, seq_step, err_step]
    push_cast
    linear_combination ih

private lemma weighted_bound (n : ℕ) :
    (4 * (n : ℝ) + 6) * ((seq 1 (n + 1) : ℝ) * err (n + 1)) ≤ 2 := by
  have h := invariant (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega, seq_step] at h
  push_cast at h
  nlinarith only [h, mul_nonneg (Nat.cast_nonneg (seq 1 n) : (0 : ℝ) ≤ _) (err_pos (n + 1)).le,
    mul_nonneg (Nat.cast_nonneg (seq 1 (n + 1)) : (0 : ℝ) ≤ _) (err_pos (n + 2)).le]

/-- **Odd approximants from above.** There are sequences of odd natural numbers $p_i,q_i$
with $q_i$ tending to infinity such that $q_i(p_i-e q_i)$ is positive and tends to zero
(Lim–Steinerberger, §2.4, Lemma 2). -/
private theorem odd_e_approximants : ∃ p q : ℕ → ℕ, (∀ i, Odd (p i) ∧ Odd (q i)) ∧
    Tendsto q atTop atTop ∧ (∀ i, 0 < (q i : ℝ) * ((p i : ℝ) - Real.exp 1 * (q i : ℝ))) ∧
    Tendsto (fun i => (q i : ℝ) * ((p i : ℝ) - Real.exp 1 * (q i : ℝ))) atTop (𝓝 0) := by
  refine ⟨fun i => seq 3 (2 * i + 1), fun i => seq 1 (2 * i + 1),
    fun i => ⟨seq_odd (by decide : Odd 3) _, seq_odd odd_one _⟩,
    tendsto_atTop_mono (fun i => (show i ≤ 2 * i + 1 by omega).trans (denom_ge _)) tendsto_id, ?_⟩
  have he (i : ℕ) : (seq 3 (2 * i + 1) : ℝ) - Real.exp 1 * seq 1 (2 * i + 1) = err (2 * i + 1) := by
    rw [signed_error, pow_succ, pow_succ, pow_mul]
    norm_num
  simp only [he]
  have hp (i : ℕ) : 0 < (seq 1 (2 * i + 1) : ℝ) * err (2 * i + 1) :=
    mul_pos (by exact_mod_cast denom_pos _) (err_pos _)
  refine ⟨hp, squeeze_zero (fun i => (hp i).le) (fun i => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  apply (le_div_iff₀ (by positivity)).2
  have h := weighted_bound (2 * i)
  push_cast at h
  nlinarith only [h, mul_nonneg (show 0 ≤ 6 * (i : ℝ) + 4 by positivity) (hp i).le]

-- Odd rescaling realizes a prescribed limit for the logarithmic error.
open Filter Topology

/-- Rounding a square-root scale to an odd integer does not change its limiting square. -/
private theorem odd_scale {t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (h0 : Tendsto t atTop (𝓝 0)) {C : ℝ} (hC : 0 < C) :
    ∃ d : ℕ → ℕ, (∀ i, Odd (d i)) ∧
      Tendsto (fun i => (d i : ℝ) ^ 2 * t i) atTop (𝓝 C) := by
  let s (i : ℕ) := Real.sqrt (t i)
  let a (i : ℕ) := Real.sqrt C / (2 * s i)
  let d (i : ℕ) := 2 * ⌊a i⌋₊ + 1
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa [s, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h0
  have hb (i) : Real.sqrt C - s i ≤ (d i : ℝ) * s i ∧
      (d i : ℝ) * s i ≤ Real.sqrt C + s i := by
    have hs' : 0 < s i := Real.sqrt_pos.2 (ht i)
    have ha : 0 ≤ a i := div_nonneg (Real.sqrt_nonneg _) (by positivity)
    have hid : a i * (2 * s i) = Real.sqrt C := div_mul_cancel₀ _ (by positivity)
    have hlo := mul_le_mul_of_nonneg_right (Nat.floor_le ha) (by positivity : 0 ≤ 2 * s i)
    have hhi := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (a i)) (by positivity : 0 < 2 * s i)
    dsimp only [d]; push_cast; constructor <;> nlinarith only [hid, hlo, hhi]
  have hds : Tendsto (fun i => (d i : ℝ) * s i) atTop (𝓝 (Real.sqrt C)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := Real.sqrt C)).sub hs)
      (by simpa using (tendsto_const_nhds (x := Real.sqrt C)).add hs)
      (fun i => (hb i).1) (fun i => (hb i).2)
  refine ⟨d, fun i => ⟨⌊a i⌋₊, rfl⟩, ?_⟩
  simpa only [s, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt (le_of_lt (ht _))] using hds.pow 2

/-- Odd upper approximants to $e$ with vanishing positive scaled error yield every positive
logarithmic limit by odd rescaling. -/
private theorem scaled_log_limit
    (L : ℝ) (hL : 0 < L) :
    ∃ n m : ℕ → ℕ, Tendsto n atTop atTop ∧ (∀ᶠ i in atTop, n i ≤ m i) ∧
      Tendsto (fun i => (2 * (m i : ℝ) + 1) / (2 * (n i : ℝ) - 1)) atTop (𝓝 (Real.exp 1)) ∧
      Tendsto (fun i => (2 * (n i : ℝ) - 1) ^ 2 *
        (Real.log ((2 * (m i : ℝ) + 1) / (2 * (n i : ℝ) - 1)) - 1)) atTop (𝓝 L) := by
  obtain ⟨p, q, ho, hqTop, ht, h0⟩ := odd_e_approximants
  let e := Real.exp 1
  let t (i : ℕ) := (q i : ℝ) * ((p i : ℝ) - e * (q i : ℝ))
  let r (i : ℕ) := (p i : ℝ) / (q i : ℝ)
  have he : 0 < e := Real.exp_pos _
  have he1 : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  obtain ⟨d, hd, hscale⟩ := odd_scale (t := t) ht h0 (mul_pos he hL)
  have hq1 (i) : 1 ≤ (q i : ℝ) := by
    obtain ⟨k, hk⟩ := (ho i).2
    exact_mod_cast (show 1 ≤ q i by omega)
  have hq (i) : 0 < (q i : ℝ) := lt_of_lt_of_le zero_lt_one (hq1 i)
  have hd1 (i) : 1 ≤ d i := by obtain ⟨k, hk⟩ := hd i; omega
  have hp (i) : e * (q i : ℝ) < p i := sub_pos.mp (pos_of_mul_pos_right (ht i) (hq i).le)
  have hr (i) : e < r i := (lt_div_iff₀ (hq i)).2 (hp i)
  have hid (i) : (q i : ℝ) ^ 2 * (r i - e) = t i := by
    dsimp [r, t]; field_simp [(hq i).ne']
  have hrt : Tendsto r atTop (𝓝 e) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := e)).add h0) (fun i => (hr i).le)
    intro i
    have hsq : 1 ≤ (q i : ℝ) ^ 2 := one_le_pow₀ (hq1 i)
    have hb := mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr (hr i).le)
    rw [hid] at hb; change r i ≤ e + t i; linarith
  choose m hm using fun i => (hd i).mul (ho i).1
  choose b hb using fun i => (hd i).mul (ho i).2
  let n (i : ℕ) := b i + 1
  have hden (i) : 2 * (n i : ℝ) - 1 = (d i : ℝ) * (q i : ℝ) := by
    have h : (d i : ℝ) * (q i : ℝ) = 2 * (b i : ℝ) + 1 := by exact_mod_cast hb i
    dsimp only [n]; push_cast; linarith only [h]
  have hnum (i) : 2 * (m i : ℝ) + 1 = (d i : ℝ) * (p i : ℝ) := by exact_mod_cast (hm i).symm
  have hratio (i) : (2 * (m i : ℝ) + 1) / (2 * (n i : ℝ) - 1) = r i := by
    have hd0 : d i ≠ 0 := by have := hd1 i; omega
    rw [hden, hnum]; exact mul_div_mul_left _ _ (by exact_mod_cast hd0)
  refine ⟨n, m, tendsto_atTop.2 (fun N => ?_), .of_forall (fun i => ?_), ?_, ?_⟩
  · filter_upwards [tendsto_atTop.1 hqTop (2 * N)] with i hi
    have hdq : q i ≤ d i * q i := by simpa using Nat.mul_le_mul_right (q i) (hd1 i)
    have := hb i; dsimp [n]; omega
  · have hqe : (q i : ℝ) < e * (q i : ℝ) := by simpa using mul_lt_mul_of_pos_right he1 (hq i)
    have hpq : q i < p i := by exact_mod_cast hqe.trans (hp i)
    have hlt := Nat.mul_lt_mul_of_pos_left hpq (hd1 i)
    have := hm i; have := hb i; dsimp [n]; omega
  · simpa only [hratio] using hrt
  · have hpunct : Tendsto r atTop (𝓝[≠] e) :=
      tendsto_nhdsWithin_iff.mpr ⟨hrt, .of_forall (fun i => (hr i).ne')⟩
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log he.ne')).comp hpunct
    have hlog : Tendsto (fun i => (Real.log (r i) - 1) / (r i - e)) atTop (𝓝 e⁻¹) := by
      simpa [Function.comp_def, slope_def_field, e] using hslope
    have hfinal := hscale.mul hlog
    rw [show e * L * e⁻¹ = L by field_simp] at hfinal
    apply hfinal.congr' (Filter.Eventually.of_forall (fun i => ?_))
    rw [hratio, hden, ← hid]
    field_simp [(sub_pos.mpr (hr i)).ne']

-- A telescoping estimate retains the second-order midpoint correction.
namespace Midpoint

noncomputable section

open Filter Real
open scoped Topology BigOperators

private def err (x : ℝ) : ℝ :=
  2 * x / (2 + x) - log (1 + x) + (x ^ 2 - (x / (1 + x)) ^ 2) / 24

private def gap (x : ℝ) : ℝ := x ^ 3 - (x / (1 + x)) ^ 3

private lemma nonneg_from_deriv {f : ℝ → ℝ} (hf : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun y hy => (hd y hy).1.continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).1.differentiableWithinAt)
    (fun y hy => (hd y (interior_subset hy)).2)
  simpa [hf] using hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx

private lemma err_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ err x ∧ err x ≤ gap x := by
  have derivatives (t : ℝ) (ht : 0 ≤ t) :
      (DifferentiableAt ℝ err t ∧ 0 ≤ deriv err t) ∧
      (DifferentiableAt ℝ (fun s => gap s - err s) t ∧
        0 ≤ deriv (fun s => gap s - err s) t) := by
    have h₁ : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have h₂ : HasDerivAt (fun s : ℝ => 2 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 2
    have a : 0 < 1 + t := by linarith
    have b : 0 < 2 + t := by linarith
    have h := hasDerivAt_id t
    have hr := h.div h₁ a.ne'
    have he := (((h.const_mul 2).div h₂ b.ne').sub ((Real.hasDerivAt_log a.ne').comp t h₁)).add
      (((h.pow 2).sub (hr.pow 2)).div_const 24)
    have hg := ((h.pow 3).sub (hr.pow 3)).sub he
    refine ⟨⟨he.differentiableAt, le_trans ?_ he.deriv.ge⟩,
      hg.differentiableAt, le_trans ?_ hg.deriv.ge⟩
    -- Clearing positive denominators gives polynomials with nonnegative coefficients.
    all_goals
      dsimp
      field_simp
      ring_nf
      positivity
  refine ⟨nonneg_from_deriv (by norm_num [err]) (fun t ht => (derivatives t ht).1) hx, ?_⟩
  exact sub_nonneg.mp (nonneg_from_deriv (f := fun t => gap t - err t)
    (by norm_num [gap, err]) (fun t ht => (derivatives t ht).2) hx)

private def center (t : ℝ) : ℝ := log t + (t ^ 2)⁻¹ / 6
private def major (t : ℝ) : ℝ := center t - 8 * (t ^ 3)⁻¹

-- With x = 2/t, the next endpoint t + 2 corresponds to x / (1 + x).
private lemma cell {t : ℝ} (ht : 0 < t) :
    center (t + 2) - center t ≤ 2 / (t + 1) ∧
    2 / (t + 1) ≤ major (t + 2) - major t := by
  have h₁ : 1 + 2 / t = (t + 2) / t := by field_simp
  have h₂ : 2 + 2 / t = 2 * (t + 1) / t := by field_simp
  have e : err (2 / t) = 2 / (t + 1) - (center (t + 2) - center t) := by
    unfold err center
    rw [h₁, h₂, Real.log_div (by positivity) ht.ne']
    field_simp
    ring
  have g : gap (2 / t) = 8 * (t ^ 3)⁻¹ - 8 * ((t + 2) ^ 3)⁻¹ := by
    unfold gap
    rw [h₁]
    field_simp
    ring
  obtain ⟨lo, hi⟩ := err_bounds (x := 2 / t) (by positivity)
  rw [e] at lo hi
  rw [g] at hi
  unfold major
  exact ⟨by linarith, by linarith⟩

private def cut (k : ℕ) : ℝ := 2 * (k : ℝ) - 1

private lemma cut_succ (k : ℕ) : cut (k + 1) = 2 * (k : ℝ) + 1 := by
  simp [cut]; ring

private lemma telescope {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    center (cut (m + 1)) - center (cut n) ≤ ∑ k ∈ Finset.Icc n m, (k : ℝ)⁻¹ ∧
    (∑ k ∈ Finset.Icc n m, (k : ℝ)⁻¹) ≤ major (cut (m + 1)) - major (cut n) := by
  have d (k : ℕ) (hk : 1 ≤ k) :
      center (cut (k + 1)) - center (cut k) ≤ (k : ℝ)⁻¹ ∧
      (k : ℝ)⁻¹ ≤ major (cut (k + 1)) - major (cut k) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h := cell (t := cut k) (by unfold cut; linarith)
    have a : cut k + 2 = cut (k + 1) := by rw [cut_succ]; unfold cut; ring
    have b : 2 / (cut k + 1) = (k : ℝ)⁻¹ := by unfold cut; field_simp; ring
    simpa only [a, b] using h
  induction m, hm using Nat.le_induction with
  | base => simpa using d n hn
  | succ m hnm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : n ≤ m + 1)]
    obtain ⟨lo, hi⟩ := d (m + 1) (by omega)
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma scaled {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (lo : center b - center a ≤ s) (hi : s ≤ major b - major a) :
    (((b / a) ^ 2)⁻¹ - 1) / 6 ≤ a ^ 2 * (s - log (b / a)) ∧
    a ^ 2 * (s - log (b / a)) ≤ (((b / a) ^ 2)⁻¹ - 1) / 6 + 8 / a := by
  have idn : a ^ 2 * (s - log (b / a)) =
      (((b / a) ^ 2)⁻¹ - 1) / 6 + a ^ 2 * (s - (center b - center a)) := by
    rw [Real.log_div hb.ne' ha.ne']
    unfold center
    field_simp
    ring
  have h : s - (center b - center a) ≤ 8 * (a ^ 3)⁻¹ := by
    unfold major at hi
    have : 0 ≤ (b ^ 3)⁻¹ := by positivity
    linarith
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  have eq : a ^ 2 * (8 * (a ^ 3)⁻¹) = 8 / a := by field_simp
  rw [eq] at h'
  rw [idn]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr lo)),
    add_le_add_right h' _⟩

/-- The scaled midpoint logarithm error tends to $((\exp 1)^{-2}-1)/6$
when the lower endpoint tends to infinity and the endpoint ratio tends to $\exp 1$. -/
private theorem harmonic_midpoint_limit (n m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hnm : ∀ᶠ i in atTop, n i ≤ m i)
    (hr : Tendsto (fun i => (2 * (m i : ℝ) + 1) / (2 * (n i : ℝ) - 1))
      atTop (𝓝 (Real.exp 1))) :
    Tendsto (fun i => (2 * (n i : ℝ) - 1) ^ 2 *
      ((∑ k ∈ Finset.Icc (n i) (m i), (k : ℝ)⁻¹) -
        Real.log ((2 * (m i : ℝ) + 1) / (2 * (n i : ℝ) - 1))))
      atTop (𝓝 ((((Real.exp 1) ^ 2)⁻¹ - 1) / 6)) := by
  let r (i : ℕ) := (2 * (m i : ℝ) + 1) / (2 * (n i : ℝ) - 1)
  let c (i : ℕ) := ((r i ^ 2)⁻¹ - 1) / 6
  let z (i : ℕ) := cut (n i) ^ 2 * ((∑ k ∈ Finset.Icc (n i) (m i), (k : ℝ)⁻¹) - log (r i))
  have hc : Tendsto c atTop (𝓝 ((((Real.exp 1) ^ 2)⁻¹ - 1) / 6)) :=
    (((hr.pow 2).inv₀ (by positivity)).sub_const 1).div_const 6
  have ht : Tendsto (fun i => cut (n i)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hn).eventually_ge_atTop (b + 1 : ℝ)] with i hi
    change b ≤ 2 * (n i : ℝ) - 1
    change b + 1 ≤ (n i : ℝ) at hi
    linarith [Nat.cast_nonneg (α := ℝ) (n i)]
  have hsmall : Tendsto (fun i => 8 / cut (n i)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (8 : ℝ))).mul (tendsto_inv_atTop_zero.comp ht)
  have bounds : ∀ᶠ i in atTop, c i ≤ z i ∧ z i ≤ c i + 8 / cut (n i) := by
    filter_upwards [hn.eventually_ge_atTop 1, hnm] with i hi hij
    obtain ⟨lo, up⟩ := telescope hi hij
    rw [cut_succ] at lo up
    have hi' : (1 : ℝ) ≤ n i := by exact_mod_cast hi
    exact scaled (by linarith) (by positivity) lo up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hc (by simpa using hc.add hsmall)
    (bounds.mono fun _ hb => hb.1) (bounds.mono fun _ hb => hb.2)

end

end Midpoint

private theorem overshoot_le {n m : ℕ} (h : 1 ≤ harmonicBlock n m) :
    blockOvershoot n ≤ harmonicBlock n m - 1 := by
  have hm : leastBlockEnd n ≤ m := Nat.sInf_le h
  apply sub_le_sub_right
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm)
    (fun _ _ _ => by positivity)

/--
**Harmonic blocks can exceed one by o(1/n²).** For every real $\delta > 0$ there are infinitely
many $n$ with $n^2 \varepsilon(n) < \delta$, where $\varepsilon(n) = \sum_{k=n}^{m(n)} 1/k - 1$ and
$m(n)$ is the least $m$ with $\sum_{k=n}^{m} 1/k \ge 1$.

This is the statement recorded as a proposition in
[Erdős Problem 314](liminf-squared-overshoot-zero.md).

Source: T. F. Bloom, Erdős Problems, Problem #314, https://www.erdosproblems.com/314 (page last
edited 23 January 2026; records the problem as proved, crediting J. Lim and S. Steinerberger).

Source: P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
(1980), p. 41.

Source: J. Lim and S. Steinerberger, On differences of two harmonic numbers, arXiv:2405.11354v3
(2024), Theorem 1, https://arxiv.org/abs/2405.11354v3; published in Mathematika 71 (2025),
https://doi.org/10.1112/mtk.70009.
-/
public theorem liminfSquaredOvershootZero_holds : liminfSquaredOvershootZero := by
  intro δ hδ
  let C := (((Real.exp 1) ^ 2)⁻¹ - 1) / 6
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hC : C ≤ 0 := by
    have h := inv_anti₀ zero_lt_one (show 1 ≤ (Real.exp 1) ^ 2 by nlinarith)
    dsimp [C]; simp only [inv_one] at h; linarith
  obtain ⟨n, m, hn, hnm, hr, hs⟩ := scaled_log_limit (δ / 2 - C) (by linarith)
  have htotal : Tendsto (fun i => (2 * (n i : ℝ) - 1) ^ 2 *
      ((harmonicBlock (n i) (m i) : ℝ) - 1)) atTop (𝓝 (δ / 2)) := by
    convert (Midpoint.harmonic_midpoint_limit n m hn hnm hr).add hs using 1
    · ext i
      simp only [harmonicBlock, Rat.cast_sum, one_div, Rat.cast_inv, Rat.cast_natCast]
      ring
    · congr 1; dsimp [C]; ring
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨i, hi, hp, hl, hu⟩ := ((hn.eventually_ge_atTop N).and
    ((hn.eventually_ge_atTop 1).and ((htotal.eventually (Ioi_mem_nhds (half_pos hδ))).and
      (htotal.eventually (Iio_mem_nhds (half_lt_self hδ)))))).exists
  have hpos : 0 < (harmonicBlock (n i) (m i) : ℝ) - 1 :=
    pos_of_mul_pos_right hl (sq_nonneg _)
  have hcast : (1 : ℚ) ≤ harmonicBlock (n i) (m i) := by exact_mod_cast (by linarith :
    (1 : ℝ) ≤ (harmonicBlock (n i) (m i) : ℝ))
  have hmin : (blockOvershoot (n i) : ℝ) ≤ (harmonicBlock (n i) (m i) : ℝ) - 1 := by
    exact_mod_cast overshoot_le hcast
  have hp' : (1 : ℝ) ≤ n i := by exact_mod_cast hp
  refine ⟨n i, hi, (mul_le_mul_of_nonneg_left hmin (sq_nonneg _)).trans_lt ?_⟩
  exact (mul_le_mul_of_nonneg_right (by gcongr; linarith : (n i : ℝ) ^ 2 ≤
    (2 * (n i : ℝ) - 1) ^ 2) hpos.le).trans_lt hu

end MathlibExt.NumberTheory.HarmonicBlockOvershootErdosProblem314Wanted
