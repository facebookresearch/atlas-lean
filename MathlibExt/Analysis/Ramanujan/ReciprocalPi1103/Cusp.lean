/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Legendre
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The cusp (logarithmic) connection constant for `F = ₂F₁(1/4, 3/4; 1; ·)`

Main results, with `₂F₁` Mathlib's `ordinaryHypergeometric`:
* `tendsto_cusp_ordinaryHypergeometric`: as `x → 0⁺`,
  `₂F₁(1/4, 3/4; 1; 1 - x) / ₂F₁(1/4, 3/4; 1; x) - (log 64 - log x) / (√2 π) → 0`,
  equivalently `F(y) + log(1 - y) / (√2 π) → log 64 / (√2 π)` as `y → 1⁻`;
* `G_eq` (Gauss's summation theorem): `₂F₁(1/4, 3/4; c; 1) = Γ(c)Γ(c-1)/(Γ(c-1/4)Γ(c-3/4))`
  for `c > 1`.

Route (all elementary, no Euler integral).
1. Gauss's summation theorem `₂F₁(1/4, 3/4; c; 1) = Γ(c)Γ(c-1)/(Γ(c-1/4)Γ(c-3/4))` for `c > 1`,
   by Gauss's contiguous relation for `G(c) = ₂F₁(1/4, 3/4; c; 1)`,
   `c(c-1) G(c) = (c-1/4)(c-3/4) G(c+1)` (a telescoping
   identity between the terms), iteration, `G(c+m) → 1`, and Euler's limit formula for `Γ`.
2. With `c = 1 + s`, the telescoping identity `∑_{n≥1} n!/(n (1+s)_n) = 1/s` gives
   `G(1+s) - L/s = 1 + ∑_{n≥1} (aₙ - L/n) · n!/(1+s)_n`, `L = 1/(√2π)`, and
   `G(1+s) - L/s = (H(s) - H(0))/s` with `H(s) = Γ(1+s)² / (Γ(2s+1/2) 2^{1/2-2s} √π)`
   (Legendre duplication).  `H'(0) = 6 L log 2` from `Γ'(1) = -γ` and
   `Γ'(1/2) = -√π (γ + 2 log 2)`.
3. `n aₙ ≤ L` (the sequence `n aₙ` increases to `L`), so every `aₙ - L/n ≤ 0`, and a monotone
   limit argument gives `∑_{n≥1} (aₙ - L/n) = 6 L log 2 - 1`.
4. Abel's limit theorem then gives `F(y) + L log(1-y) → 6 L log 2 = L log 64`.
-/

@[expose] public section

open Filter Topology Finset Real

noncomputable section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Legendre14

/- `L = 1/(√2 π)`. -/
private abbrev Lc : ℝ := 1 / (√2 * π)

/-! ### Rising factorials `(x)ₙ = (ascPochhammer ℝ n).eval x` -/

-- Local shorthand for Mathlib's rising factorial `(ascPochhammer ℝ n).eval x`.
private abbrev P (x : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval x

private lemma P_eq_prod (x : ℝ) (n : ℕ) : P x n = ∏ j ∈ range n, (x + j) := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P, ascPochhammer_succ_eval, ← P, ih, prod_range_succ]

private lemma P_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < P x n := ascPochhammer_pos n x hx

private lemma P_zero (x : ℝ) : P x 0 = 1 := by simp [P]

private lemma P_succ (x : ℝ) (n : ℕ) : P x (n + 1) = P x n * (x + n) := ascPochhammer_succ_eval n x

private lemma P_succ' (x : ℝ) (n : ℕ) : P x (n + 1) = x * P (x + 1) n := by
  rw [P_eq_prod, P_eq_prod]
  rw [prod_range_succ', mul_comm]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  exact prod_congr rfl (fun i _ => by ring)

private lemma P_one (n : ℕ) : P 1 n = (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [P_succ, ih, Nat.factorial_succ]; push_cast; ring

private lemma P_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) : P x n ≤ P y n := by
  rw [P_eq_prod, P_eq_prod]
  gcongr with j hj

/-! ### Terms of `₂F₁(1/4, 3/4; c; 1)` and the weights `n!/(c)_n` -/

/- `ω c n = n! / (c)_n`. -/
private def ω (c : ℝ) (n : ℕ) : ℝ := (Nat.factorial n : ℝ) / P c n

-- Local shorthand for the coefficients of `₂F₁(1/4, 3/4; c; ·)`.
private abbrev t (c : ℝ) (n : ℕ) : ℝ := ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) c n

private lemma t_eq_P (c : ℝ) (n : ℕ) :
    t c n = P (1 / 4) n * P (3 / 4) n / ((Nat.factorial n : ℝ) * P c n) := by
  change (n.factorial : ℝ)⁻¹ * P (1 / 4) n * P (3 / 4) n * (P c n)⁻¹ = _
  field_simp

private lemma a_eq_P (n : ℕ) : a n = P (1 / 4) n * P (3 / 4) n / ((Nat.factorial n : ℝ) ^ 2) := by
  rw [a_eq_prod, P_eq_prod, P_eq_prod]

private lemma t_eq (c : ℝ) (hc : 0 < c) (n : ℕ) : t c n = a n * ω c n := by
  have h1 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h2 : P c n ≠ 0 := (P_pos hc n).ne'
  rw [t_eq_P, a_eq_P, ω]
  field_simp

private lemma t_zero (c : ℝ) : t c 0 = 1 := by simp [t_eq_P, P_zero]

private lemma ω_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < ω c n := by
  unfold ω; have := P_pos hc n; positivity

private lemma ω_succ {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ω c (n + 1) = ω c n * (((n : ℝ) + 1) / (c + n)) := by
  have h2 : P c n ≠ 0 := (P_pos hc n).ne'
  have h3 : c + n ≠ 0 := by positivity
  rw [ω, ω, P_succ, Nat.factorial_succ]
  push_cast
  field_simp

private lemma ω_le_one {c : ℝ} (hc : 1 ≤ c) (n : ℕ) : ω c n ≤ 1 := by
  have := P_mono (by norm_num : (0 : ℝ) < 1) hc n
  rw [P_one] at this
  unfold ω
  rw [div_le_one (P_pos (by linarith) n)]
  exact this

private lemma ω_telescope {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (c - 1) * (ω c (n + 1) / ((n : ℝ) + 1)) = ω c n - ω c (n + 1) := by
  rw [ω_succ hc]
  have h3 : c + n ≠ 0 := by positivity
  have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma ω_partial {c : ℝ} (hc : 0 < c) (N : ℕ) :
    (c - 1) * ∑ n ∈ range N, ω c (n + 1) / ((n : ℝ) + 1) = 1 - ω c N := by
  induction N with
  | zero => simp [ω, P_zero]
  | succ N ih => rw [sum_range_succ, mul_add, ih, ω_telescope hc]; ring

/- `ω c n → 0` for `c > 1` (Euler's limit formula). -/
private lemma tendsto_ω {c : ℝ} (hc : 1 < c) : Tendsto (ω c) atTop (𝓝 0) := by
  have hc0 : 0 < c := by linarith
  have hGS := Real.GammaSeq_tendsto_Gamma c
  have hq : Tendsto (fun n : ℕ => ((n : ℝ) / (n + c))⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
    (tendsto_natCast_div_add_atTop c).inv₀ one_ne_zero
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(c - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlim := (hGS.mul hq).mul hp
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hP := P_pos hc0 n
  have hcn : c + n ≠ 0 := by positivity
  have hrp : (n : ℝ) ^ c * (n : ℝ) ^ (-(c - 1)) = n := by
    rw [← Real.rpow_add hn']; norm_num
  simp only [Real.GammaSeq, ω]
  have hPs : ∏ j ∈ range (n + 1), (c + j) = P c n * (c + n) := by rw [← P_eq_prod, P_succ]
  rw [hPs]
  have : (n : ℝ) + c ≠ 0 := by positivity
  field_simp
  have hre : (n : ℝ) ^ c * ((n : ℝ) + c) * (n : ℝ) ^ (-(c - 1)) =
      ((n : ℝ) + c) * ((n : ℝ) ^ c * (n : ℝ) ^ (-(c - 1))) := by ring
  rw [hre, hrp]
  ring

/- `∑_{n ≥ 1} ω c n / n = 1/(c-1)` for `c > 1`. -/
private lemma hasSum_ω_div {c : ℝ} (hc : 1 < c) :
    HasSum (fun n : ℕ => ω c (n + 1) / ((n : ℝ) + 1)) (1 / (c - 1)) := by
  have hc0 : 0 < c := by linarith
  have hc1 : c - 1 ≠ 0 := by linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by have := ω_pos hc0 (n + 1); positivity)]
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_ω hc)).div_const (c - 1)
  rw [sub_zero] at h
  refine h.congr (fun N => ?_)
  rw [← ω_partial hc0 N]
  field_simp

/-! ### `n aₙ` increases to `L` -/

private lemma e_mono : Monotone e := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  simp only [e]
  rw [a_succ]
  have ha := a_nonneg n
  have h : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) /
      ((n : ℝ) + 1) ^ 2) := by
    push_cast
    rw [show ((n : ℝ) + 1) * (((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) ^ 2) =
      ((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc (n : ℝ) * a n ≤ (((n + 1 : ℕ) : ℝ) * (((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) /
      ((n : ℝ) + 1) ^ 2)) * a n := mul_le_mul_of_nonneg_right h ha
    _ = _ := by ring

private lemma tendsto_e : Tendsto e atTop (𝓝 Lc) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_b.congr (fun n => ?_)
  simp [e]

private lemma e_le (n : ℕ) : e n ≤ Lc := e_mono.ge_of_tendsto tendsto_e n

private lemma a_succ_le (n : ℕ) : a (n + 1) ≤ Lc / ((n : ℝ) + 1) := by
  have h := e_le (n + 1)
  simp only [e] at h
  push_cast at h
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### Gauss's summation theorem for `₂F₁(1/4, 3/4; c; 1)`, `c > 1` -/

private lemma t_nonneg {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < t c n := by
  rw [t_eq_P]
  have := P_pos (by norm_num : (0 : ℝ) < 1 / 4) n
  have := P_pos (by norm_num : (0 : ℝ) < 3 / 4) n
  have := P_pos hc n
  positivity

private lemma t_succ_le {c : ℝ} (hc : 1 < c) (n : ℕ) :
    t c (n + 1) ≤ Lc * (ω c (n + 1) / ((n : ℝ) + 1)) := by
  rw [t_eq c (by linarith)]
  have := a_succ_le n
  have hω := ω_pos (by linarith : (0 : ℝ) < c) (n + 1)
  calc a (n + 1) * ω c (n + 1) ≤ Lc / ((n : ℝ) + 1) * ω c (n + 1) :=
        mul_le_mul_of_nonneg_right this hω.le
    _ = _ := by ring

private lemma summable_t {c : ℝ} (hc : 1 < c) : Summable (t c) := by
  rw [← summable_nat_add_iff (f := t c) 1]
  refine Summable.of_nonneg_of_le (fun n => (t_nonneg (by linarith) _).le) (t_succ_le hc)
    ((hasSum_ω_div hc).summable.mul_left Lc)

-- Local shorthand for `₂F₁(1/4, 3/4; c; 1)`.
private abbrev G (c : ℝ) : ℝ := ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) c (1 : ℝ)

private lemma G_eq_tsum (c : ℝ) : G c = ∑' n : ℕ, t c n := by
  rw [G, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  exact tsum_congr fun n => by rw [one_pow, smul_eq_mul, mul_one]

private lemma t_rel {c : ℝ} (hc : 0 < c) (n : ℕ) :
    c * (c - 1) * t c n - (c - 1 / 4) * (c - 3 / 4) * t (c + 1) n =
      c * n * t c n - c * ((n : ℝ) + 1) * t c (n + 1) := by
  have h1 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h2 : P c n ≠ 0 := (P_pos hc n).ne'
  have hcn : c + n ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hP1 : P (c + 1) n = P c n * (c + n) / c := by
    have := P_succ' c n
    rw [P_succ] at this
    field_simp
    linarith
  have hc' : c ≠ 0 := hc.ne'
  simp only [t_eq_P]
  rw [hP1, P_succ, P_succ, P_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma t_partial {c : ℝ} (hc : 0 < c) (N : ℕ) :
    c * (c - 1) * ∑ n ∈ range N, t c n - (c - 1 / 4) * (c - 3 / 4) * ∑ n ∈ range N, t (c + 1) n
      = - (c * N * t c N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    have := t_rel hc N
    push_cast
    linear_combination ih + this

private lemma tendsto_boundary {c : ℝ} (hc : 1 < c) :
    Tendsto (fun N : ℕ => c * N * t c N) atTop (𝓝 0) := by
  have hc0 : 0 < c := by linarith
  have hup : Tendsto (fun N : ℕ => c * Lc * ω c N) atTop (𝓝 0) := by
    have := (tendsto_ω hc).const_mul (c * Lc)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun N => ?_)
    (fun N => ?_)
  · have := t_nonneg hc0 N
    positivity
  · rw [t_eq c hc0]
    have he := e_le N
    simp only [e] at he
    have hω := ω_pos hc0 N
    calc c * N * (a N * ω c N) = c * ((N : ℝ) * a N) * ω c N := by ring
      _ ≤ c * Lc * ω c N := by gcongr

private lemma G_rel {c : ℝ} (hc : 1 < c) :
    c * (c - 1) * G c = (c - 1 / 4) * (c - 3 / 4) * G (c + 1) := by
  have hc0 : 0 < c := by linarith
  have h1 := (summable_t hc).hasSum.tendsto_sum_nat
  have h2 := (summable_t (by linarith : 1 < c + 1)).hasSum.tendsto_sum_nat
  have hl := (h1.const_mul (c * (c - 1))).sub (h2.const_mul ((c - 1 / 4) * (c - 3 / 4)))
  have hr : Tendsto (fun N : ℕ => -(c * N * t c N)) atTop (𝓝 0) := by
    simpa using (tendsto_boundary hc).neg
  have := tendsto_nhds_unique (hl.congr (fun N => t_partial hc0 N)) hr
  simp only [G_eq_tsum]
  linarith

private lemma t_le_shift {c : ℝ} (hc : 0 < c) (m : ℝ) (hm : 0 ≤ m) (n : ℕ) :
    t (c + m) (n + 1) ≤ c / (c + m) * t c (n + 1) := by
  have hcm : 0 < c + m := by linarith
  have hA := P_pos (by norm_num : (0 : ℝ) < 1 / 4) (n + 1)
  have hB := P_pos (by norm_num : (0 : ℝ) < 3 / 4) (n + 1)
  have hf : (0 : ℝ) < Nat.factorial (n + 1) := by positivity
  have hPc := P_pos hc (n + 1)
  have hPcm := P_pos hcm (n + 1)
  have hkey : (c + m) * P c (n + 1) ≤ c * P (c + m) (n + 1) := by
    rw [P_succ' c, P_succ' (c + m)]
    have := P_mono (by linarith : (0 : ℝ) < c + 1) (by linarith : c + 1 ≤ c + m + 1) n
    have hp := P_pos (by linarith : (0 : ℝ) < c + 1) n
    calc (c + m) * (c * P (c + 1) n) = (c * (c + m)) * P (c + 1) n := by ring
      _ ≤ (c * (c + m)) * P (c + m + 1) n := mul_le_mul_of_nonneg_left this (by positivity)
      _ = c * ((c + m) * P (c + m + 1) n) := by ring
  simp only [t_eq_P]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have hAB : 0 ≤ P (1 / 4) (n + 1) * P (3 / 4) (n + 1) * (Nat.factorial (n + 1) : ℝ) := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hkey hAB]

private lemma tendsto_G_shift {c : ℝ} (hc : 1 < c) :
    Tendsto (fun m : ℕ => G (c + m)) atTop (𝓝 1) := by
  have hc0 : 0 < c := by linarith
  have hsplit : ∀ m : ℕ, G (c + m) = 1 + ∑' n : ℕ, t (c + m) (n + 1) := by
    intro m
    rw [G_eq_tsum, (summable_t (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)).tsum_eq_zero_add,
      t_zero]
  have hbound : ∀ m : ℕ, ∑' n : ℕ, t (c + m) (n + 1) ≤ c / (c + m) * G c := by
    intro m
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hs1 : Summable (fun n : ℕ => t (c + m) (n + 1)) :=
      (summable_nat_add_iff (f := t (c + m)) 1).mpr (summable_t (by linarith))
    have hs2 : Summable (fun n : ℕ => t c (n + 1)) :=
      (summable_nat_add_iff (f := t c) 1).mpr (summable_t hc)
    calc ∑' n : ℕ, t (c + m) (n + 1) ≤ ∑' n : ℕ, c / (c + m) * t c (n + 1) :=
          hs1.tsum_le_tsum (fun n => t_le_shift hc0 m hm n) (hs2.mul_left _)
      _ = c / (c + m) * ∑' n : ℕ, t c (n + 1) := tsum_mul_left
      _ ≤ c / (c + m) * G c := by
          gcongr
          rw [G_eq_tsum, (summable_t hc).tsum_eq_zero_add, t_zero]
          linarith
  have hlow : ∀ m : ℕ, 1 ≤ G (c + m) := by
    intro m
    rw [hsplit m]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have : 0 ≤ ∑' n : ℕ, t (c + m) (n + 1) :=
      tsum_nonneg (fun n => (t_nonneg (by linarith) _).le)
    linarith
  have hdiv : Tendsto (fun m : ℕ => c / (c + m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ c tendsto_natCast_atTop_atTop)
  have hup : Tendsto (fun m : ℕ => 1 + c / (c + m) * G c) atTop (𝓝 1) := by
    simpa using (hdiv.mul_const (G c)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hlow (fun m => ?_)
  rw [hsplit m]
  linarith [hbound m]

/- The ratio of Pochhammer products appearing in the iterated contiguous relation. -/
private def R (c : ℝ) (m : ℕ) : ℝ :=
  P (c - 1 / 4) m * P (c - 3 / 4) m / (P c m * P (c - 1) m)

private lemma G_iter {c : ℝ} (hc : 1 < c) (m : ℕ) : G c = R c m * G (c + m) := by
  induction m with
  | zero => simp [R, P_zero]
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hcm : 1 < c + m := by linarith
    have hrel := G_rel hcm
    have h1 : 0 < c + m := by linarith
    have h2 : 0 < c + m - 1 := by linarith
    have hP1 := P_pos (by linarith : (0 : ℝ) < c) m
    have hP2 := P_pos (by linarith : (0 : ℝ) < c - 1) m
    rw [ih, R, R, P_succ, P_succ, P_succ, P_succ]
    push_cast
    have e1 : c - 1 / 4 + m = c + m - 1 / 4 := by ring
    have e2 : c - 3 / 4 + m = c + m - 3 / 4 := by ring
    have e3 : c - 1 + m = c + m - 1 := by ring
    have e4 : c + (m + 1) = c + m + 1 := by ring
    rw [e1, e2, e3, e4]
    have hG : G (c + m) = (c + m - 1 / 4) * (c + m - 3 / 4) * G (c + m + 1) /
        ((c + m) * (c + m - 1)) := by
      field_simp
      linarith
    rw [hG]
    field_simp

private lemma GammaSeq_pos {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) : 0 < Real.GammaSeq x n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Real.GammaSeq
  have := P_pos hx (n + 1)
  rw [P_eq_prod] at this
  have : (0 : ℝ) < (n : ℝ) ^ x := Real.rpow_pos_of_pos hn' x
  positivity

private lemma P_eq_GS {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    P x (n + 1) = (n : ℝ) ^ x * (Nat.factorial n : ℝ) / Real.GammaSeq x n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hP := P_pos hx (n + 1)
  have hr : (0 : ℝ) < (n : ℝ) ^ x := Real.rpow_pos_of_pos hn' x
  have hf : (0 : ℝ) < Nat.factorial n := by positivity
  unfold Real.GammaSeq
  rw [← P_eq_prod]
  field_simp

private lemma R_eq {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : n ≠ 0) :
    R c (n + 1) = Real.GammaSeq c n * Real.GammaSeq (c - 1) n /
      (Real.GammaSeq (c - 1 / 4) n * Real.GammaSeq (c - 3 / 4) n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have g1 := GammaSeq_pos (by linarith : (0 : ℝ) < c) hn
  have g2 := GammaSeq_pos (by linarith : (0 : ℝ) < c - 1) hn
  have g3 := GammaSeq_pos (by linarith : (0 : ℝ) < c - 1 / 4) hn
  have g4 := GammaSeq_pos (by linarith : (0 : ℝ) < c - 3 / 4) hn
  have hf : (0 : ℝ) < Nat.factorial n := by positivity
  have hrp : (n : ℝ) ^ c * (n : ℝ) ^ (c - 1) = (n : ℝ) ^ (c - 1 / 4) * (n : ℝ) ^ (c - 3 / 4) := by
    rw [← Real.rpow_add hn', ← Real.rpow_add hn']; ring_nf
  have r1 : (0 : ℝ) < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn' _
  have r2 : (0 : ℝ) < (n : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos hn' _
  have r3 : (0 : ℝ) < (n : ℝ) ^ (c - 1 / 4) := Real.rpow_pos_of_pos hn' _
  have r4 : (0 : ℝ) < (n : ℝ) ^ (c - 3 / 4) := Real.rpow_pos_of_pos hn' _
  rw [R, P_eq_GS (by linarith) hn, P_eq_GS (by linarith) hn, P_eq_GS (by linarith) hn,
    P_eq_GS (by linarith) hn]
  generalize Real.GammaSeq c n = G1 at *
  generalize Real.GammaSeq (c - 1) n = G2 at *
  generalize Real.GammaSeq (c - 1 / 4) n = G3 at *
  generalize Real.GammaSeq (c - 3 / 4) n = G4 at *
  generalize (n : ℝ) ^ c = u1 at *
  generalize (n : ℝ) ^ (c - 1) = u2 at *
  generalize (n : ℝ) ^ (c - 1 / 4) = u3 at *
  generalize (n : ℝ) ^ (c - 3 / 4) = u4 at *
  generalize (Nat.factorial n : ℝ) = f at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  linarith [hrp]

private theorem G_eq' {c : ℝ} (hc : 1 < c) :
    G c = Real.Gamma c * Real.Gamma (c - 1) /
      (Real.Gamma (c - 1 / 4) * Real.Gamma (c - 3 / 4)) := by
  have hne : Real.Gamma (c - 1 / 4) * Real.Gamma (c - 3 / 4) ≠ 0 :=
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))).ne'
  have hR : Tendsto (fun n : ℕ => R c (n + 1)) atTop
      (𝓝 (Real.Gamma c * Real.Gamma (c - 1) /
        (Real.Gamma (c - 1 / 4) * Real.Gamma (c - 3 / 4)))) := by
    have := ((Real.GammaSeq_tendsto_Gamma c).mul (Real.GammaSeq_tendsto_Gamma (c - 1))).div
      ((Real.GammaSeq_tendsto_Gamma (c - 1 / 4)).mul (Real.GammaSeq_tendsto_Gamma (c - 3 / 4)))
      hne
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (R_eq hc hn).symm
  have hGs : Tendsto (fun n : ℕ => G (c + ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) :=
    (tendsto_G_shift hc).comp (tendsto_add_atTop_nat 1)
  have hprod := hR.mul hGs
  rw [mul_one] at hprod
  have hconst : Tendsto (fun _ : ℕ => G c) atTop (𝓝 (G c)) := tendsto_const_nhds
  refine tendsto_nhds_unique hconst (hprod.congr (fun n => ?_))
  exact (G_iter hc (n + 1)).symm

/-- **Gauss's summation theorem** for `₂F₁(1/4, 3/4; c; 1)`: for `c > 1`,
`₂F₁(1/4, 3/4; c; 1) = Γ(c) Γ(c - 1) / (Γ(c - 1/4) Γ(c - 3/4))`. -/
theorem G_eq {c : ℝ} (hc : 1 < c) :
    ₂F₁ (1 / 4 : ℝ) (3 / 4) c (1 : ℝ) = Real.Gamma c * Real.Gamma (c - 1) /
      (Real.Gamma (c - 1 / 4) * Real.Gamma (c - 3 / 4)) :=
  G_eq' hc

/-! ### The derivative `H'(0) = 6 L log 2` -/

/- `H(s) = Γ(1+s)² / (Γ(2s+1/2) 2^{1/2-2s} √π)`. -/
private def H (s : ℝ) : ℝ :=
  Real.Gamma (1 + s) ^ 2 / (Real.Gamma (2 * s + 1 / 2) * (2 : ℝ) ^ (1 / 2 - 2 * s) * √π)

private lemma H_zero : H 0 = Lc := by
  unfold H Lc
  rw [add_zero, mul_zero, zero_add, sub_zero, Real.Gamma_one, Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow]
  have hπ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have : (0 : ℝ) < √2 := by positivity
  have : (0 : ℝ) < √π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

private lemma H_hasDerivAt : HasDerivAt H (6 * Real.log 2 * Lc) 0 := by
  have hN : HasDerivAt (fun s : ℝ => Real.Gamma (1 + s) ^ 2)
      (2 * Real.Gamma (1 + 0) ^ 1 * (-eulerMascheroniConstant)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Real.Gamma (1 + s)) (-eulerMascheroniConstant) 0 := by
      apply HasDerivAt.comp_const_add 1 0
      rw [add_zero]
      exact Real.hasDerivAt_Gamma_one
    have := h1.fun_pow' 2
    simpa using this
  have hg : HasDerivAt (fun s : ℝ => Real.Gamma (2 * s + 1 / 2))
      ((-√π * (eulerMascheroniConstant + 2 * Real.log 2)) * 2) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * s + 1 / 2) 2 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).add_const (1 / 2 : ℝ)
      simp only [mul_one, id] at this
      exact this
    have hc := HasDerivAt.comp_of_eq (0 : ℝ) Real.hasDerivAt_Gamma_one_half hlin (by norm_num)
    exact hc
  have hp : HasDerivAt (fun s : ℝ => (2 : ℝ) ^ (1 / 2 - 2 * s))
      (Real.log 2 * (-2) * (2 : ℝ) ^ ((1 : ℝ) / 2 - 2 * 0)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => 1 / 2 - 2 * s) (-2) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub (1 / 2 : ℝ)
      simp only [mul_one, id] at this
      exact this
    have hc := hlin.const_rpow (a := (2 : ℝ)) (by norm_num)
    exact hc
  have hD := (hg.fun_mul hp).mul_const √π
  have hD0 : Real.Gamma (2 * 0 + 1 / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2 - 2 * 0) * √π ≠ 0 := by
    rw [show (2 : ℝ) * 0 + 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    have : (0 : ℝ) < √π := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hH := hN.div hD hD0
  unfold H
  convert hH using 1
  simp only [mul_zero, zero_add, add_zero, sub_zero, pow_one]
  rw [Real.Gamma_one_half_eq, Real.Gamma_one, ← Real.sqrt_eq_rpow]
  unfold Lc
  have hπ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have : (0 : ℝ) < √2 := by positivity
  have : (0 : ℝ) < √π := Real.sqrt_pos.mpr Real.pi_pos
  generalize √π = r at *
  generalize √2 = q at *
  field_simp
  linear_combination (6 * Real.log 2) * hπ

/-! ### `G(1+s) - L/s` as a difference quotient of `H` -/

private lemma G_one_add {s : ℝ} (hs : 0 < s) : G (1 + s) = H s / s := by
  rw [G_eq' (by linarith : (1 : ℝ) < 1 + s)]
  have hΓ : Real.Gamma (1 + s) = s * Real.Gamma s := by
    rw [add_comm]; exact Real.Gamma_add_one hs.ne'
  have hd : Real.Gamma (1 + s - 1 / 4) * Real.Gamma (1 + s - 3 / 4) =
      Real.Gamma (2 * s + 1 / 2) * (2 : ℝ) ^ (1 / 2 - 2 * s) * √π := by
    have := Real.Gamma_mul_Gamma_add_half (s + 1 / 4)
    rw [show 1 + s - 1 / 4 = s + 1 / 4 + 1 / 2 by ring, show 1 + s - 3 / 4 = s + 1 / 4 by ring,
      mul_comm, this, show 2 * (s + 1 / 4) = 2 * s + 1 / 2 by ring,
      show (1 : ℝ) - (2 * s + 1 / 2) = 1 / 2 - 2 * s by ring]
  rw [show 1 + s - 1 = s by ring, hd, H, hΓ]
  have h1 : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have h2 : Real.Gamma (2 * s + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 - 2 * s) := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : (0 : ℝ) < √π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

private lemma tendsto_G_sub :
    Tendsto (fun s => G (1 + s) - Lc / s) (𝓝[>] 0) (𝓝 (6 * Real.log 2 * Lc)) := by
  have h := H_hasDerivAt.tendsto_slope_zero_right
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  rw [G_one_add hs', zero_add, H_zero, smul_eq_mul]
  field_simp

/-! ### `∑_{n ≥ 1} (aₙ - L/n) = 6 L log 2 - 1` -/

/- `cn n = aₙ₊₁ - L/(n+1)`. -/
private def cn (n : ℕ) : ℝ := a (n + 1) - Lc / ((n : ℝ) + 1)

private lemma cn_nonpos (n : ℕ) : cn n ≤ 0 := by unfold cn; linarith [a_succ_le n]

private lemma summable_cn_ω {s : ℝ} (hs : 0 < s) :
    Summable (fun n => cn n * ω (1 + s) (n + 1)) := by
  have hc : 1 < 1 + s := by linarith
  have h1 : Summable (fun n : ℕ => t (1 + s) (n + 1)) :=
    (summable_nat_add_iff (f := t (1 + s)) 1).mpr (summable_t hc)
  have h2 := (hasSum_ω_div hc).summable.mul_left Lc
  refine (h1.sub h2).congr (fun n => ?_)
  rw [t_eq _ (by linarith), cn]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma G_sub_eq {s : ℝ} (hs : 0 < s) :
    G (1 + s) - Lc / s = 1 + ∑' n : ℕ, cn n * ω (1 + s) (n + 1) := by
  have hc : 1 < 1 + s := by linarith
  have h1 : Summable (fun n : ℕ => t (1 + s) (n + 1)) :=
    (summable_nat_add_iff (f := t (1 + s)) 1).mpr (summable_t hc)
  have h2 := (hasSum_ω_div hc).mul_left Lc
  have hG : G (1 + s) = 1 + ∑' n : ℕ, t (1 + s) (n + 1) := by
    rw [G_eq_tsum, (summable_t hc).tsum_eq_zero_add, t_zero]
  have hL : Lc / s = ∑' n : ℕ, Lc * (ω (1 + s) (n + 1) / ((n : ℝ) + 1)) := by
    rw [h2.tsum_eq]; ring_nf
  rw [hG, hL, add_sub_assoc, ← h1.tsum_sub h2.summable]
  congr 1
  refine tsum_congr (fun n => ?_)
  rw [t_eq _ (by linarith), cn]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma tendsto_ω_one (k : ℕ) : Tendsto (fun s : ℝ => ω (1 + s) k) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun s : ℝ => P (1 + s) k) := by
    simp only [P_eq_prod]
    exact continuous_finsetProd _ (fun j _ => by fun_prop)
  have h0 : P (1 + 0) k = (Nat.factorial k : ℝ) := by rw [add_zero, P_one]
  have hf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have := (tendsto_const_nhds (x := (Nat.factorial k : ℝ))).div (hcont.tendsto 0)
    (by rw [h0]; exact hf)
  rw [h0, div_self hf] at this
  exact this.mono_left nhdsWithin_le_nhds

private theorem hasSum_cn : HasSum cn (6 * Real.log 2 * Lc - 1) := by
  set M := 6 * Real.log 2 * Lc - 1
  have hT : Tendsto (fun s => ∑' n : ℕ, cn n * ω (1 + s) (n + 1)) (𝓝[>] 0) (𝓝 M) := by
    have := tendsto_G_sub.sub_const 1
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [G_sub_eq hs]; ring
  -- work with `dn = -cn ≥ 0`
  have hd0 : ∀ n, 0 ≤ -cn n := fun n => by linarith [cn_nonpos n]
  have hT' : Tendsto (fun s => ∑' n : ℕ, (-cn n) * ω (1 + s) (n + 1)) (𝓝[>] 0) (𝓝 (-M)) := by
    refine hT.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← tsum_neg]
    exact tsum_congr (fun n => by ring)
  have hpart : ∀ N, ∑ n ∈ range N, (-cn n) ≤ -M := by
    intro N
    have hlim : Tendsto (fun s => ∑ n ∈ range N, (-cn n) * ω (1 + s) (n + 1)) (𝓝[>] 0)
        (𝓝 (∑ n ∈ range N, (-cn n) * 1)) :=
      tendsto_finsetSum _ (fun n _ => (tendsto_ω_one (n + 1)).const_mul _)
    simp only [mul_one] at hlim
    refine le_of_tendsto_of_tendsto hlim hT' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    have hsum : Summable (fun n => (-cn n) * ω (1 + s) (n + 1)) :=
      ((summable_cn_ω hs').neg).congr (fun n => by ring)
    exact hsum.sum_le_tsum _ (fun n _ =>
      mul_nonneg (hd0 n) (ω_pos (by linarith) _).le)
  have hsd : Summable (fun n => -cn n) := summable_of_sum_range_le hd0 hpart
  have hle : ∑' n, (-cn n) ≤ -M := Real.tsum_le_of_sum_range_le hd0 hpart
  have hge : -M ≤ ∑' n, (-cn n) := by
    refine le_of_tendsto hT' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    have hsum : Summable (fun n => (-cn n) * ω (1 + s) (n + 1)) :=
      ((summable_cn_ω hs').neg).congr (fun n => by ring)
    refine hsum.tsum_le_tsum (fun n => ?_) hsd
    have := ω_le_one (by linarith : (1 : ℝ) ≤ 1 + s) (n + 1)
    nlinarith [hd0 n]
  have heq : ∑' n, (-cn n) = -M := le_antisymm hle hge
  have := hsd.hasSum
  rw [heq] at this
  simpa using this.neg

/-! ### Abel: `F(y) + L log(1 - y) → L log 64` as `y → 1⁻` -/

private lemma log_64 : Real.log 64 = 6 * Real.log 2 := by
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num

private theorem tendsto_F_add_log :
    Tendsto (fun y => F y + Lc * Real.log (1 - y)) (𝓝[<] 1) (𝓝 (Lc * Real.log 64)) := by
  set f : ℕ → ℝ := fun n => a n - (if n = 0 then 0 else Lc / n) with hfdef
  have hf0 : f 0 = 1 := by simp [f, a_zero]
  have hfs : ∀ n : ℕ, f (n + 1) = cn n := by
    intro n; simp [f, cn]
  have hfsum : HasSum f (Lc * Real.log 64) := by
    have h1 : HasSum (fun n => f (n + 1)) (Lc * Real.log 64 - ∑ i ∈ range 1, f i) := by
      rw [sum_range_one, hf0, log_64]
      have := hasSum_cn
      convert this using 1
      · funext n; exact hfs n
      · ring
    exact (hasSum_nat_add_iff' (f := f) 1).mp h1
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hfsum.tendsto_sum_nat
  refine habel.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hmem] with y hy
  have hy1 : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hA : HasSum (fun n => a n * y ^ n) (F y) := by
    rw [F_eq_tsum]; exact (ps_summable a 1 abs_a_le hy1).hasSum
  have hB : HasSum (fun n : ℕ => if n = 0 then (0 : ℝ) else y ^ n / n) (-Real.log (1 - y)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one hy1
    have h' : HasSum (fun n : ℕ => (fun n : ℕ => if n = 0 then (0 : ℝ) else y ^ n / n) (n + 1))
        (-Real.log (1 - y) - ∑ i ∈ range 1,
          (fun n : ℕ => if n = 0 then (0 : ℝ) else y ^ n / n) i) := by
      simp only [sum_range_one, ite_true, sub_zero, Nat.add_one_ne_zero, ite_false]
      convert h using 1
      funext n
      push_cast
      rfl
    exact (hasSum_nat_add_iff' 1).mp h'
  have hC := hA.sub (hB.mul_left Lc)
  have : (fun n => f n * y ^ n) =
      fun n => a n * y ^ n - Lc * (if n = 0 then (0 : ℝ) else y ^ n / n) := by
    funext n
    rcases n with _ | n
    · simp [f]
    · simp only [f, Nat.add_one_ne_zero, ite_false]
      field_simp
  rw [this, hC.tsum_eq]
  ring

/-! ### The cusp constant -/

-- The cusp constant in terms of `F`; see `tendsto_cusp_ordinaryHypergeometric`.
theorem tendsto_cusp :
    Tendsto (fun x => F (1 - x) / F x - (Real.log 64 - Real.log x) / (√2 * π)) (𝓝[>] 0)
      (𝓝 0) := by
  -- `K x = F(1-x) + L log x → L log 64`
  have hK : Tendsto (fun x => F (1 - x) + Lc * Real.log x) (𝓝[>] 0) (𝓝 (Lc * Real.log 64)) := by
    have := tendsto_F_add_log.comp tendsto_one_sub
    refine this.congr (fun x => ?_)
    simp only [Function.comp_apply, sub_sub_cancel]
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have := (F_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
    rw [F_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsl : Tendsto (fun x => x⁻¹ * (F x - 1)) (𝓝[>] 0) (𝓝 (F1 0)) := by
    have := (F_hasDerivAt (x := 0) (by simp)).tendsto_slope_zero_right
    refine this.congr (fun x => ?_)
    simp [F_zero, smul_eq_mul]
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hxlog : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_mul_log.tendsto 0
    simp only [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- assemble
  have h1 : Tendsto (fun x => (F (1 - x) + Lc * Real.log x - Lc * Real.log 64) / F x) (𝓝[>] 0)
      (𝓝 0) := by
    have := (hK.sub_const (Lc * Real.log 64)).div hF0 one_ne_zero
    rw [show (Lc * Real.log 64 - Lc * Real.log 64) / 1 = (0 : ℝ) by ring] at this
    exact this
  have h2 : Tendsto (fun x => Lc * (x⁻¹ * (F x - 1)) * (x * Real.log x - x * Real.log 64) / F x)
      (𝓝[>] 0) (𝓝 0) := by
    have := ((hsl.const_mul Lc).mul (hxlog.sub (hx.mul_const (Real.log 64)))).div hF0 one_ne_zero
    rw [show Lc * F1 0 * (0 - 0 * Real.log 64) / 1 = (0 : ℝ) by ring] at this
    exact this
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  have hFne : ∀ᶠ x in 𝓝[>] (0 : ℝ), F x ≠ 0 := hF0.eventually_ne one_ne_zero
  filter_upwards [hFne, self_mem_nhdsWithin] with x hFx hx0
  have hx0' : (0 : ℝ) < x := hx0
  unfold Lc
  field_simp
  ring

/-- **Cusp constant.** As `x → 0⁺`,
`₂F₁(1/4, 3/4; 1; 1 - x) / ₂F₁(1/4, 3/4; 1; x) - (log 64 - log x) / (√2 π) → 0`. -/
theorem tendsto_cusp_ordinaryHypergeometric :
    Tendsto (fun x => ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 - x) / ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 x -
      (Real.log 64 - Real.log x) / (√2 * π)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_cusp

end Legendre14

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
