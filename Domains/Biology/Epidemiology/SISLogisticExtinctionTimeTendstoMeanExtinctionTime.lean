/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import MathlibExt.Probability.Distributions.Gumbel
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Mean extinction time of the subcritical stochastic SIS logistic epidemic

The stochastic SIS logistic epidemic in a population of size `N` is the continuous-time Markov
chain on `{0, …, N}` (the number of infectives) with jumps `x → x + 1` at rate
`λ x (1 - x / N)` and `x → x - 1` at rate `μ x`; `T_N` is the hitting time of the absorbing
state `0`. This module proves `tendsto_mean_extinctionTime`: in the subcritical regime, with
`λ = λ(N)` and `μ = μ(N)` bounded away from `0` and `∞`, `(μ - λ) √N → ∞` and
`X_N(0) (μ - λ) → ∞`,

  `(μ - λ) E T_N - (log N + 2 log (μ - λ) - log (1 + (μ - λ) N / (λ X_N(0))) - log μ - log λ)`

tends to the Euler–Mascheroni constant `γ` (Brightwell, House and Luczak 2018).

## Proof outline

Write `a = λ / μ`, `θ = 1 - a`, `b_k = a (1 - k / N)` and `x = X_N(0)`.

* **Exact mean.** The increments `D k` with `D N = 1 / N` and `D k = 1 / k + b_k D (k + 1)`
  give a nonnegative solution `m x = (1 / μ) ∑_{k ≤ x} D k` of the backward equations
  `(Q m) i = -1` (`i ≥ 1`). By `IsRateMatrix.ctmcHittingTime_backward` and uniqueness of the
  solution vanishing at `0`, `E T_N = m x`. The hitting time is measurable because the path is
  right-continuous, so `E T_N` is the Bochner integral of the statement.
* **Comparison.** With `G b k = ∑ₘ bᵐ / (k + m)`, which satisfies `G b k = 1 / k + b G b (k + 1)`,
  downward induction gives `G (b_k) k - E k ≤ D k ≤ G (b_k) k` for an explicit correction
  `E k = (2 a / N) / (θ (1 - b_k) (1 + k θ))`.
* **Asymptotics.** Induction on `x` gives `θ ∑_{k ≤ x} G a k = H_x + log θ + a G a (x + 1)`
  exactly, and `θ (G a k - G (b_k) k)` equals `(a / N) / (θ + a k / N)` up to an error bounded
  by `4 (1 / (√N + k - 1) - 1 / (√N + k)) / θ`. Telescoping logarithms turn the sum of
  `(a / N) / (θ + a k / N)` into `log (1 + a x / (θ N))`, and partial fractions bound
  `θ ∑ E k` by `2 a log (1 + θ² N / a + θ) / (θ² N - a)`. Hence `θ (μ E T_N) - centring` lies
  within `o(1)` of `H_x - log x`, which tends to `γ`.

## References

* G. Brightwell, T. House and M. Luczak, "Extinction times in the subcritical stochastic SIS
  logistic epidemic", J. Math. Biol. (2018), Theorem 1.1 and Section 1.2 (arXiv:1312.7449).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- The rate matrix of the SIS logistic chain on the states `0, …, N`: from `x` the chain jumps
to `x + 1` at rate `λ x (1 - x / N)` and to `x - 1` at rate `μ x`; the diagonal entry is minus
the total rate. It is a rate matrix (`IsRateMatrix`) whenever `λ, μ ≥ 0`. -/
noncomputable def sisRateMatrix (N : ℕ) (lam mu : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j =>
    if (j : ℕ) = (i : ℕ) + 1 then lam * (i : ℝ) * (1 - (i : ℝ) / N)
    else if (j : ℕ) + 1 = (i : ℕ) then mu * (i : ℝ)
    else if j = i then -(lam * (i : ℝ) * (1 - (i : ℝ) / N) + mu * (i : ℝ))
    else 0

/-- The extinction time `T_N`: the hitting time of the absorbing state `0` by the SIS logistic
chain started at `x₀`, for the step sequence `ω` (valued in `ℝ≥0∞`). -/
noncomputable def extinctionTime (N : ℕ) (lam mu : ℝ) (x₀ : Fin (N + 1))
    (ω : ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ) : ENNReal :=
  ctmcHittingTime (sisRateMatrix N lam mu) x₀ {0} ω

/-- The centring of Brightwell, House and Luczak (2018, Eq. (1.4)):
`log N + 2 log (μ - λ) - log (1 + (μ - λ) N / (λ x₀)) - log μ - log λ`. -/
noncomputable def centring (N : ℕ) (lam mu : ℝ) (x₀ : ℕ) : ℝ :=
  Real.log N + 2 * Real.log (mu - lam) - Real.log (1 + (mu - lam) * N / (lam * x₀))
    - Real.log mu - Real.log lam

open Finset

/-! ### The series `G b k = ∑ₘ b ^ m / (k + m)` -/

/-- The series `∑ₘ b ^ m / (k + m)`. -/
private noncomputable def gser (b : ℝ) (k : ℕ) : ℝ := ∑' m : ℕ, b ^ m / ((k : ℝ) + m)

private lemma summable_gser {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun m : ℕ => b ^ m / ((k : ℝ) + m) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (summable_geometric_of_lt_one hb0 hb1)
  exact div_le_self (by positivity) (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])

private lemma norm_lt_one_of {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) : ‖b‖ < 1 := by
  rwa [Real.norm_eq_abs, abs_of_nonneg hb0]

private lemma summable_coe_mul_geom {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Summable fun m : ℕ => (m : ℝ) * b ^ m :=
  (hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one_of hb0 hb1)).summable

private lemma tsum_coe_mul_geom {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∑' m : ℕ, (m : ℝ) * b ^ m = b / (1 - b) ^ 2 :=
  (hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one_of hb0 hb1)).tsum_eq

private lemma gser_nonneg {b : ℝ} (hb0 : 0 ≤ b) (k : ℕ) : 0 ≤ gser b k :=
  tsum_nonneg fun m => by positivity

private lemma gser_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) {k : ℕ} (hk : 1 ≤ k) :
    gser b k ≤ 1 / (k * (1 - b)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : gser b k ≤ ∑' m : ℕ, b ^ m * (k : ℝ)⁻¹ := by
    refine (summable_gser hb0 hb1 hk).tsum_le_tsum (fun m => ?_)
      ((summable_geometric_of_lt_one hb0 hb1).mul_right _)
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hk'
      (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  rw [tsum_mul_right, tsum_geometric_of_lt_one hb0 hb1] at h1
  calc gser b k ≤ (1 - b)⁻¹ * (k : ℝ)⁻¹ := h1
    _ = 1 / (k * (1 - b)) := by field_simp

private lemma gser_rec {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) {k : ℕ} (hk : 1 ≤ k) :
    gser b k = 1 / k + b * gser b (k + 1) := by
  unfold gser
  rw [(summable_gser hb0 hb1 hk).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, Nat.cast_zero, add_zero]
  congr 1
  refine tsum_congr fun m => ?_
  push_cast
  rw [pow_succ]
  field_simp
  ring

private lemma gser_zero {k : ℕ} (hk : 1 ≤ k) : gser 0 k = 1 / k := by
  rw [gser_rec le_rfl zero_lt_one hk, zero_mul, add_zero]

private lemma gser_mono {b b' : ℝ} (hb' : 0 ≤ b') (hbb : b' ≤ b) (hb1 : b < 1) {k : ℕ}
    (hk : 1 ≤ k) : gser b' k ≤ gser b k := by
  refine (summable_gser hb' (hbb.trans_lt hb1) hk).tsum_le_tsum (fun m => ?_)
    (summable_gser (hb'.trans hbb) hb1 hk)
  have : (0 : ℝ) < k + m := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hb' hbb m) this.le

/-- `b (b ^ m - b' ^ m) ≤ m b ^ m (b - b')` for `0 ≤ b' ≤ b`. -/
private lemma mul_pow_sub_pow_le {b b' : ℝ} (hb' : 0 ≤ b') (hbb : b' ≤ b) (m : ℕ) :
    b * (b ^ m - b' ^ m) ≤ m * b ^ m * (b - b') := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hb : 0 ≤ b := hb'.trans hbb
    have hpow : b' ^ m ≤ b ^ m := pow_le_pow_left₀ hb' hbb m
    have h1 : b * (b ^ (m + 1) - b' ^ (m + 1)) = b * (b * (b ^ m - b' ^ m)) +
        b * b' ^ m * (b - b') := by ring
    rw [h1]
    have h2 : b * (b * (b ^ m - b' ^ m)) ≤ b * (m * b ^ m * (b - b')) :=
      mul_le_mul_of_nonneg_left ih hb
    have h3 : b * b' ^ m * (b - b') ≤ b * b ^ m * (b - b') := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.2 hbb)
      exact mul_le_mul_of_nonneg_left hpow hb
    have h4 : ((m + 1 : ℕ) : ℝ) * b ^ (m + 1) * (b - b') =
        b * (m * b ^ m * (b - b')) + b * b ^ m * (b - b') := by push_cast; ring
    rw [h4]
    linarith

/-- The weighted series `T = ∑ₘ m b ^ m / (k + m)` satisfies `T (1 - b) (1 + k (1 - b)) ≤ 2`. -/
private lemma tsum_weighted_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun m : ℕ => (m : ℝ) * b ^ m / ((k : ℝ) + m)) ∧
    ∑' m : ℕ, (m : ℝ) * b ^ m / ((k : ℝ) + m) ≤ 2 / ((1 - b) * (1 + k * (1 - b))) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : 0 < 1 - b := by linarith
  have hden : ∀ m : ℕ, (0 : ℝ) < k + m := fun m => by
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hs : Summable (fun m : ℕ => (m : ℝ) * b ^ m / ((k : ℝ) + m)) :=
    Summable.of_nonneg_of_le (fun m => by positivity)
      (fun m => div_le_self (by positivity) (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]))
      (summable_coe_mul_geom hb0 hb1)
  refine ⟨hs, ?_⟩
  set T := ∑' m : ℕ, (m : ℝ) * b ^ m / ((k : ℝ) + m)
  have h1 : T ≤ ∑' m : ℕ, b ^ m := by
    refine hs.tsum_le_tsum (fun m => ?_) (summable_geometric_of_lt_one hb0 hb1)
    rw [div_le_iff₀ (hden m)]
    have : (m : ℝ) ≤ k + m := by linarith
    nlinarith [pow_nonneg hb0 m]
  have h2 : T ≤ ∑' m : ℕ, (m : ℝ) * b ^ m * (k : ℝ)⁻¹ := by
    refine hs.tsum_le_tsum (fun m => ?_) ((summable_coe_mul_geom hb0 hb1).mul_right _)
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith)
      (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  rw [tsum_geometric_of_lt_one hb0 hb1] at h1
  rw [tsum_mul_right, tsum_coe_mul_geom hb0 hb1] at h2
  have h1' : T * (1 - b) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hθ.le
    rwa [inv_mul_cancel₀ hθ.ne'] at this
  have h2' : T * (k * (1 - b) ^ 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ k * (1 - b) ^ 2)
    calc T * (k * (1 - b) ^ 2) ≤ b / (1 - b) ^ 2 * (k : ℝ)⁻¹ * (k * (1 - b) ^ 2) := this
      _ = b := by field_simp
      _ ≤ 1 := hb1.le
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **One-step comparison**: for `0 ≤ b' ≤ b < 1`,
`b (G b k - G b' k) ≤ (b - b') · 2 / ((1 - b) (1 + k (1 - b)))`. -/
private lemma mul_gser_sub_le {b b' : ℝ} (hb' : 0 ≤ b') (hbb : b' ≤ b) (hb1 : b < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    b * (gser b k - gser b' k) ≤ (b - b') * (2 / ((1 - b) * (1 + k * (1 - b)))) := by
  have hb0 : 0 ≤ b := hb'.trans hbb
  obtain ⟨hs, hT⟩ := tsum_weighted_le hb0 hb1 hk
  have hden : ∀ m : ℕ, (0 : ℝ) < k + m := fun m => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hsb := summable_gser hb0 hb1 hk
  have hsb' := summable_gser hb' (hbb.trans_lt hb1) hk
  have heq : b * (gser b k - gser b' k) =
      ∑' m : ℕ, b * (b ^ m / ((k : ℝ) + m) - b' ^ m / ((k : ℝ) + m)) := by
    rw [tsum_mul_left, hsb.tsum_sub hsb']
    rfl
  rw [heq]
  calc ∑' m : ℕ, b * (b ^ m / ((k : ℝ) + m) - b' ^ m / ((k : ℝ) + m))
      ≤ ∑' m : ℕ, (b - b') * ((m : ℝ) * b ^ m / ((k : ℝ) + m)) := by
        refine ((hsb.sub hsb').mul_left b).tsum_le_tsum (fun m => ?_) (hs.mul_left _)
        rw [← sub_div, mul_div_assoc', mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (hden m).le
        have := mul_pow_sub_pow_le hb' hbb m
        linarith
    _ = (b - b') * ∑' m : ℕ, (m : ℝ) * b ^ m / ((k : ℝ) + m) := tsum_mul_left
    _ ≤ (b - b') * (2 / ((1 - b) * (1 + k * (1 - b)))) :=
        mul_le_mul_of_nonneg_left hT (sub_nonneg.2 hbb)

/-- Two-sided comparison of `G a k - G b k` with `(a - b) / (k (1 - a) (1 - b))`. -/
private lemma gser_sub_bounds {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha0 : 0 < a) (ha1 : a < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    gser a k - gser b k ≤ (a - b) / (k * (1 - a) * (1 - b)) ∧
    (a - b) / (k * (1 - a) * (1 - b)) - (gser a k - gser b k) ≤ (a - b) / (k * (1 - a) ^ 2) ∧
    (a - b) / (k * (1 - a) * (1 - b)) - (gser a k - gser b k) ≤ 1 / (k ^ 2 * (1 - a) ^ 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hb1 : b < 1 := hba.trans_lt ha1
  have hθa : 0 < 1 - a := by linarith
  have hθb : 0 < 1 - b := by linarith
  have hden : ∀ m : ℕ, (0 : ℝ) < k + m := fun m => by
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hga := summable_geometric_of_lt_one ha0.le ha1
  have hgb := summable_geometric_of_lt_one hb0 hb1
  have hma := summable_coe_mul_geom ha0.le ha1
  have hsa := summable_gser ha0.le ha1 hk
  have hsb := summable_gser hb0 hb1 hk
  -- the main term as a series
  have hmain : (a - b) / (k * (1 - a) * (1 - b)) = ∑' m : ℕ, (a ^ m - b ^ m) / (k : ℝ) := by
    rw [tsum_div_const, hga.tsum_sub hgb, tsum_geometric_of_lt_one ha0.le ha1,
      tsum_geometric_of_lt_one hb0 hb1]
    field_simp
    ring
  have hdiff : gser a k - gser b k = ∑' m : ℕ, (a ^ m - b ^ m) / ((k : ℝ) + m) := by
    unfold gser
    rw [← hsa.tsum_sub hsb]
    exact tsum_congr fun m => (sub_div _ _ _).symm
  have hsm : Summable fun m : ℕ => (a ^ m - b ^ m) / (k : ℝ) := (hga.sub hgb).div_const _
  have hsd : Summable fun m : ℕ => (a ^ m - b ^ m) / ((k : ℝ) + m) := by
    refine (hsa.sub hsb).congr fun m => ?_
    exact (sub_div (a ^ m) (b ^ m) ((k : ℝ) + m)).symm
  have hpow : ∀ m : ℕ, 0 ≤ a ^ m - b ^ m := fun m => sub_nonneg.2 (pow_le_pow_left₀ hb0 hba m)
  -- the remainder as a series
  have hrem : (a - b) / (k * (1 - a) * (1 - b)) - (gser a k - gser b k) =
      ∑' m : ℕ, ((a ^ m - b ^ m) / (k : ℝ) - (a ^ m - b ^ m) / ((k : ℝ) + m)) := by
    rw [hmain, hdiff, hsm.tsum_sub hsd]
  have hterm : ∀ m : ℕ, (a ^ m - b ^ m) / (k : ℝ) - (a ^ m - b ^ m) / ((k : ℝ) + m) =
      (a ^ m - b ^ m) * m / (k * (k + m)) := fun m => by
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hmain, hdiff]
    refine hsd.tsum_le_tsum (fun m => ?_) hsm
    exact div_le_div_of_nonneg_left (hpow m) hkpos (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  · -- `a · remainder ≤ (a - b) a / (k (1 - a) ^ 2)`
    have hbound : ∀ m : ℕ, a * ((a ^ m - b ^ m) / (k : ℝ) - (a ^ m - b ^ m) / ((k : ℝ) + m)) ≤
        (a - b) / k * ((m : ℝ) * a ^ m) := fun m => by
      rw [hterm m]
      have h1 := mul_pow_sub_pow_le hb0 hba m
      have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
      have hfrac : (m : ℝ) / (k + m) ≤ 1 := (div_le_one (hden m)).2 (by linarith)
      have hfrac0 : 0 ≤ (m : ℝ) / (k + m) := div_nonneg hm0 (hden m).le
      calc a * ((a ^ m - b ^ m) * m / (k * (k + m)))
          = (a * (a ^ m - b ^ m)) * ((m : ℝ) / (k + m)) / k := by field_simp
        _ ≤ (m * a ^ m * (a - b)) * ((m : ℝ) / (k + m)) / k := by
          gcongr
        _ ≤ (m * a ^ m * (a - b)) * 1 / k := by
          gcongr
        _ = (a - b) / k * ((m : ℝ) * a ^ m) := by ring
    have hsr : Summable fun m : ℕ =>
        ((a ^ m - b ^ m) / (k : ℝ) - (a ^ m - b ^ m) / ((k : ℝ) + m)) := hsm.sub hsd
    have h := (hsr.mul_left a).tsum_le_tsum hbound (hma.mul_left _)
    rw [tsum_mul_left, tsum_mul_left, tsum_coe_mul_geom ha0.le ha1, ← hrem] at h
    have h' : a * ((a - b) / (k * (1 - a) * (1 - b)) - (gser a k - gser b k)) ≤
        a * ((a - b) / (k * (1 - a) ^ 2)) := by
      calc _ ≤ (a - b) / k * (a / (1 - a) ^ 2) := h
        _ = a * ((a - b) / (k * (1 - a) ^ 2)) := by field_simp
    exact le_of_mul_le_mul_left h' ha0
  · have hbound : ∀ m : ℕ, ((a ^ m - b ^ m) / (k : ℝ) - (a ^ m - b ^ m) / ((k : ℝ) + m)) ≤
        ((m : ℝ) * a ^ m) * ((k : ℝ) ^ 2)⁻¹ := fun m => by
      rw [hterm m]
      have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
      have hb' : a ^ m - b ^ m ≤ a ^ m := by linarith [pow_nonneg hb0 m]
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by have := hden m; positivity) (by positivity)]
      have h1 : (a ^ m - b ^ m) * m ≤ a ^ m * m := mul_le_mul_of_nonneg_right hb' hm0
      have h2 : (k : ℝ) ^ 2 ≤ k * (k + m) := by nlinarith
      calc (a ^ m - b ^ m) * m * (k : ℝ) ^ 2 ≤ a ^ m * m * (k * (k + m)) := by
            apply mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (m : ℝ) * a ^ m * (k * (k + m)) := by ring
    have hsr : Summable fun m : ℕ =>
        ((a ^ m - b ^ m) / (k : ℝ) - (a ^ m - b ^ m) / ((k : ℝ) + m)) := hsm.sub hsd
    have h := hsr.tsum_le_tsum hbound (hma.mul_right _)
    rw [tsum_mul_right, tsum_coe_mul_geom ha0.le ha1, ← hrem] at h
    calc _ ≤ a / (1 - a) ^ 2 * ((k : ℝ) ^ 2)⁻¹ := h
      _ ≤ 1 / (1 - a) ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by gcongr
      _ = 1 / (k ^ 2 * (1 - a) ^ 2) := by field_simp

/-- **The linear sum**: `(1 - a) ∑_{k=1}^{x} G a k = H_x + log (1 - a) + a G a (x + 1)`. -/
private lemma linear_sum_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (x : ℕ) :
    (1 - a) * ∑ k ∈ range x, gser a (k + 1) =
      (harmonic x : ℝ) + Real.log (1 - a) + a * gser a (x + 1) := by
  induction x with
  | zero =>
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := a) (by rw [abs_of_nonneg ha0]; exact ha1)
    have : a * gser a (0 + 1) = -Real.log (1 - a) := by
      rw [← h.tsum_eq, gser, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      push_cast
      rw [pow_succ]
      ring
    simp only [range_zero, sum_empty, mul_zero, harmonic_zero, Rat.cast_zero, zero_add]
    rw [this]
    ring
  | succ x ih =>
    rw [sum_range_succ, mul_add, ih, harmonic_succ, gser_rec ha0 ha1 (by omega : 1 ≤ x + 1)]
    push_cast
    ring

/-! ### Telescoping logarithms -/

private lemma sum_le_log_sub {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (x : ℕ) :
    ∑ k ∈ range x, β / (α + β * ((k : ℝ) + 1)) ≤ Real.log (α + β * x) - Real.log α := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_range_succ]
    have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have h1 : 0 < α + β * x := by positivity
    have h2 : 0 < α + β * ((x : ℝ) + 1) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne', inv_div] at hlog
    have heq : 1 - (α + β * x) / (α + β * ((x : ℝ) + 1)) = β / (α + β * ((x : ℝ) + 1)) := by
      field_simp
      ring
    push_cast
    linarith

private lemma log_sub_le_sum {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (x : ℕ) :
    Real.log (α + β * ((x : ℝ) + 1)) - Real.log (α + β) ≤
      ∑ k ∈ range x, β / (α + β * ((k : ℝ) + 1)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_range_succ]
    have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have h1 : 0 < α + β * ((x : ℝ) + 1) := by positivity
    have h2 : 0 < α + β * ((x : ℝ) + 1 + 1) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne'] at hlog
    have heq : (α + β * ((x : ℝ) + 1 + 1)) / (α + β * ((x : ℝ) + 1)) - 1 =
        β / (α + β * ((x : ℝ) + 1)) := by
      field_simp
      ring
    push_cast
    linarith

/-- **Partial fractions**: `∑_{k=1}^{x} 1 / ((θ + c k) (1 + k θ)) ≤ log (1 + θ² / c + θ) / (θ² - c)`
for `0 < c < θ²`. -/
private lemma sum_partial_fraction_le {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hcθ : c < θ ^ 2)
    (x : ℕ) :
    ∑ k ∈ range x, 1 / ((θ + c * ((k : ℝ) + 1)) * (1 + ((k : ℝ) + 1) * θ)) ≤
      Real.log (1 + θ ^ 2 / c + θ) / (θ ^ 2 - c) := by
  have hd : 0 < θ ^ 2 - c := by linarith
  have hterm : ∀ k : ℕ, 1 / ((θ + c * ((k : ℝ) + 1)) * (1 + ((k : ℝ) + 1) * θ)) =
      (θ / (1 + θ * ((k : ℝ) + 1)) - c / (θ + c * ((k : ℝ) + 1))) / (θ ^ 2 - c) := fun k => by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h1 : 0 < θ + c * ((k : ℝ) + 1) := by positivity
    have h2 : 0 < 1 + θ * ((k : ℝ) + 1) := by positivity
    have h3 : 1 + ((k : ℝ) + 1) * θ = 1 + θ * ((k : ℝ) + 1) := by ring
    rw [h3]
    field_simp
    ring
  simp_rw [hterm]
  rw [← sum_div, sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hd.le
  have hA := sum_le_log_sub one_pos hθ.le x
  have hB := log_sub_le_sum hθ hc.le x
  have hx : (0 : ℝ) ≤ x := x.cast_nonneg
  have hP : 0 < 1 + θ * x := by positivity
  have hR : 0 < θ + c * ((x : ℝ) + 1) := by positivity
  have hQ : 0 < θ + c := by positivity
  have hkey : Real.log (1 + θ * x) + Real.log (θ + c) - Real.log (θ + c * ((x : ℝ) + 1)) ≤
      Real.log (1 + θ ^ 2 / c + θ) := by
    rw [← Real.log_mul hP.ne' hQ.ne', ← Real.log_div (by positivity) hR.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hR]
    have : (1 + θ ^ 2 / c + θ) * (θ + c * ((x : ℝ) + 1)) - (1 + θ * x) * (θ + c) =
        c * x + θ ^ 3 / c + 2 * θ ^ 2 + c * θ := by
      field_simp
      ring
    nlinarith [div_pos (pow_pos hθ 3) hc]
  rw [Real.log_one, sub_zero] at hA
  linarith

/-- For `s ≥ 1`, `j ≥ 1`: a number below `1 / s²` and `1 / j²` is below
`4 (1 / (s + j - 1) - 1 / (s + j))`. -/
private lemma le_four_telescope {s j v : ℝ} (hs : 1 ≤ s) (hj : 1 ≤ j) (h1 : v ≤ 1 / s ^ 2)
    (h2 : v ≤ 1 / j ^ 2) : v ≤ 4 * (1 / (s + j - 1) - 1 / (s + j)) := by
  have hp : 0 < s + j - 1 := by linarith [hs]
  have hq : 0 < s + j := by linarith [hs]
  have heq : 4 * (1 / (s + j - 1) - 1 / (s + j)) = 4 / ((s + j - 1) * (s + j)) := by
    field_simp
    ring
  rw [heq]
  rcases le_total j s with h | h
  · refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private lemma sum_telescope (s : ℝ) (x : ℕ) :
    ∑ k ∈ range x, (1 / (s + k) - 1 / (s + ((k + 1 : ℕ) : ℝ))) = 1 / s - 1 / (s + x) := by
  rw [sum_range_sub' (fun k : ℕ => 1 / (s + (k : ℝ))) x]
  simp

/-! ### The increments `D k` of the normalized mean extinction time -/

/-- Auxiliary recursion for `dSeq`, indexed by `N - k`. -/
private noncomputable def dAux (N : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => 1 / N
  | n + 1 => 1 / ((N - (n + 1) : ℕ) : ℝ) + a * (1 - ((N - (n + 1) : ℕ) : ℝ) / N) * dAux N a n

/-- The increments `D k`: `D N = 1 / N` and `D k = 1 / k + a (1 - k / N) D (k + 1)`. -/
private noncomputable def dSeq (N : ℕ) (a : ℝ) (k : ℕ) : ℝ := dAux N a (N - k)

private lemma dSeq_rec {N : ℕ} (a : ℝ) {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    dSeq N a k = 1 / k + a * (1 - k / N) * dSeq N a (k + 1) := by
  rcases hkN.lt_or_eq with h | h
  · obtain ⟨n, hn⟩ : ∃ n, N - k = n + 1 := ⟨N - k - 1, by omega⟩
    have hn' : N - (k + 1) = n := by omega
    have hk' : N - (n + 1) = k := by omega
    simp only [dSeq, hn, hn', dAux, hk']
  · subst h
    have hN : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [dSeq, dAux, div_self hN]

private lemma down_induction {N : ℕ} {P : ℕ → Prop} (hN : P N)
    (hstep : ∀ k, 1 ≤ k → k < N → P (k + 1) → P k) : ∀ k, 1 ≤ k → k ≤ N → P k := by
  suffices h : ∀ n k, k + n = N → 1 ≤ k → P k from
    fun k hk hkN => h (N - k) k (by omega) hk
  intro n
  induction n with
  | zero =>
    intro k hk _
    rw [add_zero] at hk
    rw [hk]
    exact hN
  | succ n ih =>
    intro k hk h1
    exact hstep k h1 (by omega) (ih (k + 1) (by omega) (by omega))

private lemma one_sub_div_nonneg {N k : ℕ} (hkN : k ≤ N) : 0 ≤ 1 - (k : ℝ) / N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have : k = 0 := by omega
    subst this
    simp
  · have : (k : ℝ) / N ≤ 1 := (div_le_one (by exact_mod_cast h)).2 (by exact_mod_cast hkN)
    linarith

private lemma dSeq_nonneg {N : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    ∀ k, 1 ≤ k → k ≤ N → 0 ≤ dSeq N a k := by
  refine down_induction ?_ ?_
  · simp only [dSeq, Nat.sub_self, dAux]
    positivity
  · intro k hk hkN ih
    rw [dSeq_rec a hk hkN.le]
    have h1 := one_sub_div_nonneg hkN.le
    have h2 : (0 : ℝ) < k := by exact_mod_cast hk
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg ha h1) ih)

private lemma rate_nonneg {N k : ℕ} {a : ℝ} (ha : 0 ≤ a) (hk : k ≤ N) :
    0 ≤ a * (1 - (k : ℝ) / N) :=
  mul_nonneg ha (one_sub_div_nonneg hk)

private lemma rate_le {N k : ℕ} {a : ℝ} (ha : 0 ≤ a) : a * (1 - (k : ℝ) / N) ≤ a := by
  have : 0 ≤ (k : ℝ) / N := by positivity
  nlinarith

private lemma rate_succ_le {N k : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    a * (1 - ((k + 1 : ℕ) : ℝ) / N) ≤ a * (1 - (k : ℝ) / N) := by
  apply mul_le_mul_of_nonneg_left _ ha
  have : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact_mod_cast Nat.le_succ k
  linarith

private lemma rate_sub {N k : ℕ} {a : ℝ} :
    a * (1 - (k : ℝ) / N) - a * (1 - ((k + 1 : ℕ) : ℝ) / N) = a / N := by
  push_cast
  ring

/-- **Upper comparison**: `D k ≤ G (a (1 - k / N)) k`. -/
private lemma dSeq_le_gser {N : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hN : 1 ≤ N) :
    ∀ k, 1 ≤ k → k ≤ N → dSeq N a k ≤ gser (a * (1 - k / N)) k := by
  refine down_induction ?_ ?_
  · rw [dSeq_rec a hN le_rfl]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [div_self hN', sub_self, mul_zero, zero_mul, add_zero]
    rw [gser_zero hN]
  · intro k hk hkN ih
    have hb := rate_nonneg (a := a) ha0 hkN.le
    have hb1 : a * (1 - (k : ℝ) / N) < 1 := (rate_le ha0).trans_lt ha1
    rw [dSeq_rec a hk hkN.le, gser_rec hb hb1 hk]
    refine (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left ?_ hb)
    exact ih.trans (gser_mono (rate_nonneg ha0 hkN) (rate_succ_le ha0) hb1 (by omega))

/-- The correction `E k = (2 a / N) / ((1 - a) (1 - a (1 - k / N)) (1 + k (1 - a)))`. -/
private noncomputable def eSeq (N : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  2 * a / N / ((1 - a) * (1 - a * (1 - k / N)) * (1 + k * (1 - a)))

private lemma eSeq_nonneg {N : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (k : ℕ) :
    0 ≤ eSeq N a k := by
  have h1 : 0 < 1 - a := by linarith
  have h2 : 0 < 1 - a * (1 - (k : ℝ) / N) := by linarith [rate_le (N := N) (k := k) ha0]
  unfold eSeq
  positivity

/-- **Lower comparison**: `G (a (1 - k / N)) k - E k ≤ D k`. -/
private lemma dSeq_ge {N : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hN : 1 ≤ N) :
    ∀ k, 1 ≤ k → k ≤ N → gser (a * (1 - k / N)) k - eSeq N a k ≤ dSeq N a k := by
  refine down_induction ?_ ?_
  · rw [dSeq_rec a hN le_rfl]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [div_self hN', sub_self, mul_zero, zero_mul, add_zero]
    rw [gser_zero hN]
    linarith [eSeq_nonneg (N := N) ha0.le ha1 N]
  · intro k hk hkN ih
    set b := a * (1 - (k : ℝ) / N) with hbdef
    set b' := a * (1 - ((k + 1 : ℕ) : ℝ) / N) with hb'def
    have hb : 0 ≤ b := rate_nonneg ha0.le hkN.le
    have hb' : 0 ≤ b' := rate_nonneg ha0.le hkN
    have hbb : b' ≤ b := rate_succ_le ha0.le
    have hba : b ≤ a := rate_le ha0.le
    have hb1 : b < 1 := hba.trans_lt ha1
    have hsub : b - b' = a / N := rate_sub
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hθ : 0 < 1 - a := by linarith
    have ht : 1 - a ≤ 1 - b := by linarith
    have h1 := mul_gser_sub_le hb' hbb hb1 (k := k + 1) (by omega)
    have h0 : 0 < 1 - b := by linarith
    have htt : 1 - b ≤ 1 - b' := by linarith
    have hE : eSeq N a (k + 1) ≤ eSeq N a k := by
      have hden0 : 0 < (1 - a) * (1 - b) * (1 + k * (1 - a)) := by positivity
      have hden1 : (1 - a) * (1 - b) * (1 + k * (1 - a)) ≤
          (1 - a) * (1 - b') * (1 + ((k + 1 : ℕ) : ℝ) * (1 - a)) := by
        have hA : (1 - a) * (1 - b) ≤ (1 - a) * (1 - b') := mul_le_mul_of_nonneg_left htt hθ.le
        have hB : 1 + k * (1 - a) ≤ 1 + ((k + 1 : ℕ) : ℝ) * (1 - a) := by push_cast; nlinarith
        exact mul_le_mul hA hB (by positivity) (by nlinarith)
      have hnum : 0 ≤ 2 * a / N := by positivity
      have := div_le_div_of_nonneg_left hnum hden0 hden1
      simpa only [eSeq, ← hbdef, ← hb'def] using this
    have hE2 : (b - b') * (2 / ((1 - b) * (1 + ((k + 1 : ℕ) : ℝ) * (1 - b)))) ≤
        (1 - b) * eSeq N a k := by
      have hl : (b - b') * (2 / ((1 - b) * (1 + ((k + 1 : ℕ) : ℝ) * (1 - b)))) =
          2 * a / N / ((1 - b) * (1 + ((k + 1 : ℕ) : ℝ) * (1 - b))) := by
        rw [hsub]
        ring
      have hr : (1 - b) * eSeq N a k = 2 * a / N / ((1 - a) * (1 + k * (1 - a))) := by
        unfold eSeq
        rw [← hbdef]
        field_simp
      rw [hl, hr]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      push_cast
      apply mul_le_mul ht (by nlinarith) (by positivity) h0.le
    have hih := mul_le_mul_of_nonneg_left ih hb
    have hEb := mul_nonneg hb (sub_nonneg.2 hE)
    rw [dSeq_rec a hk hkN.le, gser_rec hb hb1 hk]
    rw [← hbdef]
    nlinarith

/-! ### The main estimate for fixed `N` -/

/-- For `0 < a < 1`, `1 ≤ x ≤ N` and `a < (1 - a)² N`, with `θ = 1 - a` and
`S = ∑_{k=1}^{x} D k`, the centred quantity `θ S - (2 log θ + log x - log (θ + a x / N))`
lies within explicit error terms of `H_x - log x`. -/
private lemma main_estimate {N x : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : 1 ≤ x)
    (hxN : x ≤ N) (hNa : a < (1 - a) ^ 2 * N) :
    (1 - a) * ∑ k ∈ range x, dSeq N a (k + 1) -
        (2 * Real.log (1 - a) + Real.log x - Real.log (1 - a + a * x / N)) ≤
      ((harmonic x : ℝ) - Real.log x) + 1 / ((x + 1) * (1 - a)) +
        4 / ((1 - a) * Real.sqrt N) + a / N / (1 - a) ∧
    ((harmonic x : ℝ) - Real.log x) -
        2 * a / N * (Real.log (1 + (1 - a) ^ 2 / (a / N) + (1 - a)) / ((1 - a) ^ 2 - a / N)) ≤
      (1 - a) * ∑ k ∈ range x, dSeq N a (k + 1) -
        (2 * Real.log (1 - a) + Real.log x - Real.log (1 - a + a * x / N)) := by
  have hN1 : 1 ≤ N := hx.trans hxN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hθ : 0 < 1 - a := by linarith
  have hc : 0 < a / N := by positivity
  have hcθ : a / N < (1 - a) ^ 2 := by rw [div_lt_iff₀ hNpos]; linarith
  have hs1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 hN1'
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hkN : ∀ k ∈ range x, k + 1 ≤ N := fun k hk => by
    rw [mem_range] at hk
    omega
  have hsubk : ∀ k : ℕ, a - a * (1 - ((k + 1 : ℕ) : ℝ) / N) = a / N * ((k : ℝ) + 1) :=
    fun k => by
      push_cast
      field_simp
      ring
  have htk : ∀ k : ℕ, 1 - a * (1 - ((k + 1 : ℕ) : ℝ) / N) = 1 - a + a / N * ((k : ℝ) + 1) :=
    fun k => by
      push_cast
      field_simp
      ring
  -- comparisons for `S`
  have hSG : ∑ k ∈ range x, dSeq N a (k + 1) ≤
      ∑ k ∈ range x, gser (a * (1 - ((k + 1 : ℕ) : ℝ) / N)) (k + 1) :=
    sum_le_sum fun k hk => dSeq_le_gser ha0.le ha1 hN1 (k + 1) (by omega) (hkN k hk)
  have hSG' : ∑ k ∈ range x, gser (a * (1 - ((k + 1 : ℕ) : ℝ) / N)) (k + 1) -
      ∑ k ∈ range x, eSeq N a (k + 1) ≤ ∑ k ∈ range x, dSeq N a (k + 1) := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun k hk => dSeq_ge ha0 ha1 hN1 (k + 1) (by omega) (hkN k hk)
  -- the linear sum
  have hL := linear_sum_eq ha0.le ha1 x
  have hag0 : 0 ≤ a * gser a (x + 1) := mul_nonneg ha0.le (gser_nonneg ha0.le _)
  have hag1 : a * gser a (x + 1) ≤ 1 / ((x + 1) * (1 - a)) := by
    have h := gser_le ha0.le ha1 (k := x + 1) (by omega)
    push_cast at h
    exact (mul_le_of_le_one_left (gser_nonneg ha0.le _) ha1.le).trans h
  -- the logistic correction, term by term
  have hup : ∀ k ∈ range x, (1 - a) * (gser a (k + 1) -
      gser (a * (1 - ((k + 1 : ℕ) : ℝ) / N)) (k + 1)) ≤
      a / N / (1 - a + a / N * ((k : ℝ) + 1)) := fun k hk => by
    have hb0 := rate_nonneg (a := a) ha0.le (hkN k hk)
    have h := (gser_sub_bounds hb0 (rate_le ha0.le) ha0 ha1 (k := k + 1) (by omega)).1
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    calc _ ≤ (1 - a) * ((a - a * (1 - ((k + 1 : ℕ) : ℝ) / N)) /
          (((k + 1 : ℕ) : ℝ) * (1 - a) * (1 - a * (1 - ((k + 1 : ℕ) : ℝ) / N)))) :=
          mul_le_mul_of_nonneg_left h hθ.le
      _ = a / N / (1 - a + a / N * ((k : ℝ) + 1)) := by
          rw [hsubk k, htk k]
          have : 0 < 1 - a + a / N * ((k : ℝ) + 1) := by positivity
          push_cast
          field_simp
  have hlow : ∀ k ∈ range x, a / N / (1 - a + a / N * ((k : ℝ) + 1)) -
      4 / (1 - a) * (1 / (Real.sqrt N + k) - 1 / (Real.sqrt N + ((k + 1 : ℕ) : ℝ))) ≤
      (1 - a) * (gser a (k + 1) - gser (a * (1 - ((k + 1 : ℕ) : ℝ) / N)) (k + 1)) :=
    fun k hk => by
    have hb0 := rate_nonneg (a := a) ha0.le (hkN k hk)
    obtain ⟨-, h2, h3⟩ := gser_sub_bounds hb0 (rate_le ha0.le) ha0 ha1 (k := k + 1) (by omega)
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    set r := (a - a * (1 - ((k + 1 : ℕ) : ℝ) / N)) /
      (((k + 1 : ℕ) : ℝ) * (1 - a) * (1 - a * (1 - ((k + 1 : ℕ) : ℝ) / N))) -
      (gser a (k + 1) - gser (a * (1 - ((k + 1 : ℕ) : ℝ) / N)) (k + 1)) with hr
    have hmain : (1 - a) * ((a - a * (1 - ((k + 1 : ℕ) : ℝ) / N)) /
        (((k + 1 : ℕ) : ℝ) * (1 - a) * (1 - a * (1 - ((k + 1 : ℕ) : ℝ) / N)))) =
        a / N / (1 - a + a / N * ((k : ℝ) + 1)) := by
      rw [hsubk k, htk k]
      have : 0 < 1 - a + a / N * ((k : ℝ) + 1) := by positivity
      push_cast
      field_simp
    have hr1 : (1 - a) ^ 2 * r ≤ 1 / Real.sqrt N ^ 2 := by
      have : (a - a * (1 - ((k + 1 : ℕ) : ℝ) / N)) / (((k + 1 : ℕ) : ℝ) * (1 - a) ^ 2) =
          a / N / (1 - a) ^ 2 := by
        rw [hsubk k]
        push_cast
        field_simp
      rw [this] at h2
      have h2' := mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 - a))
      have hc1 : a / N ≤ 1 / N := div_le_div_of_nonneg_right ha1.le hNpos.le
      calc (1 - a) ^ 2 * r ≤ (1 - a) ^ 2 * (a / N / (1 - a) ^ 2) := h2'
        _ = a / N := by field_simp
        _ ≤ 1 / Real.sqrt N ^ 2 := by rw [hs2]; exact hc1
    have hr2 : (1 - a) ^ 2 * r ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
      have h3' := mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 - a))
      calc (1 - a) ^ 2 * r ≤ (1 - a) ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (1 - a) ^ 2)) := h3'
        _ = 1 / ((k : ℝ) + 1) ^ 2 := by push_cast; field_simp
    have h4 := le_four_telescope hs1 (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) hr1 hr2
    have h5 : (1 - a) * r ≤ 4 / (1 - a) *
        (1 / (Real.sqrt N + k) - 1 / (Real.sqrt N + ((k + 1 : ℕ) : ℝ))) := by
      have e1 : Real.sqrt N + ((k : ℝ) + 1) - 1 = Real.sqrt N + k := by ring
      have e2 : Real.sqrt N + ((k : ℝ) + 1) = Real.sqrt N + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [e1, e2] at h4
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
      nlinarith
    have hrw : (1 - a) * (gser a (k + 1) - gser (a * (1 - ((k + 1 : ℕ) : ℝ) / N)) (k + 1)) =
        (1 - a) * ((a - a * (1 - ((k + 1 : ℕ) : ℝ) / N)) /
        (((k + 1 : ℕ) : ℝ) * (1 - a) * (1 - a * (1 - ((k + 1 : ℕ) : ℝ) / N)))) - (1 - a) * r := by
      rw [hr]
      ring
    rw [hrw, hmain]
    linarith
  have hE : ∀ k ∈ range x, (1 - a) * eSeq N a (k + 1) = 2 * a / N *
      (1 / ((1 - a + a / N * ((k : ℝ) + 1)) * (1 + ((k : ℝ) + 1) * (1 - a)))) := fun k _ => by
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    unfold eSeq
    rw [htk k]
    have : 0 < 1 - a + a / N * ((k : ℝ) + 1) := by positivity
    push_cast
    field_simp
  -- summing up
  have hDup := sum_le_sum hup
  have hDlow := sum_le_sum hlow
  rw [sum_sub_distrib, ← mul_sum, sum_telescope] at hDlow
  have hEsum : (1 - a) * ∑ k ∈ range x, eSeq N a (k + 1) ≤
      2 * a / N * (Real.log (1 + (1 - a) ^ 2 / (a / N) + (1 - a)) / ((1 - a) ^ 2 - a / N)) := by
    rw [mul_sum, sum_congr rfl hE, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_partial_fraction_le hθ hc hcθ x) (by positivity)
  have hD : (1 - a) * ∑ k ∈ range x, gser (a * (1 - ((k + 1 : ℕ) : ℝ) / N)) (k + 1) =
      (1 - a) * ∑ k ∈ range x, gser a (k + 1) - ∑ k ∈ range x, (1 - a) *
        (gser a (k + 1) - gser (a * (1 - ((k + 1 : ℕ) : ℝ) / N)) (k + 1)) := by
    rw [← mul_sum, sum_sub_distrib]
    ring
  have hΛup := sum_le_log_sub hθ hc.le x
  have hΛlow := log_sub_le_sum hθ hc.le x
  have hlogx : Real.log (1 - a + a * x / N) = Real.log (1 - a + a / N * x) := by
    congr 1
    ring
  have hxpos : (0 : ℝ) ≤ x := x.cast_nonneg
  have hmono : Real.log (1 - a + a / N * x) ≤ Real.log (1 - a + a / N * ((x : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlogc : Real.log (1 - a + a / N) - Real.log (1 - a) ≤ a / N / (1 - a) := by
    rw [← Real.log_div (by positivity) hθ.ne']
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 - a + a / N) / (1 - a))
    have e : (1 - a + a / N) / (1 - a) - 1 = a / N / (1 - a) := by field_simp; ring
    linarith
  have hsx : 4 / (1 - a) * (1 / Real.sqrt N - 1 / (Real.sqrt N + x)) ≤
      4 / ((1 - a) * Real.sqrt N) := by
    have h0 : 0 ≤ 1 / (Real.sqrt N + x) := by positivity
    have : 4 / ((1 - a) * Real.sqrt N) = 4 / (1 - a) * (1 / Real.sqrt N) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hθS := mul_le_mul_of_nonneg_left hSG hθ.le
  have hθS' := mul_le_mul_of_nonneg_left hSG' hθ.le
  rw [mul_sub] at hθS'
  rw [hlogx]
  constructor
  · nlinarith
  · nlinarith

/-! ### Measurability of the hitting time -/

open scoped ENNReal NNReal

/-- The path is constant on a right neighbourhood of every time. -/
private lemma ctmcPath_right_const {ι : Type*} (Q : Matrix ι ι ℝ) (i : ι)
    (ω : ℕ → (ι → ι) × ℝ) (t : ℝ≥0) :
    ∃ u : ℝ≥0∞, (t : ℝ≥0∞) < u ∧ ∀ t' : ℝ≥0, t ≤ t' → (t' : ℝ≥0∞) < u →
      ctmcPath Q i ω t' = ctmcPath Q i ω t := by
  classical
  by_cases h : ∃ n, (t : ℝ≥0∞) < ctmcJumpTime Q i ω (n + 1)
  · refine ⟨ctmcJumpTime Q i ω (Nat.find h + 1), Nat.find_spec h, fun t' htt' ht' => ?_⟩
    have hlow : ctmcJumpTime Q i ω (Nat.find h) ≤ t := by
      rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
      · rw [h0]
        simp [ctmcJumpTime]
      · have := Nat.find_min h (Nat.sub_lt h0 one_pos)
        have e : Nat.find h - 1 + 1 = Nat.find h := by omega
        rw [e] at this
        exact not_lt.1 this
    rw [ctmcPath_eq_of_mem i ω (hlow.trans (by exact_mod_cast htt')) ht',
      ctmcPath_eq_of_mem i ω hlow (Nat.find_spec h)]
  · refine ⟨⊤, ENNReal.coe_lt_top, fun t' htt' _ => ?_⟩
    have h' : ¬ ∃ n, (t' : ℝ≥0∞) < ctmcJumpTime Q i ω (n + 1) := fun ⟨n, hn⟩ =>
      h ⟨n, lt_of_le_of_lt (by exact_mod_cast htt') hn⟩
    simp only [ctmcPath, dite_eq_right h, dite_eq_right h']

/-- The hitting time is a measurable function of the steps. -/
private lemma measurable_ctmcHittingTime {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (Q : Matrix ι ι ℝ) (i : ι) (A : Set ι) :
    Measurable (ctmcHittingTime Q i A) := by
  refine measurable_of_Iio fun s => ?_
  have hset : ctmcHittingTime Q i A ⁻¹' Set.Iio s = ⋃ q : ℚ,
      ⋃ (_ : ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < s),
        {ω | ctmcPath Q i ω (Real.toNNReal q) ∈ A} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      unfold ctmcHittingTime at h
      obtain ⟨t, ht⟩ := iInf_lt_iff.1 h
      obtain ⟨htA, hts⟩ := iInf_lt_iff.1 ht
      obtain ⟨u, htu, hu⟩ := ctmcPath_right_const Q i ω t
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_min htu hts)
      refine ⟨q, hq2.trans_le (min_le_right _ _), ?_⟩
      rw [hu _ (ENNReal.coe_lt_coe.1 hq1).le (hq2.trans_le (min_le_left _ _))]
      exact htA
    · rintro ⟨q, hqs, hq⟩
      exact lt_of_le_of_lt (iInf₂_le (Real.toNNReal q) hq) hqs
  rw [hset]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    measurable_ctmcPath (Q := Q) i _ MeasurableSet.of_discrete

/-! ### The backward equations of the SIS logistic chain -/

open scoped Matrix

/-- The generator of the SIS logistic chain applied to `f`, at a state `i ≥ 1`. -/
private lemma sisRateMatrix_mulVec {N : ℕ} (lam mu : ℝ) (f : ℕ → ℝ) (i : Fin (N + 1))
    (hi : 1 ≤ (i : ℕ)) :
    (sisRateMatrix N lam mu *ᵥ fun j => f j) i =
      lam * i * (1 - (i : ℝ) / N) * (f ((i : ℕ) + 1) - f i) +
        mu * i * (f ((i : ℕ) - 1) - f i) := by
  have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
  set A := lam * i * (1 - (i : ℝ) / N) with hA
  set B := mu * (i : ℝ) with hB
  let g : ℕ → ℝ := fun n => (if n = (i : ℕ) + 1 then A else if n + 1 = (i : ℕ) then B
    else if n = (i : ℕ) then -(A + B) else 0) * f n
  have hrow : ∀ j : Fin (N + 1), sisRateMatrix N lam mu i j * f j = g j := fun j => by
    simp only [sisRateMatrix, g, Fin.ext_iff, hA, hB]
  have hg : ∀ n : ℕ, g n = (if n = (i : ℕ) + 1 then A * f n else 0) +
      (if n = (i : ℕ) - 1 then B * f n else 0) + (if n = (i : ℕ) then -(A + B) * f n else 0) := by
    intro n
    simp only [g]
    split_ifs <;> first | (exfalso; omega) | ring
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_congr rfl (fun j _ => hrow j), Fin.sum_univ_eq_sum_range g (N + 1),
    sum_congr rfl (fun n _ => hg n), sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    sum_ite_eq', ite_eq_left (show (i : ℕ) - 1 ∈ range (N + 1) from mem_range.2 (by omega)),
    ite_eq_left (show (i : ℕ) ∈ range (N + 1) from mem_range.2 (by omega))]
  by_cases htop : (i : ℕ) + 1 ∈ range (N + 1)
  · rw [ite_eq_left htop]
    ring
  · rw [ite_eq_right htop]
    have hiN' : (i : ℕ) = N := by
      rw [mem_range] at htop
      omega
    have hA0 : A = 0 := by
      have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [hA, hiN', div_self this]
      ring
    rw [hA0]
    ring

/-- **Uniqueness for the backward equations**: a function vanishing at `0` and annihilated by
the generator at every state `i ≥ 1` vanishes on `0, …, N`. -/
private lemma sis_unique {N : ℕ} {lam mu : ℝ} (hmu : 0 < mu) (g : ℕ → ℝ) (hg0 : g 0 = 0)
    (hg : ∀ i : Fin (N + 1), 1 ≤ (i : ℕ) → (sisRateMatrix N lam mu *ᵥ fun j => g j) i = 0) :
    ∀ n ≤ N, g n = 0 := by
  have hgen : ∀ k, 1 ≤ k → (hk : k ≤ N) →
      lam * k * (1 - (k : ℝ) / N) * (g (k + 1) - g k) + mu * k * (g (k - 1) - g k) = 0 :=
    fun k hk hkN => by
      have := hg ⟨k, by omega⟩ hk
      rwa [sisRateMatrix_mulVec lam mu g ⟨k, by omega⟩ hk] at this
  have hstep : ∀ k, 1 ≤ k → k ≤ N → g k = g (k - 1) := by
    refine down_induction ?_ ?_
    · rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0]
      · have h := hgen N h0 le_rfl
        have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        rw [div_self hN, sub_self, mul_zero, zero_mul, zero_add] at h
        have hmN : mu * N ≠ 0 := mul_ne_zero hmu.ne' hN
        have := (mul_eq_zero.1 h).resolve_left hmN
        linarith
    · intro k hk hkN ih
      have h := hgen k hk hkN.le
      have ih' : g (k + 1) = g k := ih
      rw [ih', sub_self, mul_zero, zero_add] at h
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have := (mul_eq_zero.1 h).resolve_left (mul_ne_zero hmu.ne' hk0)
      linarith
  intro n
  induction n with
  | zero => intro _; exact hg0
  | succ n ih =>
    intro hn
    rw [hstep (n + 1) (by omega) hn, Nat.add_sub_cancel]
    exact ih (by omega)

/-- **The exact mean extinction time**: `E T = (1 / μ) ∑_{k=1}^{x₀} D k` with `a = λ / μ`. -/
private lemma integral_extinctionTime_eq {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hlm : lam < mu)
    (x₀ : Fin (N + 1)) (hQ : IsRateMatrix (sisRateMatrix N lam mu)) :
    ∫ ω, (extinctionTime N lam mu x₀ ω).toReal ∂(ctmcInputMeasure hQ) =
      1 / mu * ∑ k ∈ range (x₀ : ℕ), dSeq N (lam / mu) (k + 1) := by
  have hmu : 0 < mu := hlam.trans hlm
  set a := lam / mu with ha
  have ha0 : 0 ≤ a := by positivity
  let m : ℕ → ℝ := fun n => 1 / mu * ∑ k ∈ range n, dSeq N a (k + 1)
  have hm0 : ∀ j : Fin (N + 1), 0 ≤ m j := fun j => by
    have hj : (j : ℕ) ≤ N := Nat.lt_succ_iff.1 j.isLt
    refine mul_nonneg (by positivity) (sum_nonneg fun k hk => ?_)
    rw [mem_range] at hk
    exact dSeq_nonneg ha0 (k + 1) (by omega) (by omega)
  have hm : ∀ i ∉ ({0} : Set (Fin (N + 1))),
      (sisRateMatrix N lam mu *ᵥ fun j => m j) i = -1 := by
    intro i hi
    have hi1 : 1 ≤ (i : ℕ) := by
      rw [Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero] at hi
      omega
    have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
    rw [sisRateMatrix_mulVec lam mu m i hi1]
    obtain ⟨p, hp⟩ : ∃ p, (i : ℕ) = p + 1 := ⟨(i : ℕ) - 1, by omega⟩
    have h1 : m ((i : ℕ) + 1) - m i = 1 / mu * dSeq N a ((i : ℕ) + 1) := by
      simp only [m, sum_range_succ]
      ring
    have h2 : m ((i : ℕ) - 1) - m i = -(1 / mu * dSeq N a i) := by
      simp only [m, hp, Nat.add_sub_cancel, sum_range_succ]
      ring
    rw [h1, h2, dSeq_rec a hi1 hiN]
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [ha]
    field_simp
    ring
  obtain ⟨hle, h0, heq⟩ := hQ.ctmcHittingTime_backward (m := fun j => m j) hm0 hm
  set P := ctmcInputMeasure hQ
  let e : ℕ → ℝ := fun n => if h : n < N + 1 then
    (∫⁻ ω, ctmcHittingTime (sisRateMatrix N lam mu) ⟨n, h⟩ {0} ω ∂P).toReal else 0
  have hej : ∀ j : Fin (N + 1),
      e j = (∫⁻ ω, ctmcHittingTime (sisRateMatrix N lam mu) j {0} ω ∂P).toReal := fun j => by
    simp only [e, dite_eq_left j.isLt]
  have he : (fun j : Fin (N + 1) => e j) =
      fun j => (∫⁻ ω, ctmcHittingTime (sisRateMatrix N lam mu) j {0} ω ∂P).toReal :=
    funext hej
  have hg := sis_unique (N := N) (lam := lam) hmu (fun n => e n - m n) (by
      have : e 0 = 0 := by
        have h := hej 0
        rw [h0 0 rfl] at h
        simpa using h
      simp [this, m]) (fun i hi1 => by
      have hi : i ∉ ({0} : Set (Fin (N + 1))) := by
        rw [Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
        omega
      have hsplit : (fun j : Fin (N + 1) => e j - m j) =
          (fun j : Fin (N + 1) => e j) - fun j : Fin (N + 1) => m j := rfl
      rw [hsplit, Matrix.mulVec_sub, Pi.sub_apply, he, heq i hi, hm i hi, sub_self])
  have hx : e x₀ = m x₀ := sub_eq_zero.1 (hg x₀ (Nat.lt_succ_iff.1 x₀.isLt))
  have hex := hej x₀
  have hmeas := measurable_ctmcHittingTime (sisRateMatrix N lam mu) x₀ {0}
  have hfin : ∫⁻ ω, ctmcHittingTime (sisRateMatrix N lam mu) x₀ {0} ω ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle x₀)
  unfold extinctionTime
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfin), ← hex, hx]

/-! ### Asymptotics -/

/-- The centring in terms of `a = λ / μ`: `2 log (1 - a) + log x - log (1 - a + a x / N)`. -/
private lemma centring_eq {N x : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hlm : lam < mu) (hx : 1 ≤ x)
    (hN : 1 ≤ N) :
    centring N lam mu x = 2 * Real.log (1 - lam / mu) + Real.log x -
      Real.log (1 - lam / mu + lam / mu * x / N) := by
  have hmu : 0 < mu := hlam.trans hlm
  have hθ : 0 < 1 - lam / mu := by
    rw [sub_pos, div_lt_one hmu]
    exact hlm
  have ha : 0 < lam / mu := div_pos hlam hmu
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : Real.log (mu - lam) = Real.log mu + Real.log (1 - lam / mu) := by
    rw [← Real.log_mul hmu.ne' hθ.ne']
    congr 1
    field_simp
  have h2 : Real.log lam = Real.log mu + Real.log (lam / mu) := by
    rw [← Real.log_mul hmu.ne' ha.ne']
    congr 1
    field_simp
  have hZ : 0 < 1 - lam / mu + lam / mu * x / N := by positivity
  have h3 : Real.log (1 + (mu - lam) * N / (lam * x)) = Real.log N +
      Real.log (1 - lam / mu + lam / mu * x / N) - Real.log (lam / mu) - Real.log x := by
    rw [← Real.log_mul hN'.ne' hZ.ne', ← Real.log_div (by positivity) ha.ne',
      ← Real.log_div (by positivity) hx'.ne']
    congr 1
    field_simp
    ring
  unfold centring
  rw [h1, h2, h3]
  ring

private lemma tendsto_log_ratio {a₀ : ℝ} (ha₀ : 0 < a₀) {y : ℕ → ℝ}
    (hy : Tendsto y atTop atTop) :
    Tendsto (fun N => 2 * (Real.log (2 + y N / a₀) / (y N - 1))) atTop (𝓝 0) := by
  have hz : Tendsto (fun N => 2 + y N / a₀) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) (hy.atTop_div_const ha₀)
    linarith
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop a₀ (-2 * a₀ - 1) 1 ha₀.ne').comp
    hz).const_mul 2
  rw [mul_zero] at h
  refine h.congr fun N => ?_
  have e : a₀ * (2 + y N / a₀) + (-2 * a₀ - 1) = y N - 1 := by
    field_simp
    ring
  simp only [Function.comp, pow_one, e]

/-- The lower error term is nonnegative and bounded by `2 log (2 + y / a₀) / (y - 1)`,
`y = (1 - a)² N`. -/
private lemma ell_bound {a a₀ N : ℝ} (ha₀ : 0 < a₀) (ha₀a : a₀ ≤ a) (ha1 : a < 1) (hN : 1 ≤ N)
    (hy : 1 < (1 - a) ^ 2 * N) :
    0 ≤ 2 * a / N * (Real.log (1 + (1 - a) ^ 2 / (a / N) + (1 - a)) / ((1 - a) ^ 2 - a / N)) ∧
    2 * a / N * (Real.log (1 + (1 - a) ^ 2 / (a / N) + (1 - a)) / ((1 - a) ^ 2 - a / N)) ≤
      2 * (Real.log (2 + (1 - a) ^ 2 * N / a₀) / ((1 - a) ^ 2 * N - 1)) := by
  have ha : 0 < a := ha₀.trans_le ha₀a
  have hNpos : 0 < N := by linarith
  have hθ : 0 < 1 - a := by linarith
  set y := (1 - a) ^ 2 * N with hydef
  have hy0 : 0 ≤ y := by positivity
  have hden : (1 - a) ^ 2 - a / N = (y - a) / N := by
    rw [hydef]
    field_simp
  have hfrac : (1 - a) ^ 2 / (a / N) = y / a := by
    rw [hydef]
    field_simp
  have hya : 0 < y - a := by linarith
  have hL0 : 0 ≤ Real.log (1 + y / a + (1 - a)) :=
    Real.log_nonneg (by have : 0 ≤ y / a := by positivity
                        linarith)
  have hL1 : Real.log (1 + y / a + (1 - a)) ≤ Real.log (2 + y / a₀) := by
    apply Real.log_le_log (by positivity)
    have : y / a ≤ y / a₀ := div_le_div_of_nonneg_left hy0 ha₀ ha₀a
    linarith
  have heq : 2 * a / N * (Real.log (1 + (1 - a) ^ 2 / (a / N) + (1 - a)) /
      ((1 - a) ^ 2 - a / N)) = 2 * a * Real.log (1 + y / a + (1 - a)) / (y - a) := by
    rw [hden, hfrac]
    field_simp
  rw [heq]
  constructor
  · positivity
  · rw [div_le_iff₀ hya]
    have h1 : 2 * a * Real.log (1 + y / a + (1 - a)) ≤ 2 * Real.log (2 + y / a₀) := by
      nlinarith
    have h2 : 0 ≤ Real.log (2 + y / a₀) := hL0.trans hL1
    have h3 : 2 * Real.log (2 + y / a₀) ≤ 2 * (Real.log (2 + y / a₀) / (y - 1)) * (y - a) := by
      have hy1 : 0 < y - 1 := by linarith
      have hq : 1 ≤ (y - a) / (y - 1) := by
        rw [le_div_iff₀ hy1]
        linarith
      have e : 2 * (Real.log (2 + y / a₀) / (y - 1)) * (y - a) =
          2 * Real.log (2 + y / a₀) * ((y - a) / (y - 1)) := by ring
      rw [e]
      nlinarith
    linarith

/-- **Mean extinction time** (Brightwell, House and Luczak 2018, consequence of Theorem 1.1
stated after Eq. (1.4)). Under the hypotheses of `tendsto_extinctionTime_gumbel`,

  `E T_N = (centring + γ + o(1)) / (μ - λ)`,

where `γ` is the Euler–Mascheroni constant, the mean of the standard Gumbel law: the expected
centred and scaled extinction time tends to `γ`.

Source: Brightwell, House and Luczak (2018), Section 1.2. -/
public theorem tendsto_mean_extinctionTime (lam mu : ℕ → ℝ) (x₀ : (N : ℕ) → Fin (N + 1))
    (hQ : ∀ N, IsRateMatrix (sisRateMatrix N (lam N) (mu N)))
    (hbdd : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ N in atTop,
      c ≤ lam N ∧ lam N ≤ C ∧ c ≤ mu N ∧ mu N ≤ C)
    (hgap : Tendsto (fun N : ℕ => (mu N - lam N) * Real.sqrt N) atTop atTop)
    (hinit : Tendsto (fun N : ℕ => ((x₀ N : ℕ) : ℝ) * (mu N - lam N)) atTop atTop) :
    Tendsto (fun N : ℕ => (mu N - lam N) *
        (∫ ω, (extinctionTime N (lam N) (mu N) (x₀ N) ω).toReal ∂(ctmcInputMeasure (hQ N)))
      - centring N (lam N) (mu N) (x₀ N)) atTop (𝓝 Real.eulerMascheroniConstant) := by
  obtain ⟨c, C, hc, hev⟩ := hbdd
  obtain ⟨N₀, hN₀⟩ := hev.exists
  have hC : 0 < C := hc.trans_le (hN₀.1.trans hN₀.2.1)
  have ha₀ : 0 < c / C := div_pos hc hC
  have hbasic : ∀ᶠ N in atTop, 0 < lam N ∧ lam N < mu N ∧ c / C ≤ lam N / mu N ∧
      1 ≤ (x₀ N : ℕ) ∧ 0 ≤ (mu N - lam N) * Real.sqrt N ∧ mu N ≤ C ∧
      0 ≤ ((x₀ N : ℕ) : ℝ) * (mu N - lam N) := by
    filter_upwards [hev, hgap.eventually_gt_atTop 0, hinit.eventually_gt_atTop 0] with N
      hb h5 h6
    obtain ⟨h1, -, h3, h4⟩ := hb
    have hsq := Real.sqrt_nonneg (N : ℝ)
    have hlm : lam N < mu N := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hx : 0 < ((x₀ N : ℕ) : ℝ) := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hmu : 0 < mu N := hc.trans_le h3
    refine ⟨hc.trans_le h1, hlm, ?_, Nat.cast_pos.1 hx, h5.le, h4, h6.le⟩
    rw [div_le_div_iff₀ hC hmu]
    nlinarith
  -- `θ √N → ∞` and `θ x → ∞`, where `θ = 1 - λ / μ`
  have hθs : Tendsto (fun N : ℕ => (1 - lam N / mu N) * Real.sqrt N) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hgap.atTop_div_const hC)
    filter_upwards [hbasic] with N ⟨hl, hlm, _, _, h5, h4, _⟩
    have hmu : 0 < mu N := hl.trans hlm
    rw [show (1 - lam N / mu N) * Real.sqrt N = (mu N - lam N) * Real.sqrt N / mu N by
      field_simp]
    exact div_le_div_of_nonneg_left h5 hmu h4
  have hθx : Tendsto (fun N : ℕ => (1 - lam N / mu N) * ((x₀ N : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hinit.atTop_div_const hC)
    filter_upwards [hbasic] with N ⟨hl, hlm, _, _, _, h4, h7⟩
    have hmu : 0 < mu N := hl.trans hlm
    rw [show (1 - lam N / mu N) * ((x₀ N : ℕ) : ℝ) = ((x₀ N : ℕ) : ℝ) * (mu N - lam N) / mu N by
      field_simp]
    exact div_le_div_of_nonneg_left h7 hmu h4
  have hxR : Tendsto (fun N : ℕ => ((x₀ N : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hθx
    filter_upwards [hbasic] with N ⟨hl, hlm, _, _, _, _, _⟩
    have hmu : 0 < mu N := hl.trans hlm
    have : 0 ≤ lam N / mu N := by positivity
    have hx0 : (0 : ℝ) ≤ ((x₀ N : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hH : Tendsto (fun N : ℕ => (harmonic (x₀ N : ℕ) : ℝ) - Real.log ((x₀ N : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (tendsto_natCast_atTop_iff.1 hxR)
  -- the upper error terms
  have hu1 : Tendsto (fun N : ℕ => 1 / ((((x₀ N : ℕ) : ℝ) + 1) * (1 - lam N / mu N)))
      atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => (((x₀ N : ℕ) : ℝ) + 1) * (1 - lam N / mu N)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hθx
      filter_upwards [hbasic] with N ⟨hl, hlm, _, _, _, _, _⟩
      have hθ : 0 < 1 - lam N / mu N := by
        rw [sub_pos, div_lt_one (hl.trans hlm)]
        exact hlm
      nlinarith
    refine h.inv_tendsto_atTop.congr fun N => ?_
    rw [Pi.inv_apply, one_div]
  have hu2 : Tendsto (fun N : ℕ => 4 / ((1 - lam N / mu N) * Real.sqrt N)) atTop (𝓝 0) := by
    have h := hθs.inv_tendsto_atTop.const_mul 4
    rw [mul_zero] at h
    simpa only [div_eq_mul_inv, Pi.inv_apply] using h
  have hu3 : Tendsto (fun N : ℕ => lam N / mu N / N / (1 - lam N / mu N)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hθs.inv_tendsto_atTop ?_ ?_
    · filter_upwards [hbasic] with N ⟨hl, hlm, _, _, _, _, _⟩
      have hθ : 0 < 1 - lam N / mu N := by
        rw [sub_pos, div_lt_one (hl.trans hlm)]
        exact hlm
      have : 0 < lam N / mu N := div_pos hl (hl.trans hlm)
      positivity
    · filter_upwards [hbasic] with N ⟨hl, hlm, _, hx1, _, _, _⟩
      have hmu : 0 < mu N := hl.trans hlm
      have hθ : 0 < 1 - lam N / mu N := by
        rw [sub_pos, div_lt_one hmu]
        exact hlm
      have ha1 : lam N / mu N < 1 := by linarith
      have ha0 : 0 < lam N / mu N := div_pos hl hmu
      have hN1 : 1 ≤ N := hx1.trans (Nat.lt_succ_iff.1 (x₀ N).isLt)
      have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hs1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 hN1'
      have hsN : Real.sqrt N ≤ N := by
        nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ N)]
      simp only [Pi.inv_apply]
      rw [div_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 < (1 - lam N / mu N) * Real.sqrt N := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsN hθ.le]
  -- the lower error term
  have hy : Tendsto (fun N : ℕ => (1 - lam N / mu N) ^ 2 * N) atTop atTop := by
    refine ((tendsto_pow_atTop two_ne_zero).comp hθs).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with N _
    simp only [Function.comp, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hℓ : Tendsto (fun N : ℕ => 2 * (lam N / mu N) / N *
      (Real.log (1 + (1 - lam N / mu N) ^ 2 / (lam N / mu N / N) + (1 - lam N / mu N)) /
        ((1 - lam N / mu N) ^ 2 - lam N / mu N / N))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_log_ratio ha₀ hy) ?_ ?_
    · filter_upwards [hbasic, hy.eventually_gt_atTop 1] with N ⟨hl, hlm, ha₀a, hx1, _, _, _⟩ hy1
      have hN1 : 1 ≤ N := hx1.trans (Nat.lt_succ_iff.1 (x₀ N).isLt)
      have ha1 : lam N / mu N < 1 := (div_lt_one (hl.trans hlm)).2 hlm
      exact (ell_bound ha₀ ha₀a ha1 (by exact_mod_cast hN1) hy1).1
    · filter_upwards [hbasic, hy.eventually_gt_atTop 1] with N ⟨hl, hlm, ha₀a, hx1, _, _, _⟩ hy1
      have hN1 : 1 ≤ N := hx1.trans (Nat.lt_succ_iff.1 (x₀ N).isLt)
      have ha1 : lam N / mu N < 1 := (div_lt_one (hl.trans hlm)).2 hlm
      exact (ell_bound ha₀ ha₀a ha1 (by exact_mod_cast hN1) hy1).2
  -- the squeeze
  have hlow := hH.sub hℓ
  rw [sub_zero] at hlow
  have hup := hH.add ((hu1.add hu2).add hu3)
  rw [add_zero, add_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hbasic, hy.eventually_gt_atTop 1] with N ⟨hl, hlm, _, hx1, _, _, _⟩ hy1
    have hmu : 0 < mu N := hl.trans hlm
    have hxN : (x₀ N : ℕ) ≤ N := Nat.lt_succ_iff.1 (x₀ N).isLt
    have ha1 : lam N / mu N < 1 := (div_lt_one hmu).2 hlm
    have hF := (main_estimate (div_pos hl hmu) ha1 hx1 hxN (by linarith)).2
    rw [integral_extinctionTime_eq hl hlm (x₀ N) (hQ N), centring_eq hl hlm hx1 (hx1.trans hxN)]
    have e : (mu N - lam N) * (1 / mu N * ∑ k ∈ range (x₀ N : ℕ), dSeq N (lam N / mu N) (k + 1)) =
        (1 - lam N / mu N) * ∑ k ∈ range (x₀ N : ℕ), dSeq N (lam N / mu N) (k + 1) := by
      field_simp
    rw [e]
    exact hF
  · filter_upwards [hbasic, hy.eventually_gt_atTop 1] with N ⟨hl, hlm, _, hx1, _, _, _⟩ hy1
    have hmu : 0 < mu N := hl.trans hlm
    have hxN : (x₀ N : ℕ) ≤ N := Nat.lt_succ_iff.1 (x₀ N).isLt
    have ha1 : lam N / mu N < 1 := (div_lt_one hmu).2 hlm
    have hF := (main_estimate (div_pos hl hmu) ha1 hx1 hxN (by linarith)).1
    rw [integral_extinctionTime_eq hl hlm (x₀ N) (hQ N), centring_eq hl hlm hx1 (hx1.trans hxN)]
    have e : (mu N - lam N) * (1 / mu N * ∑ k ∈ range (x₀ N : ℕ), dSeq N (lam N / mu N) (k + 1)) =
        (1 - lam N / mu N) * ∑ k ∈ range (x₀ N : ℕ), dSeq N (lam N / mu N) (k + 1) := by
      field_simp
    rw [e]
    linarith

end WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted
