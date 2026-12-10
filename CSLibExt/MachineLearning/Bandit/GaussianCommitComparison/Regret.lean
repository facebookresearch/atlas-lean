/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.Analysis
public import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.IndexTails
public import Mathlib.Order.Filter.ENNReal

/-! # Leading regret constant of UCB$^\ast$ for two Gaussian arms -/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace Cslib.MachineLearning.Bandit.GaussianCommitComparison

private theorem bonus_small {T u : ℕ} {d : ℝ} (hd : 0 < d) (hT : 1 ≤ T) (hu : 1 ≤ u)
    (hceil : 2 * log T / d ^ 2 ≤ u) (s : ℕ) (hs : s ∈ Icc u T) :
    √(2 * log ((T : ℝ) / s) / s) ≤ d := by
  have hus : (u : ℝ) ≤ s := by exact_mod_cast (mem_Icc.mp hs).1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hu.trans (mem_Icc.mp hs).1
  have hs0 : (0 : ℝ) < s := by linarith
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hl : log ((T : ℝ) / s) ≤ log T :=
    Real.log_le_log (div_pos hT0 hs0) (div_le_self hT0.le hs1)
  apply Real.sqrt_le_iff.mpr ⟨hd.le, (div_le_iff₀ hs0).mpr ?_⟩
  have h := (div_le_iff₀ (sq_pos_of_pos hd)).mp (hceil.trans hus)
  linarith [mul_comm (s : ℝ) (d^2)]

/- Reduction to the two fixed-count tails, with a slack that is held constant as the horizon grows.
-/
private theorem regret_bound_from_index_tails {ν : StochasticBandit 2} (a i : Fin 2)
    (hgap : ν.mean i < ν.mean a) (hν : ν.HasFiniteMeans) {ε C : ℝ}
    (he : 2 * ε < ν.mean a - ν.mean i)
    (hup : ∀ s : ℕ, 0 < s → (UCB.stackLaw ν).real
      {X | ν.mean i + ε ≤ UCB.empMean (fun r ↦ X r i) s} ≤ exp (-(s : ℝ)*ε^2/2))
    (hdown : ∀ s T : ℕ, 0 < s → s ≤ T → (T : ℝ) * (UCB.stackLaw ν).real
      {X | UCB.empMean (fun r ↦ X r a) s + √(2 * log ((T : ℝ) / s) / s) ≤ ν.mean a - ε} ≤
        s * exp (-(s : ℝ)*ε^2/2))
    (hsum : ∀ T : ℕ, (∑ s ∈ Icc 1 T, (exp (-(s : ℝ)*ε^2/2) + s*exp (-(s : ℝ)*ε^2/2))) ≤ C)
    (T : ℕ) (hT : 1 ≤ T) : regret ν (ucbStar T) T ≤
      (ν.mean a - ν.mean i) * (2 * log T / (ν.mean a - ν.mean i - 2*ε)^2 + (1 + C)) := by
  let d := ν.mean a - ν.mean i - 2*ε
  let L := 2 * log T / d^2
  let u := max 1 ⌈L⌉₊
  have hd : 0 < d := sub_pos.mpr he
  have hL : 0 ≤ L := div_nonneg (mul_nonneg zero_le_two (log_natCast_nonneg _)) (sq_nonneg _)
  have hu : 1 ≤ u := le_max_left _ _
  have hceil : L ≤ u := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈L⌉₊)
  have hur : (u : ℝ) ≤ L + 1 := by
    dsimp only [u]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hL).le
  have hb := integral_pullCount_star_le (ν := ν) T a i hu (ν.mean a - ε) (ν.mean i + ε)
    (fun s hs ↦ (bonus_small hd hT hu hceil s hs).trans_eq (by dsimp [d]; ring))
  rw [regret_two_eq ν (ucbStar T) T a i hgap hν]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hgap.le)
  refine hb.trans ?_
  calc
    _ ≤ u + ∑ s ∈ Icc 1 T, (exp (-(s:ℝ)*ε^2/2) + s*exp (-(s:ℝ)*ε^2/2)) := by
      refine add_le_add le_rfl ?_
      exact sum_le_sum fun s hs ↦ add_le_add (hup s (mem_Icc.mp hs).1)
        (hdown s T (mem_Icc.mp hs).1 (mem_Icc.mp hs).2)
    _ ≤ _ := by have h := hsum T; change _ ≤ L + (1+C); linarith

private theorem centeredGaussian (m : ℝ) :
    HasSubgaussianMGF (fun r ↦ r - m) 1 (gaussianReal m 1) := by
  have hm : Measurable (fun r : ℝ ↦ r - m) := measurable_id.sub_const m
  apply (HasSubgaussianMGF.id_map_iff hm.aemeasurable).mp
  rw [gaussianReal_map_sub_const, sub_self]
  exact ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ by simp [mgf_id_gaussianReal]⟩

/- A logarithmic leading constant obtained by letting a positive slack tend to zero. -/
private theorem limsup_regret_of_log_bound {R : ℕ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hR : ∀ T, 0 ≤ R T)
    (h : ∀ ε : ℝ, 0 < ε → 2*ε < Δ → ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
      R T ≤ Δ * (2 * log T / (Δ - 2*ε)^2 + C)) :
    limsup (fun T : ℕ ↦ ENNReal.ofReal (R T / log T)) atTop ≤ ENNReal.ofReal (2 / Δ) := by
  let U := fun T : ℕ ↦ R T / log T
  have hc : atTop.IsCoboundedUnder (· ≤ ·) U :=
    isCoboundedUnder_le_of_le _ (fun T ↦ div_nonneg (hR T) (Real.log_natCast_nonneg _))
  have hlim (ε : ℝ) (he : 0 < ε) (he' : 2*ε < Δ) :
      atTop.IsBoundedUnder (· ≤ ·) U ∧ limsup U atTop ≤ 2 * Δ / (Δ-2*ε)^2 := by
    obtain ⟨C, hC⟩ := h ε he he'
    let v := fun T : ℕ ↦ 2*Δ / (Δ-2*ε)^2 + Δ*C * (log T)⁻¹
    have hv : Tendsto v atTop (𝓝 (2*Δ / (Δ-2*ε)^2)) := by
      simpa [v] using (tendsto_const_nhds (x := 2*Δ/(Δ-2*ε)^2)).add
        ((tendsto_inv_atTop_zero.comp <|
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul (Δ*C))
    have huv : ∀ᶠ T : ℕ in atTop, U T ≤ v T := by
      filter_upwards [eventually_ge_atTop 2] with T hT
      have hl : 0 < log (T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
      change R T / log T ≤ _
      rw [div_le_iff₀ hl]
      refine (hC T (by omega)).trans_eq ?_
      dsimp [v]; field_simp [hl.ne', (sub_pos.mpr he').ne']
    exact ⟨hv.isBoundedUnder_le.mono_le huv,
      (limsup_le_limsup huv hc hv.isBoundedUnder_le).trans_eq hv.limsup_eq⟩
  have ht : Tendsto (fun ε : ℝ ↦ 2 * Δ / (Δ - 2*ε)^2) (𝓝[>] 0) (𝓝 (2 / Δ)) := by
    have ht' : ContinuousAt (fun ε : ℝ ↦ 2*Δ / (Δ-2*ε)^2) 0 := by
      fun_prop (disch := simp [hΔ.ne'])
    convert ht'.tendsto.mono_left nhdsWithin_le_nhds using 2
    field_simp [hΔ.ne']; ring
  have hbounded := (hlim (Δ / 4) (by linarith) (by linarith)).1
  rw [← ENNReal.ofReal_limsup hc hbounded]
  apply ENNReal.ofReal_le_ofReal
  apply ge_of_tendsto ht
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < Δ / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : 0 < Δ / 2))
  filter_upwards [self_mem_nhdsWithin, hnear] with ε he he'
  exact (hlim ε he (by linarith)).2


private theorem limsup_star_of_subGaussian {ν : StochasticBandit 2}
    (hν : ∀ j, HasSubgaussianMGF (fun r ↦ r - ν.mean j) 1 (ν.law j))
    (a i : Fin 2) (hgap : ν.mean i < ν.mean a) :
    limsup (fun T : ℕ ↦ ENNReal.ofReal (regret ν (ucbStar T) T / log T)) atTop ≤
      ENNReal.ofReal (2 / (ν.mean a - ν.mean i)) := by
  have hfin := UCB.hasFiniteMeans_of_hasSubgaussianMGF hν
  apply limsup_regret_of_log_bound (sub_pos.mpr hgap) (fun T ↦ regret_nonneg ν (ucbStar T) hfin T)
  intro ε he hsmall
  obtain ⟨C, hC⟩ := sum_exp_tails_bounded he
  refine ⟨1+C, fun T hT ↦ regret_bound_from_index_tails a i hgap hfin hsmall ?_ ?_ hC T hT⟩
  · exact fun _ hs ↦ measureReal_empMean_ge hν i he hs
  · exact fun _ _ hs hsT ↦ measureReal_empMean_add_bonus_le hν a he hs hsT

/-- **Leading regret constant of two-arm UCB$^\ast$.** Suppose the two arm laws are unit-variance
Gaussian with distinct means $\mu_0,\mu_1$. Let $\Delta=|\mu_0-\mu_1|$. At each integer horizon
$T$, use the UCB$^\ast$ policy with this horizon, maximizing the empirical mean plus
$\sqrt{2\log(T/s)/s}$ at positive arm count $s$ and pulling unobserved arms first,
with ties resolved toward arm zero. Its expected
cumulative regret $R_\mu(T)$ satisfies $\limsup_{T\to\infty}R_\mu(T)/\log T\le 2/\Delta$.
The upper limit is taken in the extended nonnegative reals; unbounded logarithmic ratios
are therefore excluded. Finitely many horizons with zero logarithm do not affect the upper limit.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4, Algorithm 5 and Theorem 8.
The main paper states a limsup equality as well as finite-time and minimax bounds; this theorem
states only the upper direction of the equality. The supplementary proof was not consulted.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem limsup_regret_ucbStar_div_log (μ : Fin 2 → ℝ) (hgap : μ 0 ≠ μ 1)
    (ν : StochasticBandit 2) (hlaw : ∀ j, ν.law j = gaussianReal (μ j) 1) :
    limsup (fun T : ℕ ↦ ENNReal.ofReal (regret ν (ucbStar T) T / log T)) atTop ≤
      ENNReal.ofReal (2 / |μ 0 - μ 1|) := by
  have hm (j : Fin 2) : ν.mean j = μ j := by
    rw [StochasticBandit.mean, hlaw]; exact integral_id_gaussianReal
  have hsub (j : Fin 2) : HasSubgaussianMGF (fun r ↦ r - ν.mean j) 1 (ν.law j) := by
    rw [hm, hlaw]; exact centeredGaussian _
  rcases lt_or_gt_of_ne hgap with h | h
  · simpa only [hm, abs_of_neg (sub_neg.mpr h), neg_sub] using
      limsup_star_of_subGaussian hsub 1 0 (by simpa only [hm])
  · simpa only [hm, abs_of_pos (sub_pos.mpr h)] using
      limsup_star_of_subGaussian hsub 0 1 (by simpa only [hm])

end Cslib.MachineLearning.Bandit.GaussianCommitComparison
