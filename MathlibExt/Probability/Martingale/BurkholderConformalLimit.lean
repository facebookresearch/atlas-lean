/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformalTail
public import MathlibExt.Probability.Martingale.BurkholderMajorization

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# Removing the smoothing: the `p`-th moment bound for the stopped conformal walk

`pathAvg_stopped_le_time` bounds the average of the smoothed function
`U_η(x, y) = Φ(√(|x|² + η²), √(|y|² + η²))` along the conformal walk stopped at the exit of the
ball of radius `R`. This file lets `η → 0` and applies Burkholder's majorization.

* The smoothed radii move by at most `|η|` (`abs_smoothNorm_sub`), and `Φ` is uniformly
  continuous on bounded sets (`bjΦ_unif`), so for every `ε` some `η ≠ 0` makes `U_η` and the
  radial function `U(x, y) = Φ(|x|, |y|)` (`radU`) `ε`-close on a ball (`smoothU_close`). No
  derivative bound is used.
* The stopped walk stays in the ball of radius `R + |h| R` (`stopped_inBall_le`), since one step
  moves each coordinate by at most `|h| R`.
* Hence `E U(stopped walk) ≤ U(z₀) + ε (T + 2)` for small `h`, uniformly in the scheme
  (`pathAvg_stopped_radU_le`).
* With Burkholder's majorization `|y|^p - (p-1)^p |x|^p ≤ α_p Φ(|x|, |y|)` (`burkholderMajorizes`,
  `p ≥ 2`) and `Φ(|x₀|, 0) ≤ 0`, a walk started at `(x₀, 0)` satisfies
  `E|Y_stop|^p ≤ (p-1)^p E|X_stop|^p + ε` (`pathAvg_rpow_stopped_le`).

The constant `p - 1` goes with the sharp Bañuelos–Janakiraman range `p|κ|² ≤ 2(p-1)` of the
transform constant. For a conformal `Y` with `d⟨Y⟩ ≤ d⟨X⟩` this rescales to `√(p(p-1)/2)`: with
`|κ|² = 2(p-1)/p` the scheme's `Y` is `√(2(p-1)/p)` times such a `Y`, and
`(p-1)/√(2(p-1)/p) = √(p(p-1)/2)`.

## Main results

* `abs_smoothNorm_sub`, `continuous_bjΦ`, `bjΦ_unif`, `smoothU_close`.
* `stopped_inBall_le`.
* `pathAvg_stopped_radU_le`.
* `rpow_sub_le_radU`, `radU_zero_right_nonpos`, `pathAvg_rpow_stopped_le`.
-/

open Complex ComplexConjugate Set
open MathlibExt.Probability.Martingale.BurkholderBellman
  (burkholderU burkholderα burkholderβ)
open MathlibExt.Probability.Martingale.BurkholderMajorization
  (burkholderMajorizes burkholderβ_of_two_le)
open ConfScheme

/-! ### The smoothing is uniformly small -/

/-- Burkholder's function on `ℂ × ℂ` in radial form, `U(x, y) = Φ(|x|, |y|)` (without `α_p`). -/
noncomputable def radU (p : ℝ) (x y : ℂ) : ℝ := bjΦ p ‖x‖ ‖y‖

lemma norm_le_smoothNorm (η : ℝ) (x : ℂ) : ‖x‖ ≤ smoothNorm η x := by
  unfold smoothNorm
  calc ‖x‖ = √(‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ √(‖x‖ ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η])

lemma smoothNorm_le (η : ℝ) (x : ℂ) : smoothNorm η x ≤ ‖x‖ + |η| := by
  unfold smoothNorm
  have h0 : 0 ≤ ‖x‖ + |η| := by positivity
  calc √(‖x‖ ^ 2 + η ^ 2) ≤ √((‖x‖ + |η|) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x, abs_nonneg η, sq_abs η])
    _ = ‖x‖ + |η| := Real.sqrt_sq h0

/-- The smoothed radius is within `|η|` of the radius. -/
lemma abs_smoothNorm_sub (η : ℝ) (x : ℂ) : |smoothNorm η x - ‖x‖| ≤ |η| := by
  have h1 := norm_le_smoothNorm η x
  have h2 := smoothNorm_le η x
  rw [abs_le]
  constructor <;> linarith [abs_nonneg η]

lemma continuous_bjΦ {p : ℝ} (hp : 1 ≤ p) : Continuous fun q : ℝ × ℝ => bjΦ p q.1 q.2 := by
  unfold bjΦ
  exact (continuous_snd.sub (continuous_const.mul continuous_fst)).mul
    ((continuous_fst.add continuous_snd).rpow_const fun _ => Or.inr (by linarith))

/-- `Φ` is uniformly continuous on the square `[-M, M]²`. -/
lemma bjΦ_unif {p : ℝ} (hp : 1 ≤ p) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ a b a' b' : ℝ, |a| ≤ M → |b| ≤ M → |a'| ≤ M → |b'| ≤ M →
      |a' - a| < d → |b' - b| < d → |bjΦ p a' b' - bjΦ p a b| < ε := by
  have hU := (isCompact_closedBall (0 : ℝ × ℝ) M).uniformContinuousOn_of_continuous
    (continuous_bjΦ hp).continuousOn
  obtain ⟨d, hd, hdU⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  refine ⟨d, hd, fun a b a' b' ha hb ha' hb' h1 h2 => ?_⟩
  have mem : ∀ u v : ℝ, |u| ≤ M → |v| ≤ M → (u, v) ∈ Metric.closedBall (0 : ℝ × ℝ) M :=
    fun u v hu hv => by
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
      exact max_le hu hv
  have := hdU (a', b') (mem a' b' ha' hb') (a, b) (mem a b ha hb) (by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt h1 h2)
  simpa [Real.dist_eq] using this

/-- **The smoothing is uniformly small on a ball**: for every `ε > 0` some `η ≠ 0` makes `U_η`
and `U` `ε`-close on `|x|, |y| ≤ M`. -/
theorem smoothU_close {p : ℝ} (hp : 1 ≤ p) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ≠ 0, ∀ x y : ℂ, ‖x‖ ≤ M → ‖y‖ ≤ M → |smoothU p η x y - radU p x y| ≤ ε := by
  obtain ⟨d, hd, hU⟩ := bjΦ_unif hp (M + 1) hε
  set η := min (d / 2) 1 with hηdef
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηd : |η| < d := by
    rw [abs_of_pos hη0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨η, hη0.ne', fun x y hx hy => ?_⟩
  have ax := smoothNorm_le η x
  have ay := smoothNorm_le η y
  have px := norm_le_smoothNorm η x
  have py := norm_le_smoothNorm η y
  have habs : |η| ≤ 1 := by rw [abs_of_pos hη0]; exact hη1
  unfold smoothU radU
  refine (hU _ _ _ _ ?_ ?_ ?_ ?_ ((abs_smoothNorm_sub η x).trans_lt hηd)
    ((abs_smoothNorm_sub η y).trans_lt hηd)).le
  · rw [abs_of_nonneg (norm_nonneg _)]; linarith
  · rw [abs_of_nonneg (norm_nonneg _)]; linarith
  · rw [abs_of_nonneg ((norm_nonneg _).trans px)]; linarith
  · rw [abs_of_nonneg ((norm_nonneg _).trans py)]; linarith

/-! ### The stopped walk stays in a slightly larger ball -/

/-- Started in the ball of radius `R`, with amplitudes bounded by `R` while alive, the stopped
walk stays in the ball of radius `R + |h| R`: one step moves each coordinate by at most `|h| R`. -/
lemma stopped_inBall_le {S : ConfScheme} {h R : ℝ} {z₀ : ℂ × ℂ} (hz₀ : InBall R z₀)
    (hA : ∀ σ, (S.stopped h R z₀ σ).2 = true →
      ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ R ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ R) (σ : List (Fin 4)) :
    InBall (R + |h| * R) (S.stopped h R z₀ σ).1 := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hz₀.1
  have hhR : 0 ≤ |h| * R := by positivity
  induction σ with
  | nil =>
    simp only [stopped]
    exact ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
  | cons j σ ih =>
    by_cases hσ : (S.stopped h R z₀ σ).2 = true
    · have hb := stopped_inBall σ hσ
      obtain ⟨h1, h2⟩ := hA σ hσ
      simp only [stopped, hσ, ↓reduceIte, ConfScheme.step]
      have nh : ‖(h : ℂ)‖ = |h| := by rw [Complex.norm_real, Real.norm_eq_abs]
      constructor
      · calc _ ≤ ‖(S.stopped h R z₀ σ).1.1‖ + ‖(h : ℂ) * stepH (S.α σ) (S.β σ) (S.γ σ) j‖ :=
              norm_add_le _ _
          _ ≤ R + |h| * R := by
              rw [norm_mul, nh]
              gcongr
              · exact hb.1
              · exact (norm_stepH_le _ _ _ j).trans h1
      · calc _ ≤ ‖(S.stopped h R z₀ σ).1.2‖ + ‖(h : ℂ) * stepK (S.κ σ) (S.α σ) j‖ :=
              norm_add_le _ _
          _ ≤ R + |h| * R := by
              rw [norm_mul, nh, norm_stepK]
              gcongr
              exact hb.2
    · have hσ' : (S.stopped h R z₀ σ).2 = false := by simpa using hσ
      rw [stopped_cons_of_dead j σ hσ']
      exact ih

/-! ### The limit `η → 0` -/

/-- **Summed estimate for Burkholder's function itself.** For `|h| ≤ δ(p, R, ε)`, every scheme
started in the ball of radius `R` whose amplitudes satisfy `|α| + |β| + |γ| ≤ R`, `|κ||α| ≤ R`
and `p|κ|² ≤ 2(p-1)` while alive, and `N h² = T`:
`E U(stopped walk) ≤ U(z₀) + ε (T + 2)`, with `U(x, y) = Φ(|x|, |y|)`. -/
theorem pathAvg_stopped_radU_le {p : ℝ} (hp : 2 ≤ p) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : ConfScheme) (z₀ : ℂ × ℂ) (h : ℝ), |h| ≤ δ → InBall R z₀ →
      (∀ σ, (S.stopped h R z₀ σ).2 = true →
        ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ R ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ R ∧
          p * ‖S.κ σ‖ ^ 2 ≤ 2 * (p - 1)) → ∀ (N : ℕ) (T : ℝ), N * h ^ 2 = T →
        pathAvg N (fun σ => radU p (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2) ≤
          radU p z₀.1 z₀.2 + ε * (T + 2) := by
  obtain ⟨η, hη, hclose⟩ := smoothU_close (by linarith : (1 : ℝ) ≤ p) (R + R) hε
  obtain ⟨δ, hδ, H⟩ := pathAvg_stopped_le_time hp hη R hε
  refine ⟨min δ 1, by positivity, fun S z₀ h hh hz₀ hA N T hT => ?_⟩
  have hh1 : |h| ≤ 1 := hh.trans (min_le_right _ _)
  have hhR : |h| * R ≤ R := mul_le_of_le_one_left hR hh1
  have hM : ∀ σ, InBall (R + R) (S.stopped h R z₀ σ).1 := fun σ => by
    have := stopped_inBall_le hz₀ (fun σ hσ => ⟨(hA σ hσ).1, (hA σ hσ).2.1⟩) σ
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hstep := H S z₀ h (hh.trans (min_le_left _ _)) hA N T hT
  have h0 := hclose z₀.1 z₀.2 (by linarith [hz₀.1]) (by linarith [hz₀.2])
  rw [abs_le] at h0
  have hT0 : 0 ≤ T := by rw [← hT]; positivity
  have hεT : ε * T / 2 ≤ ε * T := by nlinarith [mul_nonneg hε.le hT0]
  calc pathAvg N (fun σ => radU p (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2)
      ≤ pathAvg N (fun σ =>
          smoothU p η (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2 + ε) :=
        pathAvg_mono N fun σ _ => by
          have := hclose _ _ (hM σ).1 (hM σ).2
          rw [abs_le] at this
          linarith
    _ = pathAvg N (fun σ =>
          smoothU p η (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2) + ε :=
        pathAvg_add_const N _ ε
    _ ≤ radU p z₀.1 z₀.2 + ε * (T + 2) := by linarith

/-! ### Majorization -/

/-- `α_p > 0`. -/
lemma burkholderα_pos' {p : ℝ} (hp : 1 < p) : 0 < burkholderα p := by
  have h2 := MathlibExt.Analysis.BeurlingAhlfors.two_le_pstar hp
  have hb : 0 < 1 - 1 / MathlibExt.Analysis.BeurlingAhlfors.pstar p := by
    have : 1 / MathlibExt.Analysis.BeurlingAhlfors.pstar p < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  unfold burkholderα
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos hb _)

/-- **Burkholder's majorization on `ℂ × ℂ`**, `p ≥ 2`:
`|y|^p - (p-1)^p |x|^p ≤ α_p Φ(|x|, |y|)`. -/
lemma rpow_sub_le_radU {p : ℝ} (hp : 2 ≤ p) (x y : ℂ) :
    ‖y‖ ^ p - (p - 1) ^ p * ‖x‖ ^ p ≤ burkholderα p * radU p x y := by
  have := burkholderMajorizes (by linarith : 1 < p) ‖x‖ ‖y‖
  unfold burkholderU at this
  rw [abs_norm, abs_norm, burkholderβ_of_two_le hp] at this
  unfold radU bjΦ
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The start `(x₀, 0)` has `Φ(|x₀|, 0) = -(p-1)|x₀|^p ≤ 0`. -/
lemma radU_zero_right_nonpos {p : ℝ} (hp : 1 ≤ p) (x : ℂ) : radU p x 0 ≤ 0 := by
  unfold radU bjΦ
  rw [norm_zero, zero_sub, add_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x])
    (Real.rpow_nonneg (norm_nonneg x) _)

/-- **The discrete Bañuelos–Janakiraman `p`-th moment bound, stopped.** For `p ≥ 2`, `T`, and
`ε > 0` there is `δ > 0` such that every conformal scheme started at `(x₀, 0)` with
`|x₀| ≤ R`, with amplitudes `|α| + |β| + |γ| ≤ R`, `|κ||α| ≤ R` and transform constant in the
sharp range `p|κ|² ≤ 2(p-1)` while alive, run with step `|h| ≤ δ` for `N = T/h²` steps and
stopped at the exit of the ball of radius `R`, satisfies
`E|Y_stop|^p ≤ (p-1)^p E|X_stop|^p + ε`. -/
theorem pathAvg_rpow_stopped_le {p : ℝ} (hp : 2 ≤ p) {R : ℝ} (hR : 0 ≤ R) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : ConfScheme) (x₀ : ℂ) (h : ℝ), |h| ≤ δ → ‖x₀‖ ≤ R →
      (∀ σ, (S.stopped h R (x₀, 0) σ).2 = true →
        ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ R ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ R ∧
          p * ‖S.κ σ‖ ^ 2 ≤ 2 * (p - 1)) → ∀ N : ℕ, N * h ^ 2 = T →
        pathAvg N (fun σ => ‖(S.stopped h R (x₀, 0) σ).1.2‖ ^ p) ≤
          (p - 1) ^ p * pathAvg N (fun σ => ‖(S.stopped h R (x₀, 0) σ).1.1‖ ^ p) + ε := by
  set c := burkholderα p with hc
  have hc0 : 0 < c := burkholderα_pos' (by linarith)
  have hT2 : 0 < |T| + 2 := by positivity
  set ε' := ε / (c * (|T| + 2)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, H⟩ := pathAvg_stopped_radU_le hp hR hε'0
  refine ⟨δ, hδ, fun S x₀ h hh hx₀ hA N hT => ?_⟩
  have hz₀ : InBall R (x₀, 0) := ⟨hx₀, by simpa using hR⟩
  have key := H S (x₀, 0) h hh hz₀ hA N T hT
  have hT0 : 0 ≤ T := by rw [← hT]; positivity
  have hstart := radU_zero_right_nonpos (by linarith : (1 : ℝ) ≤ p) x₀
  set F : List (Fin 4) → ℝ := fun σ => ‖(S.stopped h R (x₀, 0) σ).1.2‖ ^ p with hF
  set G : List (Fin 4) → ℝ := fun σ => ‖(S.stopped h R (x₀, 0) σ).1.1‖ ^ p with hG
  set V : List (Fin 4) → ℝ :=
    fun σ => radU p (S.stopped h R (x₀, 0) σ).1.1 (S.stopped h R (x₀, 0) σ).1.2 with hV
  have maj : pathAvg N (fun σ => F σ + (-(p - 1) ^ p) * G σ) ≤
      pathAvg N (fun σ => c * V σ) := pathAvg_mono N fun σ _ => by
    have := rpow_sub_le_radU hp (S.stopped h R (x₀, 0) σ).1.1 (S.stopped h R (x₀, 0) σ).1.2
    simp only [hF, hG, hV, hc]
    linarith
  rw [pathAvg_add N F (fun σ => (-(p - 1) ^ p) * G σ), pathAvg_mul_const N G,
    pathAvg_mul_const N V] at maj
  have hbound : c * pathAvg N V ≤ ε := by
    have hV' : pathAvg N V ≤ ε' * (T + 2) := by
      have : radU p (x₀, (0 : ℂ)).1 (x₀, (0 : ℂ)).2 ≤ 0 := hstart
      linarith
    have heq : c * (ε' * (T + 2)) = ε := by
      rw [hε', abs_of_nonneg hT0]
      field_simp
    calc c * pathAvg N V ≤ c * (ε' * (T + 2)) := mul_le_mul_of_nonneg_left hV' hc0.le
      _ = ε := heq
  linarith

end MathlibExt.Probability.Martingale.BurkholderConformal
