/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The one-step energy and log-determinant bounds, predictable martingale normalization, and
measurability and noise-moment arguments are adapted from Ahmad Rammal's
`MathlibExt/Analysis/Control/RecursiveLeastSquaresRegret.lean` at commit
`e8b0157bd888873d70c0e2a60e547ecf28bd0fb2` (https://github.com/facebookresearch/atlas-lean/pull/6727).
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
Licensed under the license in this repository's LICENSE file.
-/

module

public import MathlibExt.Analysis.Control.RecursiveLeastSquares
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Convergence
import MathlibExt.Analysis.Control.RecursiveLeastSquaresEstimates
import MathlibExt.MeasureTheory.Function.ConditionalExpectation.BestPredictor
import MathlibExt.Probability.MartingaleOrthogonality

/-!
# Shared stochastic energy estimate for recursive least squares

This is the single-sensor case of Theorem 3.1 of Xie, Zhang and Guo, *Convergence of a Distributed
Least Squares*, in the combined form of their Lemma 4.4, whose extra term vanishes for one sensor;
their Theorems 3.2 and 3.3 are derived from it. The information-weighted error drops by the weighted
prediction error at each step, up to a martingale cross term and a squared-noise term. Predictable
normalization lets half the weighted prediction error absorb the cross term; the log-determinant
bound controls the accumulated gains in the squared-noise term. Neither bounded leverage nor
unbounded cumulative regressor energy is needed.
-/

@[expose] public section

open Matrix MeasureTheory Filter
open scoped Topology ProbabilityTheory
namespace MathlibExt.Analysis.Control.RecursiveLeastSquares
/-- Abel summation against the clock of nonnegative increments `a`: if the sums of
`x k / clock a (k + 1)` converge, then for every `ε > 0` there is a constant `K` such that
eventually `|∑_{k ≤ t} x k| ≤ K + ε * (1 + ∑_{k ≤ t} a k)`. -/
private theorem eventually_abs_sum_le_clock {a x : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {L : ℝ} (h : Tendsto (fun n => ∑ k ∈ Finset.range n, x k / clock a (k + 1)) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ᶠ t in atTop,
      |∑ k ∈ Finset.range (t + 1), x k| ≤ K + ε * (1 + ∑ k ∈ Finset.range (t + 1), a k) := by
  obtain ⟨K, hK⟩ := eventually_abs_sum_le_of_tendsto (f := fun k => clock a (k + 1))
    (fun i j hij => clock_mono ha (Nat.succ_le_succ hij))
    (fun k => zero_le_one.trans (clock_one_le ha _)) h hε
  refine ⟨K, hK.mono fun t ht => ?_⟩
  have hcancel k : clock a (k + 1) * (x k / clock a (k + 1)) = x k :=
    mul_div_cancel₀ (x k) (zero_lt_one.trans_le (clock_one_le ha _)).ne'
  simp only [hcancel] at ht
  simpa only [clock] using ht

set_option maxHeartbeats 1200000 in
-- The proof combines the stochastic estimates with the matrix energy identity.
/-- **Joint stochastic energy and prediction-error bound for recursive least squares**

On a probability space with filtration $(\mathcal F_k)$, let the regressor $\varphi_k$ and the
noise $w_k$ be $\mathcal F_k$-measurable, and let $y_{k+1} = \varphi_k^\top \theta + w_{k+1}$
for fixed $\theta \in \mathbb R^d$. Assume $\mathbb E[w_{k+1} \mid \mathcal F_k] = 0$ and, for
some $\beta > 2$, assume $\mathbb E|w_{k+1}|^\beta < \infty$ for each $k$ and
$\sup_k \mathbb E[|w_{k+1}|^\beta \mid \mathcal F_k] < \infty$ almost surely.

Start recursive least squares at $(\theta_0,P_0)$ with $P_0$ positive definite, and write
$(\theta_k,P_k)$ for the state after $k$ updates. Set $e_k = \theta_k - \theta$,
$q_k = \varphi_k^\top P_k \varphi_k$, and $V_k = e_k^\top P_k^{-1} e_k$, where
$P_k^{-1} = P_0^{-1} + \sum_{j<k} \varphi_j \varphi_j^\top$ is the information matrix.
Almost surely there are finite nonnegative constants $C_0,C_1$ (depending on the path) such that
for all sufficiently large $t$,

$$
V_{t+1} + \tfrac12 \sum_{k=0}^t \frac{(\varphi_k^\top e_k)^2}{1+q_k}
\le C_0 + C_1 \log\!\left(1+\sum_{k=0}^t \|\varphi_k\|_2^2\right).
$$

This is the single-sensor case of Theorem 3.1 of Xie, Zhang and Guo, *Convergence of a
Distributed Least Squares*,
[doi:10.1109/TAC.2020.3047989](https://doi.org/10.1109/TAC.2020.3047989), which bounds the
weighted prediction-error sum and the information-weighted error each by $O(\log r_t)$, where
$r_t = \lambda_{\max}(P_0^{-1}) + \sum_{k=0}^t \|\varphi_k\|_2^2$, combined as in their
Lemma 4.4, whose extra term vanishes for one sensor. Unlike the source, this statement also
assumes $\mathbb E|w_{k+1}|^\beta < \infty$, combines the two parts with coefficient $\tfrac12$
on the sum, and writes $O(\log r_t)$ as $C_0 + C_1 \log(1 + \sum_{k=0}^t \|\varphi_k\|_2^2)$.
It requires neither bounded leverage nor divergence of the regressor energy. -/
theorem rls_energy_add_half_sum_le_log {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {d : ℕ}
    (θ : Fin d → ℝ) (φ : ℕ → Ω → Fin d → ℝ) (w y : ℕ → Ω → ℝ)
    (hφ : Adapted ℱ φ) (hw : Adapted ℱ w) {β : ℝ} (hβ : 2 < β)
    (hint : ∀ k, Integrable (fun ω => |w (k + 1) ω| ^ β) μ)
    (hmart : ∀ k, μ[w (k + 1) | ℱ k] =ᵐ[μ] 0)
    (hmom : ∃ C : Ω → ℝ, ∀ k, μ[fun ω => |w (k + 1) ω| ^ β | ℱ k] ≤ᵐ[μ] C)
    (hy : ∀ k ω, y (k + 1) ω = φ k ω ⬝ᵥ θ + w (k + 1) ω)
    (θ₀ : Fin d → ℝ) {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) :
    ∀ᵐ ω ∂μ,
      let state k := rls (φ · ω) (y · ω) θ₀ P₀ k
      let e k := (state k).1 - θ
      ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ t in atTop,
        e (t + 1) ⬝ᵥ (rlsInformation P₀ (φ · ω) (t + 1) *ᵥ e (t + 1)) +
            (1 / 2) * ∑ k ∈ Finset.range (t + 1),
              (φ k ω ⬝ᵥ e k) ^ 2 / (1 + φ k ω ⬝ᵥ ((state k).2 *ᵥ φ k ω)) ≤
          C₀ + C₁ * Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) := by
  let state k ω := rls (φ · ω) (y · ω) θ₀ P₀ k
  let err k ω := (state k ω).1 - θ
  let q k ω := φ k ω ⬝ᵥ ((state k ω).2 *ᵥ φ k ω)
  let u k ω := φ k ω ⬝ᵥ err k ω
  let a k ω := u k ω ^ 2 / (1 + q k ω)
  let c k ω := u k ω / (1 + q k ω)
  let g k ω := q k ω / (1 + q k ω)
  let W k := w (k+1)
  let Z k ω := W k ω ^ 2
  let R k ω := rlsInformation P₀ (φ · ω) k
  let V k ω := err k ω ⬝ᵥ (R k ω *ᵥ err k ω)
  have hR k ω : (R k ω).PosDef := posDef_rlsInformation hP₀ _ _
  have hP k ω : (state k ω).2 = (R k ω)⁻¹ := rls_snd_eq_inv hP₀ _ _ _ _
  have hq₀ k ω : 0 ≤ q k ω := by
    simpa only [q, hP] using dotProduct_inv_mulVec_nonneg (hR k ω) (φ k ω)
  have hden k ω : 0 < 1 + q k ω := by have := hq₀ k ω; positivity
  have ha₀ k ω : 0 ≤ a k ω := div_nonneg (sq_nonneg _) (hden k ω).le
  have hg₀ k ω : 0 ≤ g k ω := div_nonneg (hq₀ k ω) (hden k ω).le
  have hg₁ k ω : g k ω ≤ 1 := (div_le_one (hden k ω)).2 (by linarith)
  have hc₂ k ω : |c k ω| ^ (2 : ℝ) ≤ a k ω := by
    rw [Real.rpow_two, sq_abs]
    change (u k ω / (1 + q k ω)) ^ 2 ≤ u k ω ^ 2 / (1 + q k ω)
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hden k ω)
      (by nlinarith [hq₀ k ω, sq_nonneg (q k ω)])
  have hstate : Adapted ℱ state := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      let : MeasurableSpace Ω := ℱ (k+1)
      have hp : Measurable (φ k) := (hφ k).mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have hs : Measurable (state k) := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have ho : Measurable (y (k+1)) := by
        rw [show y (k+1) = _ from funext (hy k)]
        exact (measurable_dot hp measurable_const).add (hw (k+1))
      exact measurable_rlsStep.comp (hp.prodMk (ho.prodMk hs))
  have hq : Adapted ℱ q := by
    intro k
    let : MeasurableSpace Ω := ℱ k
    have hp : Measurable (φ k) := hφ k
    have hs : Measurable (state k) := hstate k
    exact measurable_dot hp (measurable_mulVec hs.snd hp)
  have hu : Adapted ℱ u := by
    intro k
    let : MeasurableSpace Ω := ℱ k
    have hp : Measurable (φ k) := hφ k
    have hs : Measurable (state k) := hstate k
    exact measurable_dot hp (hs.fst.sub measurable_const)
  have ha : Adapted ℱ a := fun k => (hu k).pow_const 2 |>.div ((hq k).const_add 1)
  have hc : Adapted ℱ c := fun k => (hu k).div ((hq k).const_add 1)
  have hg : Adapted ℱ g := fun k => (hq k).div ((hq k).const_add 1)
  have hZ k : Measurable[ℱ (k+1)] (Z k) := (hw (k+1)).pow_const 2
  have hw_dom k : Integrable (fun ω => 1 + |W k ω| ^ β) μ := (integrable_const _).add (hint k)
  have hlow_int {s : ℝ} (hs : 0 ≤ s) (hsβ : s ≤ β) k : Integrable (fun ω => |W k ω| ^ s) μ := by
    have hwk : Measurable (W k) := (hw (k+1)).mono (ℱ.le _) le_rfl
    apply (hw_dom k).mono' ((continuous_abs.measurable.comp hwk).pow_const s).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖|W k ω| ^ s‖ ≤ 1 + |W k ω| ^ β
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact abs_rpow_le_one_add hs hsβ _
  have hWi k : Integrable (W k) μ := by
    have hm : Measurable (W k) := (hw (k+1)).mono (ℱ.le _) le_rfl
    apply (integrable_norm_iff hm.aestronglyMeasurable).mp
    simpa [Real.norm_eq_abs] using hlow_int (s := 1) (by norm_num) (by linarith) k
  have hZi k : Integrable (Z k) μ := by
    simpa only [Z, Real.rpow_two, sq_abs] using hlow_int (by norm_num : 0 ≤ (2 : ℝ)) hβ.le k
  obtain ⟨C, hC⟩ := hmom
  have hlow_bound {s : ℝ} (hs : 0 ≤ s) (hsβ : s ≤ β) k :
      μ[fun ω => |W k ω| ^ s | ℱ k] ≤ᵐ[μ] fun ω => 1 + C ω := by
    filter_upwards [condExp_mono (hlow_int hs hsβ k) (hw_dom k)
        (ae_of_all _ fun ω => abs_rpow_le_one_add hs hsβ (W k ω)),
      condExp_add (integrable_const (1 : ℝ)) (hint k) (ℱ k), hC k] with ω h1 h2 h3
    rw [condExp_const (ℱ.le k), Pi.add_apply] at h2
    exact h1.trans (h2.trans_le (add_le_add_right h3 1))
  let p : ℝ := min (β / 2) 2
  have hp : 1 < p := lt_min (by linarith) (by norm_num)
  have hp₂ : p ≤ 2 := min_le_right _ _
  have hpβ : 2 * p ≤ β := by have := min_le_left (β / 2) (2 : ℝ); linarith
  have hpow k : (fun ω => |Z k ω| ^ p) = fun ω => |W k ω| ^ (2 * p) := by
    funext ω
    change |W k ω ^ 2| ^ p = |W k ω| ^ (2 * p)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_two,
      ← Real.rpow_mul (abs_nonneg _)]
  have hcross := ae_tendsto_normalized_sum ha hc (fun k => hw (k+1)) (by norm_num : 1 < (2 : ℝ))
    le_rfl hc₂ hWi (hlow_int (by norm_num) hβ.le)
    ⟨fun ω => 1 + C ω, hlow_bound (by norm_num) hβ.le⟩
  have hnoise := ae_tendsto_normalized_sum hg hg hZ hp hp₂
    (fun k ω => by
      simpa only [abs_of_nonneg (hg₀ k ω), Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge' (hg₀ k ω) (hg₁ k ω) zero_le_one hp.le))
    hZi (fun k => by rw [hpow]; exact hlow_int (by positivity) hpβ k)
    ⟨fun ω => 1 + C ω, fun k => by rw [hpow]; exact hlow_bound (by positivity) hpβ k⟩
  have hz_bound : ∀ᵐ ω ∂μ, ∀ k, μ[Z k | ℱ k] ω ≤ 1 + C ω := by
    apply ae_all_iff.mpr
    intro k
    change μ[Z k | ℱ k] ≤ᵐ[μ] (fun ω => 1 + C ω)
    simpa only [Z, Real.rpow_two, sq_abs] using hlow_bound (by norm_num) hβ.le k
  obtain ⟨D, hD⟩ := log_det_rlsInformation_le hP₀
  filter_upwards [hcross, hnoise, ae_all_iff.mpr hmart, hz_bound] with ω
    ⟨Lc, hLc⟩ ⟨Lg, hLg⟩ hzero hZbound
  have hLc' : Tendsto (fun n => ∑ k ∈ Finset.range n,
      c k ω * W k ω / clock (a · ω) (k+1)) atTop (𝓝 Lc) := by
    simpa only [W, hzero, Pi.zero_apply, sub_zero] using hLc
  obtain ⟨Kc, hKc⟩ := eventually_abs_sum_le_clock (ha₀ · ω) hLc' (by norm_num : 0 < (1/4 : ℝ))
  obtain ⟨Kg, hKg⟩ := eventually_abs_sum_le_clock (hg₀ · ω) hLg (by norm_num : 0 < (1 : ℝ))
  let L t := Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω)
  let G t := ∑ k ∈ Finset.range (t + 1), g k ω
  let M := max 0 (2 + C ω)
  let K := V 0 ω + 2 * Kc + 1/2 + Kg + 1
  let D' := D - Real.log P₀⁻¹.det
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨max 0 (K + M * D'), M * d, le_max_left _ _, mul_nonneg hM (Nat.cast_nonneg d), ?_⟩
  filter_upwards [hKc, hKg] with t hct hgt
  change V (t + 1) ω + (1 / 2) * (∑ k ∈ Finset.range (t + 1), a k ω) ≤
    max 0 (K + M * D') + M * d * L t
  have hnoise' : (∑ k ∈ Finset.range (t+1), g k ω * Z k ω) ≤ Kg + 1 + M * G t := by
    have hd := (le_abs_self _).trans hgt
    simp only [mul_sub, Finset.sum_sub_distrib] at hd
    have hE : (∑ k ∈ Finset.range (t+1), g k ω * μ[Z k | ℱ k] ω) ≤ (1 + C ω) * G t := by
      dsimp only [G]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        rw [mul_comm (1 + C ω)]
        exact mul_le_mul_of_nonneg_left (hZbound k) (hg₀ k ω)
    have hMG : (2 + C ω) * G t ≤ M * G t :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun k _ => hg₀ k ω)
    dsimp only [G] at hMG hE ⊢
    linarith
  have hstep k : V (k+1) ω - V k ω = -a k ω + 2 * c k ω * W k ω + g k ω * Z k ω := by
    have hRP : R k ω * (state k ω).2 = 1 := by
      rw [hP, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hR k ω).isUnit)]
    have herr : err (k+1) ω = err k ω + ((W k ω - u k ω) / (1+q k ω)) •
        ((state k ω).2 *ᵥ φ k ω) := by
      simp only [err, state, rls, rlsStep, hy, W, u, q, dotProduct_sub]
      have ht' : φ k ω ⬝ᵥ θ + w (k+1) ω - φ k ω ⬝ᵥ (rls (φ · ω) (y · ω) θ₀ P₀ k).1 =
        w (k+1) ω - (φ k ω ⬝ᵥ (rls (φ · ω) (y · ω) θ₀ P₀ k).1 - φ k ω ⬝ᵥ θ) := by ring
      rw [ht']
      abel
    have he := energy_step (hR k ω) hRP (φ k ω) (err k ω) (W k ω)
    change _ ⬝ᵥ _ = V k ω - a k ω + 2 * c k ω * W k ω + g k ω * Z k ω at he
    rw [← herr, ← rlsInformation_succ] at he
    change V (k+1) ω = _ at he
    linarith
  have hsum := Finset.sum_congr (s₁ := Finset.range (t+1)) rfl (fun k _ => hstep k)
  rw [Finset.sum_range_sub (fun k => V k ω), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at hsum
  have hsumc : (∑ k ∈ Finset.range (t+1), 2 * c k ω * W k ω) =
      2 * ∑ k ∈ Finset.range (t+1), c k ω * W k ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_assoc ..
  rw [hsumc] at hsum
  have hG : G t ≤ D' + d * L t := by
    have hgd := sum_rls_gain_le_log_det hP₀ (φ · ω) (y · ω) θ₀ (t+1)
    have hd := hD (φ · ω) (t+1)
    change G t ≤ Real.log (R (t+1) ω).det - Real.log P₀⁻¹.det at hgd
    change Real.log (R (t+1) ω).det ≤ D + d * L t at hd
    dsimp only [D']
    linarith
  -- Keep the half of the weighted prediction term left after absorbing the cross term.
  have hjoint : V (t + 1) ω + (1 / 2) * (∑ k ∈ Finset.range (t + 1), a k ω) ≤ K + M * G t := by
    have hc' := (le_abs_self _).trans hct
    dsimp only [K]
    linarith only [hc', hsum, hnoise']
  calc
    _ ≤ K + M * G t := hjoint
    _ ≤ K + M * (D' + d * L t) := add_le_add_right (mul_le_mul_of_nonneg_left hG hM) K
    _ = (K + M * D') + M * d * L t := by ring
    _ ≤ _ := add_le_add_left (le_max_right 0 (K + M * D')) (M * d * L t)

end MathlibExt.Analysis.Control.RecursiveLeastSquares
