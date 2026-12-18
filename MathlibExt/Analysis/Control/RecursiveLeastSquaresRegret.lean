/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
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
# Almost-sure regret of recursive least squares

We prove the one-sensor logarithmic regret bound of Xie, Zhang and Guo,
*Convergence of a distributed least squares* (accepted version, 2020),
Theorem 3.2. The weighted prediction errors appear with a negative sign in
one step of the quadratic error potential. We bound the two noise sums by
martingale convergence after predictable normalization. The deterministic
log-determinant bound controls the accumulated gains, and bounded leverage
converts the weighted prediction loss into unweighted regret.
-/

@[expose] public section

open Matrix MeasureTheory Filter
open scoped Topology ProbabilityTheory
namespace MathlibExt.Analysis.Control.RecursiveLeastSquares
/-- Abel summation against the clock `1 + ∑_{j < n} b j` of a nonnegative sequence `b`: if the
sums of `x k / clock b (k + 1)` converge, then for every `ε > 0` there is `K` with
`|∑_{k ≤ t} x k| ≤ K + ε * clock b (t + 1)` for all large `t`. -/
private theorem eventually_abs_sum_le_clock {b x : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) {L : ℝ}
    (h : Tendsto (fun n => ∑ k ∈ Finset.range n, x k / clock b (k + 1)) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ t in atTop, |∑ k ∈ Finset.range (t + 1), x k| ≤ K + ε * clock b (t + 1) := by
  obtain ⟨K, hK⟩ := eventually_abs_sum_le_of_tendsto (f := fun t => clock b (t + 1))
    (fun i j hij => clock_mono hb (Nat.succ_le_succ hij))
    (fun k => zero_le_one.trans (clock_one_le hb _)) h hε
  refine ⟨K, hK.mono fun t ht => ?_⟩
  simpa only [mul_div_cancel₀ _ (zero_lt_one.trans_le (clock_one_le hb _)).ne'] using ht

set_option maxHeartbeats 1200000 in
-- The proof combines elaboration of the stochastic estimates with the matrix energy identity.
/-- **Logarithmic regret of the least-squares adaptive predictor** (Xie, Zhang and Guo, IEEE Trans.
Automat. Control, DOI 10.1109/TAC.2020.3047989, Theorem 3.2 with one sensor). For adapted
regressors and martingale-difference noise in the model `y_{k+1} = φ_kᵀ θ + w_{k+1}`, the
squared gap between the oracle signal `φ_kᵀ θ` and the adaptive predictor `φ_kᵀ θ_k` is
`R_k = (φ_kᵀ (θ_k - θ))²`. The oracle signal is the conditional mean when `y_{k+1}` is integrable.
Assume each `|w_{k+1}|^β` is integrable for some `β > 2` and their conditional expectations have
an almost surely finite uniform bound, which may depend on the sample path. If the leverage
`φ_tᵀ P_t φ_t` is almost surely bounded in `t`, then almost surely, on the event
`∑_{k ≤ t} |φ_k|² → ∞`, there is `C` with `∑_{k ≤ t} R_k ≤ C log(1 + ∑_{k ≤ t} |φ_k|²)` for
all large `t`. No lower bound on the directional excitation is assumed. The divergent-energy
restriction makes the displayed logarithm asymptotically equivalent to the source's `log r_t`. -/
theorem rls_regret_sum_le_log {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {d : ℕ}
    (θ : Fin d → ℝ) (φ : ℕ → Ω → Fin d → ℝ) (w y : ℕ → Ω → ℝ)
    (hφ : Adapted ℱ φ) (hw : Adapted ℱ w) {β : ℝ} (hβ : 2 < β)
    (hint : ∀ k, Integrable (fun ω => |w (k + 1) ω| ^ β) μ)
    (hmart : ∀ k, μ[w (k + 1) | ℱ k] =ᵐ[μ] 0)
    (hmom : ∃ C : Ω → ℝ, ∀ k, μ[fun ω => |w (k + 1) ω| ^ β | ℱ k] ≤ᵐ[μ] C)
    (hy : ∀ k ω, y (k + 1) ω = φ k ω ⬝ᵥ θ + w (k + 1) ω)
    (θ₀ : Fin d → ℝ) {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef)
    (hbdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ t,
      φ t ω ⬝ᵥ ((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ t).2 *ᵥ φ t ω) ≤ B) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t => ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) atTop atTop →
      ∃ C : ℝ, ∀ᶠ t in atTop,
        ∑ k ∈ Finset.range (t + 1),
            (φ k ω ⬝ᵥ ((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ k).1 - θ)) ^ 2 ≤
          C * Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) := by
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
    change 0 ≤ φ k ω ⬝ᵥ ((state k ω).2 *ᵥ φ k ω)
    rw [hP]
    simpa only [star_trivial] using (hR k ω).inv.posSemidef.dotProduct_mulVec_nonneg (φ k ω)
  have hden k ω : 0 < 1 + q k ω := by have := hq₀ k ω; positivity
  have hV k ω : 0 ≤ V k ω := by
    simpa only [V, star_trivial] using (hR k ω).posSemidef.dotProduct_mulVec_nonneg (err k ω)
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
    apply (hw_dom k).mono'
      ((Real.continuous_rpow_const hs).measurable.comp
        (by simpa only [Real.norm_eq_abs] using hwk.norm)).aestronglyMeasurable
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
  filter_upwards [hbdd, hcross, hnoise, ae_all_iff.mpr hmart, hz_bound] with ω
    ⟨B, hB⟩ ⟨Lc, hLc⟩ ⟨Lg, hLg⟩ hzero hZbound
  intro henergy
  have hLc' : Tendsto (fun n => ∑ k ∈ Finset.range n,
      c k ω * W k ω / clock (a · ω) (k+1)) atTop (𝓝 Lc) := by
    simpa only [W, hzero, Pi.zero_apply, sub_zero] using hLc
  obtain ⟨Kc, hKc⟩ := eventually_abs_sum_le_clock (ha₀ · ω) hLc' (by norm_num : 0 < (1/4 : ℝ))
  obtain ⟨Kg, hKg⟩ := eventually_abs_sum_le_clock (hg₀ · ω) hLg (by norm_num : 0 < (1 : ℝ))
  let L t := Real.log (1 + ∑ k ∈ Finset.range (t+1), φ k ω ⬝ᵥ φ k ω)
  have hL : Tendsto L atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [henergy.eventually_ge_atTop (b - 1)] with t ht
    have ht' : b ≤ 1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω := by
      linarith only [ht]
    exact ht'
  have hB₀ : 0 ≤ B := (hq₀ 0 ω).trans (hB 0)
  let A t := ∑ k ∈ Finset.range (t+1), a k ω
  let G t := ∑ k ∈ Finset.range (t+1), g k ω
  let M := max 0 (2 + C ω)
  let K := V 0 ω + 2 * Kc + 1/2 + Kg + 1
  let D' := D - Real.log P₀⁻¹.det
  refine ⟨2 * (1+B) * (max 0 (K + M * D') + M * d), ?_⟩
  filter_upwards [hKc, hKg, hL.eventually_ge_atTop 1] with t hct hgt ht
  simp only [clock] at hct
  simp only [clock, one_mul] at hgt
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
  have hA : A t ≤ 2 * (K + M * G t) := by
    have hc' := (le_abs_self _).trans hct
    dsimp only [A, K] at ⊢
    linarith only [hc', hsum, hnoise', hV (t+1) ω]
  have hG : G t ≤ D' + d * L t := by
    have hgd := sum_rls_gain_le_log_det hP₀ (φ · ω) (y · ω) θ₀ (t+1)
    have hd := hD (φ · ω) (t+1)
    change G t ≤ Real.log (R (t+1) ω).det - Real.log P₀⁻¹.det at hgd
    change Real.log (R (t+1) ω).det ≤ D + d * L t at hd
    dsimp only [D']
    linarith
  change (∑ k ∈ Finset.range (t+1), u k ω ^ 2) ≤ _
  calc
    _ ≤ (1+B) * A t := by
      dsimp only [A]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hqa := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 : ℝ)) (hB k)) (ha₀ k ω)
      change (1 + q k ω) * a k ω ≤ (1 + B) * a k ω at hqa
      have hqa' : (1 + q k ω) * a k ω = u k ω ^ 2 := by
        exact mul_div_cancel₀ _ (hden k ω).ne'
      rwa [hqa'] at hqa
    _ ≤ (1+B) * (2 * (K + M * G t)) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ (1+B) * (2 * (K + M * (D' + d * L t))) := by gcongr
    _ ≤ _ := by
      have hmax : 0 ≤ max 0 (K + M * D') := le_max_left _ _
      have hh : K + M * D' ≤ max 0 (K + M * D') * L t :=
        (le_max_right _ _).trans (le_mul_of_one_le_right hmax ht)
      change _ ≤ _ * L t
      calc
        _ = (2 * (1+B)) * (K + M * D' + M * d * L t) := by ring
        _ ≤ (2 * (1+B)) * (max 0 (K + M * D') * L t + M * d * L t) := by gcongr
        _ = _ := by ring
end MathlibExt.Analysis.Control.RecursiveLeastSquares
