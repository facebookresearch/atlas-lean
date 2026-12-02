/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# The derivatives of the Gamma function as integrals

For `Re s > 0` and every `k`, `Γ^{(k)}(s) = ∫_0^∞ t^{s-1} (log t)^k e^{-t} dt`
(`Complex.iteratedDeriv_Gamma`); Mathlib's `Complex.hasDerivAt_Gamma_of_re_pos` is the case `k = 1`.

## Proof

`Γ` is the Mellin transform of `e^{-t}` on `Re s > 0`, and by Mathlib's
`mellin_hasDerivAt_of_isBigO_rpow` the derivative of the Mellin transform of
`f_k(t) = (log t)^k e^{-t}` is the Mellin transform of `log t · f_k(t) = f_{k+1}(t)`; `f_k` is
`O(t^{-a})` at `∞` for every `a` and `O(t^{-b})` at `0⁺` for every `b > 0`.
-/

@[expose] public section

namespace Complex

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace GammaIteratedDeriv

-- `f_k(t) = (log t)^k e^{-t}`.
private noncomputable def f (k : ℕ) (t : ℝ) : ℂ := ((Real.log t ^ k * Real.exp (-t) : ℝ) : ℂ)

-- `‖f_k(t)‖ = ‖(log t)^k e^{-t}‖`.
private theorem f_isBigO (k : ℕ) (l : Filter ℝ) :
    f k =O[l] fun t => Real.log t ^ k * Real.exp (-t) :=
  isBigO_of_le _ fun t => by rw [f, norm_real]

private theorem locallyIntegrableOn_f (k : ℕ) : LocallyIntegrableOn (f k) (Ioi 0) := by
  refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
  intro t ht
  refine (continuous_ofReal.continuousAt.comp ?_).continuousWithinAt
  exact (((Real.continuousAt_log (ne_of_gt ht)).pow k).mul
    (Real.continuous_exp.comp continuous_neg).continuousAt)

-- `f_k = O(t^{-a})` at `∞`.
private theorem isBigO_atTop (k : ℕ) (a : ℝ) : f k =O[atTop] fun t => t ^ (-a) := by
  have h1 : (fun t : ℝ => Real.log t ^ k) =O[atTop] fun t => t ^ (1 : ℝ) := by
    refine (Real.isLittleO_pow_log_id_atTop.isBigO).congr_right fun t => ?_
    simp
  have h2 : (fun t : ℝ => Real.exp (-t)) =O[atTop] fun t => t ^ (-a - 1) :=
    (isLittleO_exp_neg_mul_rpow_atTop one_pos (-a - 1)).isBigO.congr_left fun t => by simp
  refine (f_isBigO k _).trans ((h1.mul h2).trans (IsBigO.of_bound 1 ?_))
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← Real.rpow_add ht, one_mul]
  ring_nf
  exact le_rfl

-- `f_k = O(t^{-b})` at `0⁺` for `b > 0`.
private theorem isBigO_zero (k : ℕ) {b : ℝ} (hb : 0 < b) :
    f k =O[𝓝[>] 0] fun t => t ^ (-b) := by
  have hexp : (fun t : ℝ => Real.exp (-t)) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
    (((Real.continuous_exp.comp continuous_neg).tendsto 0).mono_left
      nhdsWithin_le_nhds).isBigO_one ℝ
  have hlog : (fun t : ℝ => Real.log t ^ k) =O[𝓝[>] 0] fun t => t ^ (-b) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero]
      exact ((isLittleO_one_left_iff ℝ).2 ((tendsto_rpow_neg_nhdsGT_zero
        (neg_neg_of_pos hb)).congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]))).isBigO
    · have h := (isLittleO_log_rpow_nhdsGT_zero (r := -b / k)
        (div_neg_of_neg_of_pos (neg_neg_of_pos hb) (by exact_mod_cast hk))).pow hk
      refine h.isBigO.congr' (Eventually.of_forall fun t => rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← Real.rpow_mul_natCast (le_of_lt ht), div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
  exact (f_isBigO k _).trans ((hlog.mul hexp).congr_right fun t => mul_one _)

-- `log t · f_k(t) = f_{k+1}(t)`.
private theorem log_smul_f (k : ℕ) : (fun t : ℝ => Real.log t • f k t) = f (k + 1) := by
  funext t
  simp only [f, real_smul]
  push_cast
  ring

-- `Γ^{(k)} = M[f_k]` on `Re s > 0`.
private theorem iteratedDeriv_eq_mellin (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv k Gamma s = mellin (f k) s := by
  induction k generalizing s with
  | zero =>
    rw [iteratedDeriv_zero, Gamma_eq_integral hs, GammaIntegral_eq_mellin]
    congr 1
    funext t
    simp [f]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k Gamma =ᶠ[𝓝 s] mellin (f k) := by
      filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    have h := (mellin_hasDerivAt_of_isBigO_rpow (locallyIntegrableOn_f k)
      (isBigO_atTop k (s.re + 1)) (by linarith) (isBigO_zero k (half_pos hs))
      (by linarith)).2
    rw [h.deriv, log_smul_f]

end GammaIteratedDeriv

open GammaIteratedDeriv

/-- **The derivatives of `Γ` as integrals.** For every natural number `k` and every complex `s`
with `Re s > 0`,
$$\Gamma^{(k)}(s) = \int_0^\infty t^{s-1} (\log t)^k e^{-t}\,dt.$$
For `k = 1` this is Mathlib's `Complex.hasDerivAt_Gamma_of_re_pos`. -/
theorem iteratedDeriv_Gamma (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv k Gamma s =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((Real.log t ^ k * Real.exp (-t) : ℝ) : ℂ) := by
  rw [iteratedDeriv_eq_mellin k hs, mellin]
  rfl

/-- **Integrability of the logarithmic moments.** For every natural number `k`,
`t ↦ (log t)^k e^{-t}` is integrable on `(0, ∞)`. -/
theorem integrableOn_log_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.log t ^ k * Real.exp (-t)) (Ioi 0) := by
  have h := mellinConvergent_of_isBigO_rpow (s := 1) (locallyIntegrableOn_f k)
    (isBigO_atTop k 2) (by norm_num) (isBigO_zero k (b := 1 / 2) (by norm_num)) (by norm_num)
  have hn : IntegrableOn (fun t : ℝ => ‖Real.log t ^ k * Real.exp (-t)‖) (Ioi 0) := by
    have h' : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ ((1 : ℂ) - 1) • f k t‖) (Ioi 0) := h.norm
    refine h'.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [sub_self, cpow_zero, one_smul, f, norm_real]
  exact (integrable_norm_iff (by fun_prop : Measurable fun t : ℝ =>
    Real.log t ^ k * Real.exp (-t)).aestronglyMeasurable).1 hn

/-- **The derivatives of `Γ` at `1`.** For every natural number `k`,
$$\Gamma^{(k)}(1) = \int_0^\infty (\log t)^k e^{-t}\,dt.$$ -/
theorem iteratedDeriv_Gamma_one (k : ℕ) :
    iteratedDeriv k Gamma 1 = ((∫ t in Ioi (0 : ℝ), Real.log t ^ k * Real.exp (-t) : ℝ) : ℂ) := by
  rw [iteratedDeriv_Gamma k (by norm_num), ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [sub_self, cpow_zero, one_mul]


end Complex
