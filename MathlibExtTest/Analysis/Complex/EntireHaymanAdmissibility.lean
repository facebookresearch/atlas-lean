/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.EntireHaymanAdmissibility
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Tests for entire Hayman admissibility -/

namespace MathlibExtTest.EntireHaymanAdmissibility

open Filter MetaMathlibExt Topology

-- Even a positive constant fails the capture condition.
example (c : ℂ) : ¬ IsEntireHaymanAdmissible (fun _ => c) := by
  rintro ⟨_, R₀, δ, _, _, hA, _, _, _⟩
  have h : ∀ᶠ r in atTop, (1 : ℝ) ≤ haymanAuxiliaryA (fun _ => c) r :=
    (tendsto_atTop.1 hA) 1
  obtain ⟨r, hr⟩ := h.exists
  norm_num [haymanAuxiliaryA] at hr

private theorem auxA_exp : haymanAuxiliaryA Complex.exp = id := by
  funext r
  unfold haymanAuxiliaryA
  rw [Complex.deriv_exp]
  field_simp [Complex.exp_ne_zero]
  simp

private theorem auxB_exp : haymanAuxiliaryB Complex.exp = id := by
  funext r
  simp [haymanAuxiliaryB, auxA_exp]

/-- For `G = exp`, the locality quotient is `exp w` for a Taylor remainder `w`. -/
private theorem locality_quotient (r θ : ℝ) :
    Complex.exp ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
        (Complex.exp (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ) -
          ((θ ^ 2 * r / 2 : ℝ) : ℂ))) =
      Complex.exp ((r : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) -
        ∑ m ∈ Finset.range 3, (Complex.I * (θ : ℂ)) ^ m / (m.factorial : ℂ))) := by
  rw [← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The source's exponential example satisfies capture, locality and decay
(Flajolet–Sedgewick, p. 565). -/
public theorem exp_isEntireHaymanAdmissible : IsEntireHaymanAdmissible Complex.exp := by
  refine ⟨fun _ => analyticAt_cexp, 1, fun r => r ^ (-(2 / 5 : ℝ)), one_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : r ^ (-(2 / 5 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hr (by norm_num)
    refine ⟨?_, Complex.exp_ofReal_im r, Real.rpow_pos_of_pos (by linarith) _, ?_⟩
    · rw [Complex.exp_ofReal_re]; exact Real.exp_pos r
    · linarith [Real.two_le_pi]
  · rw [auxA_exp]; exact tendsto_id
  · rw [auxB_exp]; exact tendsto_id
  · -- Locality, with `‖w‖ ≤ (2/9) r^(-1/5)` and `‖exp w - 1‖ ≤ 2 ‖w‖`.
    intro ε hε
    have ht : Tendsto (fun r : ℝ => r ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hev : ∀ᶠ r : ℝ in atTop, r ^ (-(1 / 5 : ℝ)) < min 1 (ε / 2) :=
      ht.eventually (gt_mem_nhds (lt_min one_pos (half_pos hε)))
    filter_upwards [hev, eventually_ge_atTop 1] with r hr hr1 θ hθ
    rw [auxA_exp, auxB_exp]
    simp only [id]
    rw [locality_quotient]
    have hr0 : 0 < r := by linarith
    set x : ℂ := Complex.I * (θ : ℂ) with hx
    have hxn : ‖x‖ = |θ| := by simp [hx]
    have hδ1 : r ^ (-(2 / 5 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
    have hθ1 : |θ| ≤ 1 := hθ.trans hδ1
    have hbound := Complex.exp_bound (x := x) (by rw [hxn]; exact hθ1) (n := 3) (by norm_num)
    have hpow : r * (r ^ (-(2 / 5 : ℝ))) ^ 3 = r ^ (-(1 / 5 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hr0.le, ← Real.rpow_one_add' hr0.le (by norm_num)]
      norm_num
    set w : ℂ := (r : ℂ) * (Complex.exp x - ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ))
    have hw : ‖w‖ ≤ 2 / 9 * r ^ (-(1 / 5 : ℝ)) := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      calc r * ‖Complex.exp x - ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ)‖
          ≤ r * (‖x‖ ^ 3 * ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * 3)⁻¹)) := by
            gcongr
            exact_mod_cast hbound
        _ = 2 / 9 * (r * |θ| ^ 3) := by rw [hxn]; norm_num [Nat.factorial]; ring
        _ ≤ 2 / 9 * (r * (r ^ (-(2 / 5 : ℝ))) ^ 3) := by gcongr
        _ = 2 / 9 * r ^ (-(1 / 5 : ℝ)) := by rw [hpow]
    have hrm := lt_min_iff.1 hr
    have hw1 : ‖w‖ ≤ 1 := by
      have : 2 / 9 * r ^ (-(1 / 5 : ℝ)) ≤ 1 := by nlinarith [hrm.1]
      exact hw.trans this
    change ‖Complex.exp w - 1‖ < ε
    calc ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw1
      _ ≤ 2 * (2 / 9 * r ^ (-(1 / 5 : ℝ))) := by gcongr
      _ < ε := by nlinarith [hrm.2, Real.rpow_pos_of_pos hr0 (-(1 / 5 : ℝ))]
  · -- Decay, with `cos θ ≤ 1 - (2/π²) θ²` and `θ² ≥ r^(-4/5)`.
    intro ε hε
    set c : ℝ := 2 / Real.pi ^ 2
    have hcpos : 0 < c := by positivity
    have hlim : Tendsto (fun r : ℝ => (r ^ (1 / 5 : ℝ)) ^ (5 / 2 : ℝ) *
        Real.exp (-c * r ^ (1 / 5 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 2) c hcpos).comp
        (tendsto_rpow_atTop (by norm_num))
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with r hr hr1
    rw [auxB_exp]
    simp only [id]
    have hr0 : 0 < r := by linarith
    refine ⟨hr0, fun θ hθ hθπ => ?_⟩
    have hsq : (r ^ (1 / 5 : ℝ)) ^ (5 / 2 : ℝ) = Real.sqrt r := by
      rw [← Real.rpow_mul hr0.le, Real.sqrt_eq_rpow]; norm_num
    have hnorm : ‖Complex.exp ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ =
        Real.exp (r * Real.cos θ) := by
      rw [Complex.norm_exp, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos θ ≤ 1 - c * θ ^ 2 := Real.cos_le_one_sub_mul_cos_sq hθπ.le
    have hδsq : (r ^ (-(2 / 5 : ℝ))) ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hθ 2
    have hpow : r * (r ^ (-(2 / 5 : ℝ))) ^ 2 = r ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_mul_natCast hr0.le, ← Real.rpow_one_add' hr0.le (by norm_num)]
      norm_num
    have hexp : r * Real.cos θ - r ≤ -c * r ^ (1 / 5 : ℝ) := by
      have h1 : r * Real.cos θ ≤ r * (1 - c * θ ^ 2) := mul_le_mul_of_nonneg_left hcos hr0.le
      have h2 : c * (r * (r ^ (-(2 / 5 : ℝ))) ^ 2) ≤ c * (r * θ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδsq hr0.le) hcpos.le
      rw [hpow] at h2
      nlinarith
    rw [hnorm, Complex.exp_ofReal_re]
    calc Real.sqrt r * Real.exp (r * Real.cos θ) / Real.exp r
        = Real.sqrt r * Real.exp (r * Real.cos θ - r) := by
          rw [Real.exp_sub]; ring
      _ ≤ Real.sqrt r * Real.exp (-c * r ^ (1 / 5 : ℝ)) := by gcongr
      _ = (r ^ (1 / 5 : ℝ)) ^ (5 / 2 : ℝ) * Real.exp (-c * r ^ (1 / 5 : ℝ)) := by rw [hsq]
      _ < ε := hr

end MathlibExtTest.EntireHaymanAdmissibility
