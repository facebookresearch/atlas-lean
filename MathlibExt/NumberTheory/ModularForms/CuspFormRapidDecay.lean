/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeFunctionalEquation
public import MathlibExt.NumberTheory.ModularForms.CuspFormStripBound
public import MathlibExt.NumberTheory.LSeries.MellinRapidDecay
import Mathlib.Analysis.Complex.Liouville

/-!
# Rapid decay of `Λ(f, s)` in vertical strips for weight-two cusp forms on `Γ₀(N)`

For `N ≥ 1` and `f ∈ S₂(Γ₀(N))`, the completed `L`-function
`Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt` (`CuspForm.completedLFunction`) is entire and agrees with
`N^{s/2} (2π)^{-s} Γ(s) L(f, s)` for `Re s > 2`. This entire function decays rapidly in every
vertical strip: for every `k` and `σ₁ ≤ σ₂`, `|t|^k |Λ(f, σ + it)|` is bounded for
`σ ∈ [σ₁, σ₂]` (`MetaMathlibExt.OesterleFundamentalIdentity.RapidDecayInStrips`).

`Λ(f, ·)` is the Mellin transform of `φ(t) = f(it/√N)`, so the criterion
`MetaMathlibExt.rapidDecayInStrips_mellin_of_iteratedDeriv_le` applies to
`h_σ(u) = e^{-σu} φ(e^{-u})`. This is the restriction to `ℝ` of
`G_σ(w) = e^{-σw} f(i e^{-w}/√N)`, holomorphic on the strip `|Im w| < 1`; Cauchy's estimate on the
disc of radius `1/2` about `u` bounds `h_σ^{(j)}(u)` by `j! 2^j` times the maximum of `|G_σ|` on the
circle, and `CuspForm.exists_norm_comp_I_mul_exp_neg_le` bounds that by `C e^{-|u|}`, uniformly for
`σ` in a compact interval.

* `CuspForm.rapidDecayInStrips_completedLFunction`.
-/

@[expose] public section

set_option autoImplicit false

open Complex Set Filter Metric CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm Topology

namespace CuspForm

open MetaMathlibExt.OesterleFundamentalIdentity

-- For `G` holomorphic on an open set containing `ℝ`, the real derivatives of `u ↦ G u` are the
-- complex derivatives of `G` on `ℝ`.
private lemma iteratedDeriv_comp_ofReal {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hG : DifferentiableOn ℂ G U) (hR : ∀ u : ℝ, (u : ℂ) ∈ U) (j : ℕ) :
    iteratedDeriv j (fun u : ℝ ↦ G u) = fun u : ℝ ↦ iteratedDeriv j G u := by
  have hd : ∀ (m : ℕ) (u : ℝ), HasDerivAt (fun y : ℝ ↦ iteratedDeriv m G y)
      (iteratedDeriv (m + 1) G u) u := by
    intro m u
    have han : AnalyticAt ℂ G u := hG.analyticAt (hU.mem_nhds (hR u))
    have hdiff : DifferentiableAt ℂ (iteratedDeriv m G) u := by
      rw [iteratedDeriv_eq_iterate]
      exact (han.iterated_deriv m).differentiableAt
    rw [iteratedDeriv_succ]
    exact hdiff.hasDerivAt.comp_ofReal
  induction j with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    exact (hd m u).deriv

-- `G_σ(w) = e^{-σw} f(i e^{-w}/√N)`.
private noncomputable def stripFun (N : ℕ) (f : CuspForm (Gamma0 N) 2) (σ : ℝ) (w : ℂ) : ℂ :=
  cexp (-(σ : ℂ) * w) * f (ofComplex (I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-w)))

variable (N : ℕ) [NeZero N]

-- `G_σ` is holomorphic on the strip `|Im w| < 1`.
private lemma differentiableOn_stripFun (f : CuspForm (Gamma0 N) 2) (σ : ℝ) :
    DifferentiableOn ℂ (stripFun N f σ) {w : ℂ | |w.im| < 1} := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha : 0 < (√(N : ℝ))⁻¹ := by positivity
  have hf := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)
  have hmaps : MapsTo (fun w : ℂ ↦ I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-w))
      {w : ℂ | |w.im| < 1} {z : ℂ | 0 < z.im} := by
    intro w hw
    have hw' : |w.im| < 1 := hw
    have hcos : 0 < Real.cos w.im := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [abs_lt.mp hw', Real.two_le_pi], by linarith [abs_lt.mp hw', Real.two_le_pi]⟩
    have him : (I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-w)).im =
        (√(N : ℝ))⁻¹ * (Real.exp (-w.re) * Real.cos w.im) := by
      rw [show I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-w) =
          (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * (I * cexp (-w)) by ring, Complex.im_ofReal_mul,
        Complex.I_mul_im, Complex.exp_re, neg_re, neg_im, Real.cos_neg]
    change 0 < (I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-w)).im
    rw [him]
    positivity
  refine DifferentiableOn.mul (by fun_prop) ?_
  exact hf.comp (by fun_prop) hmaps

-- On the real line, `G_σ(u) = e^{-σu} φ(e^{-u})` with `φ` the first function of the Fricke pair.
private lemma stripFun_ofReal (f : CuspForm (Gamma0 N) 2) (σ u : ℝ) :
    stripFun N f σ u = Real.exp (-σ * u) • (frickeFEPair N f).f (Real.exp (-u)) := by
  have harg : I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-(u : ℂ)) =
      I * (((√(N : ℝ))⁻¹ * Real.exp (-u) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  have hexp : ((Real.exp (-σ * u) : ℝ) : ℂ) = cexp (-(σ : ℂ) * u) := by
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  simp only [stripFun, frickeFEPair, Complex.real_smul]
  rw [harg, hexp]

-- `e^{-|u|} ≤ 2 (1 + u²)⁻¹`.
private lemma exp_neg_abs_le (u : ℝ) : Real.exp (-|u|) ≤ 2 * (1 + u ^ 2)⁻¹ := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg u)
  rw [sq_abs] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  nlinarith [abs_nonneg u]

-- **Cauchy's estimate on the strip**: the `j`-th derivative of `G_σ` at real `u` is at most
-- `C (1 + u²)⁻¹`, uniformly for `σ ∈ [σ₁, σ₂]`.
private lemma exists_norm_iteratedDeriv_stripFun_le (f : CuspForm (Gamma0 N) 2) (j : ℕ)
    (σ₁ σ₂ : ℝ) : ∃ C : ℝ, ∀ σ ∈ Icc σ₁ σ₂, ∀ u : ℝ,
      ‖iteratedDeriv j (stripFun N f σ) u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
  set S : ℝ := |σ₁| + |σ₂| with hS
  obtain ⟨B, hB⟩ := exists_norm_comp_I_mul_exp_neg_le N f (S + 1)
  set B' : ℝ := max B 0
  refine ⟨j.factorial * (B' * Real.exp (S / 2 + 1 / 2) * 2) / (1 / 2) ^ j,
    fun σ hσ u ↦ ?_⟩
  have hσS : |σ| ≤ S := by
    rcases hσ with ⟨h1, h2⟩
    rw [hS]
    rcases le_total 0 σ with h | h
    · rw [abs_of_nonneg h]; linarith [le_abs_self σ₂, abs_nonneg σ₁]
    · rw [abs_of_nonpos h]; linarith [neg_abs_le σ₁, abs_nonneg σ₂]
  have hball : closure (ball (u : ℂ) (1 / 2)) ⊆ {w : ℂ | |w.im| < 1} := by
    rw [closure_ball _ (by norm_num)]
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have := (Complex.abs_im_le_norm (w - u)).trans hw
    simp only [sub_im, ofReal_im, sub_zero] at this
    simp only [mem_ofPred_eq]
    linarith
  have hdc : DiffContOnCl ℂ (stripFun N f σ) (ball (u : ℂ) (1 / 2)) :=
    ((differentiableOn_stripFun N f σ).mono hball).diffContOnCl
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by norm_num) hdc
    (C := B' * Real.exp (S / 2 + 1 / 2) * 2 * (1 + u ^ 2)⁻¹) fun w hw ↦ ?_).trans ?_
  · have hd : ‖w - u‖ = 1 / 2 := by rw [← dist_eq_norm]; exact mem_sphere.mp hw
    have hre : |w.re - u| ≤ 1 / 2 := by
      have := Complex.abs_re_le_norm (w - u); simp only [sub_re, ofReal_re] at this; linarith
    have him : |w.im| ≤ 1 / 2 := by
      have := Complex.abs_im_le_norm (w - u)
      simp only [sub_im, ofReal_im, sub_zero] at this; linarith
    have h1 := (hB w him).trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.exp_pos _).le)
    have hexp : ‖cexp (-(σ : ℂ) * w)‖ ≤ Real.exp (S * |w.re|) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, zero_mul, sub_zero]
      nlinarith [neg_abs_le (σ * w.re), abs_mul σ w.re, abs_nonneg w.re,
        mul_le_mul_of_nonneg_right hσS (abs_nonneg w.re)]
    have hwre : |u| - 1 / 2 ≤ |w.re| := by
      have := abs_sub_abs_le_abs_sub u w.re
      rw [abs_sub_comm] at this
      linarith
    calc ‖stripFun N f σ w‖
        = ‖cexp (-(σ : ℂ) * w)‖ *
            ‖f (ofComplex (I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-w)))‖ := norm_mul _ _
      _ ≤ Real.exp (S * |w.re|) * (B' * Real.exp (-(S + 1) * |w.re|)) := by
          gcongr
      _ = B' * Real.exp (-|w.re|) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
      _ ≤ B' * Real.exp (-(|u| - 1 / 2)) := by
          gcongr
      _ = B' * Real.exp (1 / 2) * Real.exp (-|u|) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ B' * Real.exp (S / 2 + 1 / 2) * (2 * (1 + u ^ 2)⁻¹) := by
          have hB'0 : 0 ≤ B' := le_max_right B 0
          gcongr
          · linarith [abs_nonneg σ₁, abs_nonneg σ₂]
          · exact exp_neg_abs_le u
      _ = B' * Real.exp (S / 2 + 1 / 2) * 2 * (1 + u ^ 2)⁻¹ := by ring
  · exact le_of_eq (by ring)

/-- **Rapid decay of `Λ(f, ·)` in vertical strips.** For `N ≥ 1` and a weight-two cusp form `f`
on `Γ₀(N)`, the completed `L`-function `Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt`
(`CuspForm.completedLFunction`) decays rapidly in every vertical strip: for every natural number
`k` and all real `σ₁`, `σ₂` there are `C` and `T` with `|Λ(f, σ + it)| |t|^k ≤ C` for
`σ₁ ≤ σ ≤ σ₂` and `|t| ≥ T`. -/
theorem rapidDecayInStrips_completedLFunction (f : CuspForm (Gamma0 N) 2) :
    RapidDecayInStrips (completedLFunction N f) Set.univ := by
  have hΛ : completedLFunction N f = mellin (frickeFEPair N f).f :=
    (isStrongFEPair_frickeFEPair N f).Λ_eq
  rw [hΛ]
  have hU : IsOpen {w : ℂ | |w.im| < 1} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hR : ∀ u : ℝ, (u : ℂ) ∈ {w : ℂ | |w.im| < 1} := fun u ↦ by simp
  have heq : ∀ σ : ℝ, (fun u : ℝ ↦ Real.exp (-σ * u) • (frickeFEPair N f).f (Real.exp (-u))) =
      fun u : ℝ ↦ stripFun N f σ u := fun σ ↦ funext fun u ↦ (stripFun_ofReal N f σ u).symm
  have hder : ∀ (σ : ℝ) (j : ℕ),
      iteratedDeriv j (fun u : ℝ ↦ Real.exp (-σ * u) • (frickeFEPair N f).f (Real.exp (-u))) =
        fun u : ℝ ↦ iteratedDeriv j (stripFun N f σ) u := fun σ j ↦ by
    rw [heq σ]
    exact iteratedDeriv_comp_ofReal hU (differentiableOn_stripFun N f σ) hR j
  refine MetaMathlibExt.rapidDecayInStrips_mellin_of_iteratedDeriv_le _ (fun σ ↦ ?_)
    (fun j σ₁ σ₂ ↦ ?_)
  · refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
    rw [hder σ m]
    intro u
    have han : AnalyticAt ℂ (stripFun N f σ) u :=
      (differentiableOn_stripFun N f σ).analyticAt (hU.mem_nhds (hR u))
    have hdiff : DifferentiableAt ℂ (iteratedDeriv m (stripFun N f σ)) u := by
      rw [iteratedDeriv_eq_iterate]
      exact (han.iterated_deriv m).differentiableAt
    exact hdiff.hasDerivAt.comp_ofReal.differentiableAt
  · obtain ⟨C, hC⟩ := exists_norm_iteratedDeriv_stripFun_le N f j σ₁ σ₂
    exact ⟨C, fun σ hσ u ↦ by rw [hder σ j]; exact hC σ hσ u⟩

end CuspForm
