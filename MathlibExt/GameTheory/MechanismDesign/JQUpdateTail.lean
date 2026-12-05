/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQPotentialUpdate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nonnegative upper tails after a potential update (Lemma 21 of Jin, Lu, Qi, Tang and Xiao)

In an iteration of Algorithm 2 (SUBROUTINE) of Jin, Lu, Qi, Tang and Xiao, *Tight approximation
ratio of anonymous pricing* (arXiv:1811.00763v1, §5.5), the potential of buyer `k`'s value CDF
`F_k` is lowered by `D = R(γ') - R(γ)`, giving `F̄_k` (equation (3):
`Ψ(p, F̄_k(p)) = Ψ(p, F_k(p)) - D` for `0 < p ≤ ū_k`), and the threshold moves from `γ` down to
`γ'`. The buyer's virtual-value CDF `D_k` becomes `D̄_k` accordingly. Lemma 21 states that every
upper-tail integral of the signed difference of the virtual-value CDFs is nonnegative, with both
integrals running to the pre-update threshold `γ`:

  `0 ≤ ∫_y^γ (D_k(x) exp (-Q γ) - D̄_k(x) exp (-Q γ')) dx` for `y ∈ [1, γ]`.

The paper proves Lemma 21 in Appendix I, using Lemma 22, which it proves in Appendix H.

`integral_update_tail_nonneg` proves this for arbitrary functions `Dk`, `Dk'` from the facts the
paper's proof uses, taken as hypotheses: monotonicity and integrability of `Dk`, the bound
`Dk' ≤ 1` above `φu`, the integral bounds of Main Lemma 4, the potential bound at the top `u'`
of the support, and, for each `y` below `φu`, a price `p` with values `F` and `F'` standing for
`F_k(p)` and `F̄_k(p)`, related by the update, and the nonnegativity of the left side of
inequality (8). The paper's inequality (8) (Lemma 22) bounds
that left side below by a positive step-size term; Appendix I uses only its consequence that the
left side is nonnegative, inequality (42), and that is what is assumed here. The two analyses of
the proof are the cases `y ≥ φu` and `y < φu`. `integral_update_tail_nonneg_of_pricingPotential`
takes the update as a lowered potential. Without an update (`D = 0`, §5.5, footnote 24: the
threshold and the distribution are unchanged), `integral_update_tail_eq_zero_of_eqOn` shows that
every such integral is zero, and `integral_update_tail_nonneg_of_eqOn` restates it as an
inequality.

Algorithm 3 (DIMINISH), Main Lemma 4, Lemma 22 and the construction of `D_k` and `D̄_k` from
distributions are not formalized here; they enter only through the hypotheses.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-! ### Upper region `y ∈ [φu, γ]` (Analysis I of the proof) -/

/-- If `f` is nondecreasing on `[a, b]` with nonnegative total integral, then every upper-tail
integral `∫_y^b f` (`y ∈ [a, b]`) is nonnegative. -/
private theorem integral_tail_nonneg_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hint : IntervalIntegrable f volume a b)
    (htot : 0 ≤ ∫ x in a..b, f x) :
    ∀ y ∈ Icc a b, 0 ≤ ∫ x in y..b, f x := by
  intro y hy
  rcases le_or_gt 0 (f y) with hfy | hfy
  · exact intervalIntegral.integral_nonneg hy.2 fun x hx =>
      hfy.trans (hf hy ⟨hy.1.trans hx.1, hx.2⟩ hx.1)
  · have hyu : y ∈ uIcc a b := Icc_subset_uIcc hy
    have hleft : ∫ x in a..y, f x ≤ 0 := by
      have hle : ∫ x in a..y, f x ≤ ∫ _x in a..y, (0 : ℝ) :=
        intervalIntegral.integral_mono_on hy.1
          (hint.mono_set (uIcc_subset_uIcc_left hyu)) intervalIntegrable_const fun x hx =>
          (hf ⟨hx.1, hx.2.trans hy.2⟩ hy hx.2).trans hfy.le
      rwa [intervalIntegral.integral_zero] at hle
    have hsplit : (∫ x in a..y, f x) + ∫ x in y..b, f x = ∫ x in a..b, f x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_subset_uIcc_left hyu))
        (hint.mono_set (uIcc_subset_uIcc_right hyu))
    linarith

/-- **Endpoint inequality for Analysis I (`eq:abel_ineq1`).** For `1 ≤ φu ≤ u' ≤ γ' ≤ γ`,
`1 < u'`, `R γ' = R γ + D`, `0 < Fu ≤ 1`, and `pricingPotential (fun _ => Fu) u' ≤ D`,
`(u' - φu) * (1 - Fu) ≤ (γ - φu) * (1 - exp(-(Q γ' - Q γ)))`. -/
private theorem upper_endpoint {γ γ' D u' φu Fu : ℝ}
    (hu' : 1 < u') (hu'γ' : u' ≤ γ') (hγ'γ : γ' ≤ γ)
    (hR : R γ' = R γ + D) (hφu1 : 1 ≤ φu) (hφuu' : φu ≤ u')
    (hFu0 : 0 < Fu) (hFu1 : Fu ≤ 1) (hpot_u : pricingPotential (fun _ => Fu) u' ≤ D) :
    (u' - φu) * (1 - Fu) ≤ (γ - φu) * (1 - Real.exp (-(Q γ' - Q γ))) := by
  have hγ' : 1 < γ' := hu'.trans_le hu'γ'
  have hγ : 1 < γ := hγ'.trans_le hγ'γ
  have hD_eq : R γ' - R γ = D := by linarith
  have hD : 0 ≤ D := by
    have := strictAntiOn_R.antitoneOn hγ' hγ hγ'γ
    linarith
  have hE_ge : 1 ≤ Real.exp D := Real.one_le_exp hD
  have hE_pos : 0 < Real.exp D := Real.exp_pos D
  have h1mE : 0 ≤ 1 - Real.exp (-D) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  -- Lower bound on LHS via Lemma 28.2 (lower bound).
  have h28_2 := one_sub_exp_neg_Q_sub_ge hγ' hγ'γ
  rw [hD_eq] at h28_2
  have hLHS : (1 - φu / γ) * (1 - Real.exp (-D)) ≤
      (γ - φu) * (1 - Real.exp (-(Q γ' - Q γ))) := by
    have hγφ : 0 ≤ γ - φu := by linarith
    have heq : (γ - φu) * (1 / γ * (1 - Real.exp (-D))) = (1 - φu / γ) * (1 - Real.exp (-D)) := by
      have hγ0 : γ ≠ 0 := by linarith
      field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_left h28_2 hγφ
  -- Upper bound on RHS via Fact (b).
  have hFb := one_sub_cdf_le_of_pricingPotential_le (F := fun _ => Fu) (by linarith) hFu0 hFu1
    hpot_u
  have hden_u : 0 < u' + Real.exp D - 1 := by linarith
  have hden_γ' : 0 < γ' + Real.exp D - 1 := by linarith
  have hRHS : (u' - φu) * (1 - Fu) ≤
      (u' - φu) * (Real.exp D / (u' + Real.exp D - 1)) * (1 - Real.exp (-D)) := by
    have heq : (Real.exp D - 1) / (u' + Real.exp D - 1) =
        (Real.exp D / (u' + Real.exp D - 1)) * (1 - Real.exp (-D)) := by
      rw [Real.exp_neg]
      field_simp
    calc (u' - φu) * (1 - Fu)
        ≤ (u' - φu) * ((Real.exp D - 1) / (u' + Real.exp D - 1)) :=
          mul_le_mul_of_nonneg_left hFb (by linarith)
      _ = (u' - φu) * (Real.exp D / (u' + Real.exp D - 1)) * (1 - Real.exp (-D)) := by
          rw [heq]; ring
  -- Now prove `(u' - φu) * (exp D / (u' + exp D - 1)) ≤ 1 - φu / γ` (eq:abel_ineq2).
  set A := Real.exp D / (u' + Real.exp D - 1) with hA
  have h28_3 := inv_le_exp_R_sub_div hγ' hγ'γ
  rw [hD_eq] at h28_3
  have hinv_le_A : 1 / γ ≤ A :=
    h28_3.trans (div_le_div_of_nonneg_left hE_pos.le hden_u (by linarith))
  have hstep_φu : (1 - 1 / γ) - (u' - 1) * A ≤ (1 - φu / γ) - (u' - φu) * A := by
    have heq : ((1 - φu / γ) - (u' - φu) * A) - ((1 - 1 / γ) - (u' - 1) * A) =
        (φu - 1) * (A - 1 / γ) := by ring
    have hnn : 0 ≤ (φu - 1) * (A - 1 / γ) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hstep_u' : (u' - 1) * A ≤ (γ' - 1) * (Real.exp D / (γ' + Real.exp D - 1)) := by
    rw [hA, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hden_u hden_γ']
    have hdiff : (u' - 1) * (γ' + Real.exp D - 1) ≤ (γ' - 1) * (u' + Real.exp D - 1) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hdiff hE_pos.le]
  have h28_4 := sub_one_mul_exp_R_sub_div_le hγ' hγ'γ
  rw [hD_eq] at h28_4
  have hineq2 : (u' - φu) * A ≤ 1 - φu / γ := by linarith
  have hcomb : (u' - φu) * A * (1 - Real.exp (-D)) ≤ (1 - φu / γ) * (1 - Real.exp (-D)) :=
    mul_le_mul_of_nonneg_right hineq2 h1mE
  linarith

/-- The upper region `y ∈ [φu, γ]` (Analysis I of the proof of Lemma 21). -/
private theorem upper_region {Dk Dk' : ℝ → ℝ} {γ γ' D u' φu Fu : ℝ}
    (hu' : 1 < u') (hu'γ' : u' ≤ γ') (hγ'γ : γ' ≤ γ)
    (hR : R γ' = R γ + D) (hφu1 : 1 ≤ φu) (hφuu' : φu ≤ u')
    (hFu0 : 0 < Fu) (hFu1 : Fu ≤ 1) (hpot_u : pricingPotential (fun _ => Fu) u' ≤ D)
    (hDk_mono : MonotoneOn Dk (Icc φu γ))
    (hDki : IntegrableOn Dk (Ioc φu γ)) (hDki' : IntegrableOn Dk' (Ioc φu γ))
    (hDk'_le : ∀ x ∈ Ioo φu γ, Dk' x ≤ 1)
    (hML4_u : ∫ x in φu..γ, (1 - Dk x) ≤ (u' - φu) * (1 - Fu)) :
    ∀ y ∈ Icc φu γ,
      0 ≤ ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')) := by
  have hφuγ : φu ≤ γ := hφuu'.trans (hu'γ'.trans hγ'γ)
  set c := Real.exp (-(Q γ' - Q γ)) with hc
  have htot_sub : 0 ≤ ∫ x in φu..γ, (Dk x - c) := by
    have hii : IntervalIntegrable Dk volume φu γ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hφuγ).mpr hDki
    have hsplit1 : ∫ x in φu..γ, (Dk x - c) =
        (γ - φu) * (1 - c) - ∫ x in φu..γ, (1 - Dk x) := by
      rw [intervalIntegral.integral_sub hii intervalIntegrable_const,
        intervalIntegral.integral_sub intervalIntegrable_const hii,
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [hsplit1]
    have hend := upper_endpoint hu' hu'γ' hγ'γ hR hφu1 hφuu' hFu0 hFu1 hpot_u
    linarith
  have hmono_sub : MonotoneOn (fun x => Dk x - c) (Icc φu γ) :=
    fun x hx z hz hxz => sub_le_sub_right (hDk_mono hx hz hxz) c
  have hint_sub : IntervalIntegrable (fun x => Dk x - c) volume φu γ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hφuγ).mpr hDki).sub intervalIntegrable_const
  have htail := integral_tail_nonneg_of_monotoneOn hmono_sub hint_sub htot_sub
  intro y hy
  have hyu : y ∈ uIcc φu γ := Icc_subset_uIcc hy
  have hii : IntervalIntegrable Dk volume y γ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hφuγ).mpr hDki).mono_set
      (uIcc_subset_uIcc_right hyu)
  have hii' : IntervalIntegrable Dk' volume y γ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hφuγ).mpr hDki').mono_set
      (uIcc_subset_uIcc_right hyu)
  have hstep1 : ∫ x in y..γ, (Dk x - c) * Real.exp (-Q γ) ≤
      ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')) := by
    have h_ae : ∀ᵐ x ∂volume, x ∈ Icc y γ →
        (Dk x - c) * Real.exp (-Q γ) ≤ Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ') := by
      have hne1 : ∀ᵐ x ∂volume, x ≠ y := by rw [ae_iff]; simp
      have hne2 : ∀ᵐ x ∂volume, x ≠ γ := by rw [ae_iff]; simp
      filter_upwards [hne1, hne2] with x hxyne hxγne hx
      have hxoo : x ∈ Ioo φu γ := ⟨hy.1.trans_lt (lt_of_le_of_ne hx.1 hxyne.symm),
        lt_of_le_of_ne hx.2 hxγne⟩
      have hDk'1 : Dk' x ≤ 1 := hDk'_le x hxoo
      have hc_mul : c * Real.exp (-Q γ) = Real.exp (-Q γ') := by
        rw [hc, ← Real.exp_add]
        congr 1
        ring
      have heq : (Dk x - c) * Real.exp (-Q γ) = Dk x * Real.exp (-Q γ) - Real.exp (-Q γ') := by
        rw [sub_mul, hc_mul]
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_right hDk'1 (Real.exp_pos (-Q γ')).le
      linarith
    exact intervalIntegral.integral_mono_ae_restrict hy.2
      ((hint_sub.mono_set (uIcc_subset_uIcc_right hyu)).mul_const _)
      ((hii.mul_const _).sub (hii'.mul_const _))
      ((ae_restrict_iff' measurableSet_Icc).mpr h_ae)
  have hnn : 0 ≤ ∫ x in y..γ, (Dk x - c) * Real.exp (-Q γ) := by
    rw [intervalIntegral.integral_mul_const]
    exact mul_nonneg (htail y hy) (Real.exp_pos _).le
  exact hnn.trans hstep1

/-! ### Lower region `y ∈ [1, φu)` (Analysis II of the proof) -/

/-- One point `y ∈ [1, γ]` (Analysis II of the proof of Lemma 21). Combines Main Lemma 4 for
`Dk` at `y` and `Dk'` at `φ'`, fact (c) at `p` and the nonnegativity (42) of the left side of
inequality (8) at `p`. -/
private theorem lower_point {Dk Dk' : ℝ → ℝ} {γ γ' D y p φ' Fp Fp' : ℝ}
    (hp : 1 < p) (hpγ' : p ≤ γ') (hγ'γ : γ' < γ) (hR : R γ' = R γ + D)
    (hy1 : 1 ≤ y) (hyφ' : y ≤ φ') (hφ'γ : φ' ≤ γ)
    (hFp0 : 0 < Fp) (hFp1 : Fp ≤ 1)
    (hFp' : Fp' = p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))))
    (hDki : IntegrableOn Dk (Ioc y γ)) (hDki' : IntegrableOn Dk' (Ioc y γ))
    (hML4_y : (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, Dk x)
    (hDk'_le : ∀ x ∈ Ioo y φ', Dk' x ≤ Fp')
    (hML4_φ' : ∫ x in φ'..γ, Dk' x ≤ (γ - φ') - (p - φ') * (1 - Fp'))
    (h22 : 0 ≤ γ - (Fp + p * (1 - Fp)) -
      (p - 1) * ((Fp' - Fp) / (Real.exp (Q γ' - Q γ) - 1))) :
    0 ≤ ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')) := by
  have hyγ : y ≤ γ := hyφ'.trans hφ'γ
  have hγ' : 1 < γ' := hp.trans_le hpγ'
  have hγ : 1 < γ := hγ'.trans hγ'γ
  have hii : IntervalIntegrable Dk volume y γ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hyγ).mpr hDki
  have hii' : IntervalIntegrable Dk' volume y γ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hyγ).mpr hDki'
  -- Step 1: Bound `∫_y^γ Dk'` above using `[y, φ']` and `[φ', γ]`.
  have hφ'u : φ' ∈ uIcc y γ := Icc_subset_uIcc ⟨hyφ', hφ'γ⟩
  have hleft' : ∫ x in y..φ', Dk' x ≤ (φ' - y) * Fp' := by
    have hii_l : IntervalIntegrable Dk' volume y φ' :=
      hii'.mono_set (uIcc_subset_uIcc_left hφ'u)
    have h_ae : ∀ᵐ x ∂volume, x ∈ Icc y φ' → Dk' x ≤ Fp' := by
      have hne1 : ∀ᵐ x ∂volume, x ≠ y := by rw [ae_iff]; simp
      have hne2 : ∀ᵐ x ∂volume, x ≠ φ' := by rw [ae_iff]; simp
      filter_upwards [hne1, hne2] with x hxyne hxφne hx
      exact hDk'_le x ⟨lt_of_le_of_ne hx.1 hxyne.symm, lt_of_le_of_ne hx.2 hxφne⟩
    calc ∫ x in y..φ', Dk' x
        ≤ ∫ _x in y..φ', Fp' :=
          intervalIntegral.integral_mono_ae_restrict hyφ' hii_l intervalIntegrable_const
            ((ae_restrict_iff' measurableSet_Icc).mpr h_ae)
      _ = (φ' - y) * Fp' := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hsplit' : (∫ x in y..φ', Dk' x) + ∫ x in φ'..γ, Dk' x = ∫ x in y..γ, Dk' x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hii'.mono_set (uIcc_subset_uIcc_left hφ'u))
      (hii'.mono_set (uIcc_subset_uIcc_right hφ'u))
  -- Step 2: Fact (c) gives `exp (Q γ' - Q γ) * Fp ≤ Fp'`.
  have hFc := exp_Q_sub_mul_le_of_diminish hp hpγ' hγ'γ.le hR hFp0 hFp1 hFp'
  have hD'_bound : ∫ x in y..γ, Dk' x ≤
      (γ - Fp' - p * (1 - Fp')) - (y - 1) * (Real.exp (Q γ' - Q γ) * Fp) := by
    have hsum : ∫ x in y..γ, Dk' x ≤ (γ - Fp' - p * (1 - Fp')) - (y - 1) * Fp' := by
      linarith
    have hmul : (y - 1) * (Real.exp (Q γ' - Q γ) * Fp) ≤ (y - 1) * Fp' :=
      mul_le_mul_of_nonneg_left hFc (by linarith)
    linarith
  -- Step 3: Rewrite Claim 1 and combine with `exp (-Q γ)` and `exp (-Q γ')`.
  have hD_bound : (γ - Fp - p * (1 - Fp)) - (y - 1) * Fp ≤ ∫ x in y..γ, Dk x := by
    linarith
  have heQ : Real.exp (Q γ' - Q γ) * Real.exp (-Q γ') = Real.exp (-Q γ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdiff_ge :
      (γ - Fp - p * (1 - Fp)) * Real.exp (-Q γ) - (γ - Fp' - p * (1 - Fp')) * Real.exp (-Q γ') ≤
        ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')) := by
    rw [intervalIntegral.integral_sub (hii.mul_const _) (hii'.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    have h1 := mul_le_mul_of_nonneg_right hD_bound (Real.exp_pos (-Q γ)).le
    have h2 := mul_le_mul_of_nonneg_right hD'_bound (Real.exp_pos (-Q γ')).le
    have hcancel : (y - 1) * (Real.exp (Q γ' - Q γ) * Fp) * Real.exp (-Q γ') =
        (y - 1) * Fp * Real.exp (-Q γ) := by
      calc (y - 1) * (Real.exp (Q γ' - Q γ) * Fp) * Real.exp (-Q γ')
          = (y - 1) * Fp * (Real.exp (Q γ' - Q γ) * Real.exp (-Q γ')) := by ring
        _ = (y - 1) * Fp * Real.exp (-Q γ) := by rw [heQ]
    linarith
  -- Step 4: Factor out `exp (-Q γ') * (exp (Q γ' - Q γ) - 1) > 0` and apply Lemma 22.
  have hQlt : Q γ < Q γ' := strictAntiOn_Q hγ' hγ hγ'γ
  have hden : 0 < Real.exp (Q γ' - Q γ) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show 0 < Q γ' - Q γ by linarith)]
  have hfac :
      (γ - Fp - p * (1 - Fp)) * Real.exp (-Q γ) - (γ - Fp' - p * (1 - Fp')) * Real.exp (-Q γ') =
        Real.exp (-Q γ') * (Real.exp (Q γ' - Q γ) - 1) *
          (γ - (Fp + p * (1 - Fp)) -
            (p - 1) * ((Fp' - Fp) / (Real.exp (Q γ' - Q γ) - 1))) := by
    rw [← heQ]
    field_simp
    ring
  rw [hfac] at hdiff_ge
  have hnn : 0 ≤ Real.exp (-Q γ') * (Real.exp (Q γ' - Q γ) - 1) *
      (γ - (Fp + p * (1 - Fp)) - (p - 1) * ((Fp' - Fp) / (Real.exp (Q γ' - Q γ) - 1))) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hden.le) h22
  exact hnn.trans hdiff_ge

/-! ### The upper-tail inequality -/

/-- **Nonnegative upper tails after a potential update.**
Let `1 < u' ≤ γ' < γ`, `R γ' = R γ + D`, `1 ≤ φu ≤ u'`, and `0 < Fu ≤ 1`.
Assume `Ψ(u', Fu) ≤ D`, where `Ψ(p, f) = log (1 + p (1 - f) / f)` (`pricingPotential_eq_log`).
Let the real functions `Dk` and `Dk'` be integrable on `(1, γ]`. Suppose `Dk` is nondecreasing
on `[φu, γ]`, `Dk' ≤ 1` on `(φu, γ)`, and `∫_{φu}^γ (1 - Dk(x)) dx ≤ (u' - φu)(1 - Fu)`.

For each `y ∈ [1, φu)`, suppose there are `1 < p ≤ γ'`, `y ≤ φ' ≤ γ`, and values `F, F'` with
`0 < F ≤ 1` and `F' = p F / (p exp (-D) + (p - 1) F (1 - exp (-D)))`; in the paper `F` and
`F'` are the values `F_k(p)` and `F̄_k(p)` of the buyer's value CDFs, and the formula is the
update rule (3) solved for `F̄_k(p)` on its source range `0 < p ≤ ū_k`. Assume the following
four bounds at those values:

* `(γ - y) - (p - y)(1 - F) ≤ ∫_y^γ Dk(x) dx`;
* `Dk'(x) ≤ F'` for `y < x < φ'`;
* `∫_{φ'}^γ Dk'(x) dx ≤ (γ - φ') - (p - φ')(1 - F')`;
* `(p - 1)(F' - F)/(exp (Q γ' - Q γ) - 1) ≤ γ - (F + p(1 - F))`, the nonnegativity of the
  left side of the paper's inequality (8), as used in its (42), not the positive margin of (8).

Then, for each `y ∈ [1, γ]`, `0 ≤ ∫_y^γ (Dk(x) exp (-Q γ) - Dk'(x) exp (-Q γ')) dx`.

In §5.5, Lemma 21, Jin, Lu, Qi, Tang and Xiao show that for the pre- and post-update
virtual-value CDFs `D_k` and `D̄_k` of buyer `k`,
`∫_p^{γ_k} D_k(x) e^{-Q(γ_k)} dx ≥ ∫_p^{γ_k} D̄_k(x) e^{-Q(γ̄_k)} dx` for every `p ∈ [1, γ_k]`;
both integrals run to the pre-update threshold `γ_k`. Their proof is in Appendix I of
arXiv:1811.00763v1. This theorem assumes the estimates that proof uses instead of deriving
them from distributions. -/
theorem integral_update_tail_nonneg {Dk Dk' : ℝ → ℝ} {γ γ' D u' φu Fu : ℝ}
    (hu' : 1 < u') (hu'γ' : u' ≤ γ') (hγ'γ : γ' < γ)
    (hR : R γ' = R γ + D) (hφu1 : 1 ≤ φu) (hφuu' : φu ≤ u')
    (hFu0 : 0 < Fu) (hFu1 : Fu ≤ 1) (hpot_u : pricingPotential (fun _ => Fu) u' ≤ D)
    (hDk_mono : MonotoneOn Dk (Icc φu γ))
    (hDki : IntegrableOn Dk (Ioc 1 γ)) (hDki' : IntegrableOn Dk' (Ioc 1 γ))
    (hDk'_le : ∀ x ∈ Ioo φu γ, Dk' x ≤ 1)
    (hML4_u : ∫ x in φu..γ, (1 - Dk x) ≤ (u' - φu) * (1 - Fu))
    (hlower : ∀ y ∈ Ico 1 φu,
      ∃ (p φ' Fp Fp' : ℝ),
        1 < p ∧ p ≤ γ' ∧ y ≤ φ' ∧ φ' ≤ γ ∧
        0 < Fp ∧ Fp ≤ 1 ∧
        Fp' = p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))) ∧
        (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, Dk x ∧
        (∀ x ∈ Ioo y φ', Dk' x ≤ Fp') ∧
        ∫ x in φ'..γ, Dk' x ≤ (γ - φ') - (p - φ') * (1 - Fp') ∧
        0 ≤ γ - (Fp + p * (1 - Fp)) -
          (p - 1) * ((Fp' - Fp) / (Real.exp (Q γ' - Q γ) - 1))) :
    ∀ y ∈ Icc 1 γ,
      0 ≤ ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')) := by
  intro y hy
  rcases le_or_gt φu y with hup | hlo
  · exact upper_region hu' hu'γ' hγ'γ.le hR hφu1 hφuu' hFu0 hFu1 hpot_u hDk_mono
      (hDki.mono_set (Ioc_subset_Ioc_left hφu1))
      (hDki'.mono_set (Ioc_subset_Ioc_left hφu1))
      hDk'_le hML4_u y ⟨hup, hy.2⟩
  · obtain ⟨p, φ', Fp, Fp', hp, hpγ', hyφ', hφ'γ, hFp0, hFp1, hFp', hML4_y, hDk'_y,
      hML4_φ', h22⟩ := hlower y ⟨hy.1, hlo⟩
    exact lower_point hp hpγ' hγ'γ hR hy.1 hyφ' hφ'γ hFp0 hFp1 hFp'
      (hDki.mono_set (Ioc_subset_Ioc_left hy.1))
      (hDki'.mono_set (Ioc_subset_Ioc_left hy.1))
      hML4_y hDk'_y hML4_φ' h22

/-- **Nonnegative upper tails from a pointwise decrease in potential.**
Let `1 < u' ≤ γ' < γ`, `R γ' = R γ + D`, `1 ≤ φu ≤ u'`, and `0 < Fu ≤ 1`.
Assume `Ψ(u', Fu) ≤ D`, where `Ψ(p, f) = log (1 + p (1 - f) / f)` (`pricingPotential_eq_log`).
Let the real functions `Dk` and `Dk'` be integrable on `(1, γ]`. Suppose `Dk` is nondecreasing
on `[φu, γ]`, `Dk' ≤ 1` on `(φu, γ)`, and `∫_{φu}^γ (1 - Dk(x)) dx ≤ (u' - φu)(1 - Fu)`.

For each `y ∈ [1, φu)`, suppose there are `1 < p ≤ γ'`, `y ≤ φ' ≤ γ`, and values `F, F'` with
`0 < F ≤ 1`, `0 < F' ≤ 1`, and a potential decrease `Ψ(p, F') = Ψ(p, F) - D`.
Assume the following four bounds at those values:

* `(γ - y) - (p - y)(1 - F) ≤ ∫_y^γ Dk(x) dx`;
* `Dk'(x) ≤ F'` for `y < x < φ'`;
* `∫_{φ'}^γ Dk'(x) dx ≤ (γ - φ') - (p - φ')(1 - F')`;
* `(p - 1)(F' - F)/(exp (Q γ' - Q γ) - 1) ≤ γ - (F + p(1 - F))`, the nonnegativity of the
  left side of the paper's inequality (8), as used in its (42), not the positive margin of (8).

Then, for each `y ∈ [1, γ]`, `0 ≤ ∫_y^γ (Dk(x) exp (-Q γ) - Dk'(x) exp (-Q γ')) dx`. In the
paper `F` and `F'` are the values `F_k(p)` and `F̄_k(p)` of the buyer's value CDFs, and the
potential decrease is its update rule (3), `Ψ(p, F̄_k(p)) = Ψ(p, F_k(p)) - Δ_k` for
`0 < p ≤ ū_k`. Lemma 21 integrates the virtual-value CDFs `D_k` and `D̄_k`; the pointwise
bounds above constrain those CDFs but are not the potential update.

In §5.5, Lemma 21, Jin, Lu, Qi, Tang and Xiao show that for the pre- and post-update
virtual-value CDFs `D_k` and `D̄_k` of buyer `k`,
`∫_p^{γ_k} D_k(x) e^{-Q(γ_k)} dx ≥ ∫_p^{γ_k} D̄_k(x) e^{-Q(γ̄_k)} dx` for every `p ∈ [1, γ_k]`;
both integrals run to the pre-update threshold `γ_k`. Their proof is in Appendix I of
arXiv:1811.00763v1. This theorem assumes the estimates that proof uses instead of deriving
them from distributions. -/
theorem integral_update_tail_nonneg_of_pricingPotential {Dk Dk' : ℝ → ℝ} {γ γ' D u' φu Fu : ℝ}
    (hu' : 1 < u') (hu'γ' : u' ≤ γ') (hγ'γ : γ' < γ)
    (hR : R γ' = R γ + D) (hφu1 : 1 ≤ φu) (hφuu' : φu ≤ u')
    (hFu0 : 0 < Fu) (hFu1 : Fu ≤ 1) (hpot_u : pricingPotential (fun _ => Fu) u' ≤ D)
    (hDk_mono : MonotoneOn Dk (Icc φu γ))
    (hDki : IntegrableOn Dk (Ioc 1 γ)) (hDki' : IntegrableOn Dk' (Ioc 1 γ))
    (hDk'_le : ∀ x ∈ Ioo φu γ, Dk' x ≤ 1)
    (hML4_u : ∫ x in φu..γ, (1 - Dk x) ≤ (u' - φu) * (1 - Fu))
    (hlower : ∀ y ∈ Ico 1 φu,
      ∃ (p φ' Fp Fp' : ℝ),
        1 < p ∧ p ≤ γ' ∧ y ≤ φ' ∧ φ' ≤ γ ∧
        0 < Fp ∧ Fp ≤ 1 ∧ 0 < Fp' ∧ Fp' ≤ 1 ∧
        pricingPotential (fun _ => Fp') p = pricingPotential (fun _ => Fp) p - D ∧
        (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, Dk x ∧
        (∀ x ∈ Ioo y φ', Dk' x ≤ Fp') ∧
        ∫ x in φ'..γ, Dk' x ≤ (γ - φ') - (p - φ') * (1 - Fp') ∧
        0 ≤ γ - (Fp + p * (1 - Fp)) -
          (p - 1) * ((Fp' - Fp) / (Real.exp (Q γ' - Q γ) - 1))) :
    ∀ y ∈ Icc 1 γ,
      0 ≤ ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')) := by
  have hγ' : 1 < γ' := hu'.trans_le hu'γ'
  have hγ : 1 < γ := hγ'.trans hγ'γ
  have hD : 0 ≤ D := by
    have := strictAntiOn_R.antitoneOn hγ' hγ hγ'γ.le
    linarith
  refine integral_update_tail_nonneg hu' hu'γ' hγ'γ hR hφu1 hφuu' hFu0 hFu1 hpot_u hDk_mono hDki
    hDki' hDk'_le hML4_u fun y hy => ?_
  obtain ⟨p, φ', Fp, Fp', hp, hpγ', hyφ', hφ'γ, hFp0, hFp1, hFp'0, hFp'1, hpot,
    hML4_y, hDk'_y, hML4_φ', h22⟩ := hlower y hy
  exact ⟨p, φ', Fp, Fp', hp, hpγ', hyφ', hφ'γ, hFp0, hFp1,
    (pricingPotential_sub_iff (F := fun _ => Fp) (F' := fun _ => Fp') hp hFp0 hFp1 hFp'0
      hFp'1 hD).mp hpot,
    hML4_y, hDk'_y, hML4_φ', h22⟩

/-- **Upper tails at an unchanged threshold are zero.** If `Dk'(x) = Dk(x)` on `(1, γ]`, then
`∫_y^γ (Dk(x) exp (-Q γ) - Dk'(x) exp (-Q γ)) dx = 0` for every `y ∈ [1, γ]`: the two terms
agree throughout `(y, γ]`. This is the case without an update, `Δ_k = 0`, in which the threshold
and the distribution are unchanged (Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.5,
footnote 24). -/
theorem integral_update_tail_eq_zero_of_eqOn {Dk Dk' : ℝ → ℝ} {γ : ℝ}
    (hEq : ∀ x ∈ Ioc 1 γ, Dk' x = Dk x) :
    ∀ y ∈ Icc 1 γ,
      ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ)) = 0 := by
  intro y hy
  have hzero : ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ)) =
      ∫ _x in y..γ, (0 : ℝ) := by
    rw [intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_of_le hy.2]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [hEq x ⟨hy.1.trans_lt hx.1, hx.2⟩, sub_self]
  rw [hzero, intervalIntegral.integral_zero]

/-- **Upper tails at an unchanged threshold are nonnegative.** If `Dk'(x) = Dk(x)` on `(1, γ]`,
then `0 ≤ ∫_y^γ (Dk(x) exp (-Q γ) - Dk'(x) exp (-Q γ)) dx` for every `y ∈ [1, γ]`; the integral
is in fact zero (`integral_update_tail_eq_zero_of_eqOn`). -/
theorem integral_update_tail_nonneg_of_eqOn {Dk Dk' : ℝ → ℝ} {γ : ℝ}
    (hEq : ∀ x ∈ Ioc 1 γ, Dk' x = Dk x) :
    ∀ y ∈ Icc 1 γ,
      0 ≤ ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ)) := fun y hy =>
  (integral_update_tail_eq_zero_of_eqOn hEq y hy).ge

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
