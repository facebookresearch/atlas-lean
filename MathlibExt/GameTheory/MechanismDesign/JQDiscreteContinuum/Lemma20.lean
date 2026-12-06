/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Integral.IntervalIntegral.AbelInequality
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetBounds
public import MathlibExt.GameTheory.MechanismDesign.JQDiminishSlack
public import MathlibExt.GameTheory.MechanismDesign.JQUpdateTail
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.OddsRegularity
public import MathlibExt.GameTheory.MechanismDesign.JQPotentialUpdate

/-! # Inequality (E1) for one process of SUBROUTINE (JQ §5.5)

In the `k`-th process of an iteration of Algorithm 2 (SUBROUTINE) of Jin, Lu, Qi, Tang and Xiao
(arXiv:1811.00763v1, §5.5), buyer `k`'s virtual-value CDF `D_k` becomes `D̄_k` and the continuum
threshold moves from `γ_k` down to `γ̄_k`, with `R(γ̄_k) = R(γ_k) + ∆_k`. With
`d_k = ∏_{i<k} D̄_i ∏_{i>k} D_i`, the paper reduces the objective comparison of Lemma 20 to
inequality (E1). This module proves the inequality, not that reduction:

`∫_{γ̄_k}^{γ_k} (e^{-Q(x)} - e^{-Q(γ̄_k)}) dx`
`  ≤ ∫₁^{γ_k} d_k(x) (D_k(x) e^{-Q(γ_k)} - D̄_k(x) e^{-Q(γ̄_k)}) dx`.

The proof follows the paper's three analyses, each supplied by a proved result:

* Analysis I: Abel's inequality (Fact 4, `le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg`)
  with `d_k` nondecreasing and `d_k(1⁺) ≥ κ*` (inequality (7), `kappa_le_prod_one_sub`) and the
  nonnegative tails of Lemma 21 (`integral_update_tail_nonneg`);
* Analysis II: `∫₁^{γ_k} D_k = γ_k - 1 + q_k - v_k q_k` and the same for `D̄_k`
  (`integral_virtualLaw_real_Iio_eq`, from Main Lemmas 1.2 and 4);
* Analysis III: Lemma 22 at the monopoly price (`le_slack_of_diminish`) and the drop bound
  `γ_k - γ̄_k ≤ γ_k² ∆_k` (`sub_div_sq_le_R_sub`) give (E2), and (E2) gives (E1).

The results form a ladder of premises:

* `lemma20_E1_of_lemmas`: abstract functions `d`, `D_k`, `D̄_k`, with Lemmas 21 and 22, the
  Main Lemma 4 integrals and the properties of `d` as hypotheses;
* `lemma20_E1_integrated`: Lemma 22 proved, for the DIMINISH value
  `1 - q̄ = diminishCDF ∆ v (1 - q)` at the monopoly price and the step size of Algorithm 1;
* `lemma20_E1_curves`: buyers given by continuous concave revenue curves, `D = virtualCDF r`,
  with the Main Lemma 4 integrals and the properties of `d` proved;
* `lemma20_E1_curves_full`: Lemma 21 also proved, from its structural data.

What stays a hypothesis in every form: the iteration data of Program (P1) (the parameters of
Lemma 13, `R(γ̄) = R(γ) + ∆`, the slack at the monopoly price), and, for the new curve, the facts
the paper proves about DIMINISH: concavity and continuity (Lemma 18), (C1) in quantile form
(Lemma 19) and the unchanged monopoly price `v̄ = v` (Lemma 16.2). The formal `κ` is a lower bound
(`κ ≤ d(1)`, or `κ ≤ ∏ (1 - q_i*)`), not the product `κ*` itself. The new curve is not constructed
here, and the iteration as a whole (all `n` processes, the choice of `∆` and `ū`) and the paper's
reduction of the (P1) objective comparison to (E1) are not formalized.
-/

@[expose] public section

open Real Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant RevenueCurveLaw

/-! ### Virtual CDFs and inequality (7) -/

/-- **The virtual CDF of a revenue curve.** `virtualCDF r x = Pr[Φ < x]`, where `Φ` has law
`virtualLaw r` (the right slope `∂₊r` at a uniform quantile). The strict inequality means an atom of
`Φ` at `x` is not counted in `virtualCDF r x`; this definition does not itself prove left continuity
in `x`. In Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763v1, §2) this is the virtual-value CDF `D(x)`
of the buyer with revenue curve `r`. -/
noncomputable def virtualCDF (r : ℝ → ℝ) (x : ℝ) : ℝ := (virtualLaw r).real (Iio x)

/-- **A virtual CDF is nondecreasing.** For every `r`, `x ≤ y` implies `Pr[Φ < x] ≤ Pr[Φ < y]`,
that is `virtualCDF r x ≤ virtualCDF r y`. -/
theorem virtualCDF_monotone (r : ℝ → ℝ) : Monotone (virtualCDF r) := fun _ _ h =>
  measureReal_mono (Iio_subset_Iio h)

/-- **A virtual CDF is nonnegative.** `0 ≤ virtualCDF r x` for every `r` and `x`. -/
theorem virtualCDF_nonneg (r : ℝ → ℝ) (x : ℝ) : 0 ≤ virtualCDF r x := measureReal_nonneg

/-- A product of nonnegative nondecreasing functions is nondecreasing. -/
private theorem monotone_prod {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ}
    (h0 : ∀ i ∈ s, ∀ x, 0 ≤ D i x) (hm : ∀ i ∈ s, Monotone (D i)) :
    Monotone fun x => ∏ i ∈ s, D i x := fun _ _ hxy =>
  Finset.prod_le_prod₀ (fun i hi => h0 i hi _) (fun i hi => hm i hi hxy)

/-- **Inequality (7).** For a finite set `s`, an index `k`, and reals with `0 ≤ q_i ≤ q_i* ≤ 1` for
`i ∈ s`, `∏_{i ∈ s} (1 - q_i*) ≤ ∏_{i ∈ s, i ≠ k} (1 - q_i)`. The index `k` need not lie in `s`. In
Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763v1, §5.5, inequality (7)), with `q_i ≤ q_i*` from Lemma
16.2, this gives `d_k(1⁺) ≥ κ* = ∏_i (1 - q_i*)`; here it is an inequality between reals, and no
`κ*` is defined. -/
theorem kappa_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ι) {q qs : ι → ℝ}
    (hq : ∀ i ∈ s, 0 ≤ q i) (hqs : ∀ i ∈ s, q i ≤ qs i) (hqs1 : ∀ i ∈ s, qs i ≤ 1) :
    ∏ i ∈ s, (1 - qs i) ≤ ∏ i ∈ s.erase k, (1 - q i) := by
  have h1 : ∏ i ∈ s, (1 - qs i) ≤ ∏ i ∈ s.erase k, (1 - qs i) := by
    by_cases hk : k ∈ s
    · rw [← Finset.mul_prod_erase s _ hk]
      have hP : 0 ≤ ∏ i ∈ s.erase k, (1 - qs i) :=
        Finset.prod_nonneg fun i hi => by linarith [hqs1 i (Finset.mem_of_mem_erase hi)]
      have hk1 : 1 - qs k ≤ 1 := by linarith [hq k hk, hqs k hk]
      nlinarith [hqs1 k hk]
    · rw [Finset.erase_eq_of_notMem hk]
  exact h1.trans (Finset.prod_le_prod₀
    (fun i hi => by linarith [hqs1 i (Finset.mem_of_mem_erase hi)])
    (fun i hi => by linarith [hqs i (Finset.mem_of_mem_erase hi)]))

/-! ### Analysis III and the reduction (E1) ⇐ (E2) -/

/-- The continuum price moves by at most `γ² ∆`: if `R(γ̄) = R(γ) + ∆` with `1 < γ̄ ≤ γ`, then
`γ - γ̄ ≤ γ² ∆` (from `|R'| ≥ 1/p²`). -/
private theorem sub_le_sq_mul {γ γ' D : ℝ} (hγ' : 1 < γ') (hγ'γ : γ' ≤ γ) (hR : R γ' = R γ + D) :
    γ - γ' ≤ γ ^ 2 * D := by
  have h := sub_div_sq_le_R_sub hγ' hγ'γ
  have hγ2 : 0 < γ ^ 2 := by nlinarith
  rw [div_le_iff₀ hγ2] at h
  nlinarith

/-- **Analysis III.** Lemma 22 at `p = v_k` bounds `LHS(E2)` below by `γ*² ∆* / κ*`; with
`γ_k ≤ γ*`, `∆_k ≤ ∆*` and `γ_k - γ̄_k ≤ γ_k² ∆_k`, this exceeds `(γ_k - γ̄_k)/κ*`. -/
private theorem e2_of_lemma22 {L γs Ds γ γ' D κ : ℝ} (hκ : 0 < κ) (h22 : γs ^ 2 * Ds / κ ≤ L)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ γs) (hD0 : 0 ≤ D) (hD : D ≤ Ds) (hmove : γ - γ' ≤ γ ^ 2 * D) :
    (γ - γ') / κ ≤ L := by
  have h1 : γ ^ 2 * D ≤ γs ^ 2 * Ds :=
    mul_le_mul (pow_le_pow_left₀ hγ0 hγ 2) hD hD0 (sq_nonneg _)
  have h2 : (γ - γ') / κ ≤ γs ^ 2 * Ds / κ := div_le_div_of_nonneg_right (hmove.trans h1) hκ.le
  linarith

/-- The right side of (E1) is at most `(γ - γ̄)(e^{-Q(γ)} - e^{-Q(γ̄)})`, since `Q` decreases. -/
private theorem rhsE1_le {γ γ' : ℝ} (hγ' : 1 < γ') (hγ'γ : γ' ≤ γ) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      (γ - γ') * (Real.exp (-Q γ) - Real.exp (-Q γ')) := by
  have hcont : ContinuousOn (fun x => Real.exp (-Q x) - Real.exp (-Q γ')) (Icc γ' γ) :=
    ((continuousOn_Q.mono fun x (hx : x ∈ Icc γ' γ) => hγ'.trans_le hx.1).neg.rexp).sub
      continuousOn_const
  have hle : ∀ x ∈ Icc γ' γ,
      Real.exp (-Q x) - Real.exp (-Q γ') ≤ Real.exp (-Q γ) - Real.exp (-Q γ') := by
    intro x hx
    have := strictAntiOn_Q.antitoneOn (hγ'.trans_le hx.1) (hγ'.trans_le hγ'γ) hx.2
    have := Real.exp_le_exp.2 (neg_le_neg this)
    linarith
  calc ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ'))
      ≤ ∫ _x in γ'..γ, (Real.exp (-Q γ) - Real.exp (-Q γ')) :=
        intervalIntegral.integral_mono_on hγ'γ (hcont.intervalIntegrable_of_Icc hγ'γ)
          intervalIntegrable_const hle
    _ = (γ - γ') * (Real.exp (-Q γ) - Real.exp (-Q γ')) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]

/-- **The reduction (E1) ⇐ (E2).** Write `a = e^{-Q(γ_k)}`, `b = e^{-Q(γ̄_k)}` (so `a > b`),
`A = γ_k - 1 - v_k q_k + q_k` and `Ā = A + (v_k - 1)(q_k - q̄_k)`. If `L ≥ κ (A a - Ā b)` and
(E2) `A - (v_k - 1)(q_k - q̄_k)/(a/b - 1) ≥ (γ_k - γ̄_k)/κ` hold, then `L ≥ (γ_k - γ̄_k)(a - b)`. -/
private theorem e1_of_e2 {L A d κ a b γ γ' : ℝ} (hκ : 0 < κ) (hb : 0 < b) (hab : b < a)
    (hL : κ * (A * a - (A + d) * b) ≤ L) (hE2 : (γ - γ') / κ ≤ A - d / (a / b - 1)) :
    (γ - γ') * (a - b) ≤ L := by
  have hab' : 0 < a - b := by linarith
  have hden : a / b - 1 = (a - b) / b := by field_simp
  have e : κ * (A * a - (A + d) * b) = κ * (a - b) * (A - d / (a / b - 1)) := by
    rw [hden]
    field_simp
    ring
  have h1 : (γ - γ') * (a - b) = κ * (a - b) * ((γ - γ') / κ) := by
    field_simp
  rw [e] at hL
  rw [h1]
  calc κ * (a - b) * ((γ - γ') / κ) ≤ κ * (a - b) * (A - d / (a / b - 1)) :=
        mul_le_mul_of_nonneg_left hE2 (by positivity)
    _ ≤ L := hL

/-- **Lemma 20, final assembly.** Fix the `k`-th process of an iteration with
`1 < γ̄_k < γ_k ≤ γ*`, `R(γ̄_k) = R(γ_k) + ∆_k`, `0 ≤ ∆_k ≤ ∆*` and `κ* > 0`. Let `L` be the
left side of (E1). Premises taken from other parts of the paper:

* `hAnalysis`: Analysis I–II, `L ≥ κ* (A a - Ā b)`, where `a = e^{-Q(γ_k)}`, `b = e^{-Q(γ̄_k)}`,
  `A = γ_k - 1 - v_k q_k + q_k`, `Ā = A + (v_k - 1)(q_k - q̄_k)`. It follows from Abel's
  inequality (Fact 4) with Lemma 21, `d_k(1⁺) ≥ κ*` (inequality (7)), and the integral identity
  `∫₁^{γ_k} D_k = γ_k - 1 + q_k - v_k q_k` of Main Lemma 4;
* `h22`: Lemma 22 at `p = v_k`, `LHS(E2) ≥ γ*² ∆* / κ*`.

Then `L ≥ ∫_{γ̄_k}^{γ_k} (e^{-Q(x)} - e^{-Q(γ̄_k)}) dx`, which is (E1), so the objective of
Program (P1) does not decrease in the `k`-th process. -/
private theorem lemma20_E1 {L A d κ γs Ds γ γ' D : ℝ} (hκ : 0 < κ) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hD0 : 0 ≤ D) (hD : D ≤ Ds)
    (hAnalysis : κ * (A * Real.exp (-Q γ) - (A + d) * Real.exp (-Q γ')) ≤ L)
    (h22 : γs ^ 2 * Ds / κ ≤
      A - d / (Real.exp (-Q γ) / Real.exp (-Q γ') - 1)) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤ L := by
  have hmove := sub_le_sq_mul hγ' hγ'γ.le hR
  have hE2 := e2_of_lemma22 hκ h22 (by linarith) hγ hD0 hD hmove
  have hab : Real.exp (-Q γ') < Real.exp (-Q γ) :=
    Real.exp_lt_exp.2 (neg_lt_neg (strictAntiOn_Q hγ' (hγ'.trans hγ'γ) hγ'γ))
  exact (rhsE1_le hγ' hγ'γ.le).trans (e1_of_e2 hκ (Real.exp_pos _) hab hAnalysis hE2)

/-! ### Analysis I–II: Abel's inequality and the integrals of Main Lemma 4 -/

/-- **Analysis I.** With `d` nondecreasing on `[1, γ]`, `d(1) ≥ κ ≥ 0`, and nonnegative tail
integrals of `μ` (Lemma 21), `∫₁^γ d μ ≥ κ ∫₁^γ μ`. -/
private theorem analysisI {d mu : ℝ → ℝ} {γ κ : ℝ} (hγ : 1 ≤ γ) (hd : MonotoneOn d (Icc 1 γ))
    (hκ : κ ≤ d 1) (hmu : IntegrableOn mu (Ioc 1 γ))
    (h21 : ∀ y ∈ Icc 1 γ, 0 ≤ ∫ x in y..γ, mu x) :
    κ * ∫ x in (1 : ℝ)..γ, mu x ≤ ∫ x in (1 : ℝ)..γ, d x * mu x := by
  exact le_intervalIntegral_mul_of_monotoneOn_of_tail_nonneg hγ hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ).2 hmu) h21 fun x hx =>
      hκ.trans (hd (left_mem_Icc.2 hγ) (Ioc_subset_Icc_self hx) hx.1.le)

/-- **Lemma 20, inequality (E1), from Lemmas 21 and 22 as hypotheses.** Let `κ > 0`,
`1 < γ̄ < γ ≤ γ*`, `R(γ̄) = R(γ) + ∆` and `0 ≤ ∆ ≤ ∆*`. Let `d`, `D`, `D̄ : ℝ → ℝ` with `d`
nondecreasing on `[1, γ]` and `κ ≤ d(1)`, `D` and `D̄` integrable on `(1, γ]` with
`∫₁^γ D = γ - 1 + q - v q` and `∫₁^γ D̄ = γ - 1 + q̄ - v q̄` for real `v`, `q`, `q̄`. Assume the
tails `0 ≤ ∫_y^γ (D(x) e^{-Q(γ)} - D̄(x) e^{-Q(γ̄)}) dx` for every `y ∈ [1, γ]` (Lemma 21) and
`γ*² ∆* / κ ≤ (γ - 1 + q - v q) - (v - 1)(q - q̄) / (e^{-Q(γ)} / e^{-Q(γ̄)} - 1)` (Lemma 22 at
`p = v`). Then

`∫_{γ̄}^{γ} (e^{-Q(x)} - e^{-Q(γ̄)}) dx ≤ ∫₁^{γ} d(x) (D(x) e^{-Q(γ)} - D̄(x) e^{-Q(γ̄)}) dx`.

Source: Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing*,
arXiv:1811.00763v1, §5.5, proof of Lemma 20, inequality (E1). In the paper `D = D_k` and `D̄ = D̄_k`
are buyer `k`'s virtual-value CDFs before and after DIMINISH, `d = d_k` is the product of the other
buyers' virtual CDFs, the bound on `d` is inequality (7) at the right limit `d_k(1⁺)`, and the two
integrals and both inequalities are proved there; here all of them are hypotheses on arbitrary
functions, and the endpoint value `d(1)` is used. This is (E1) for one process of one iteration. The
paper's reduction of Lemma 20 (the objective of Program (P1) does not decrease) to (E1), and the
other processes, are not formalized here. -/
theorem lemma20_E1_of_lemmas {d Dk Dk' : ℝ → ℝ} {κ γs Ds γ γ' D v q q' : ℝ} (hκ : 0 < κ)
    (hγ' : 1 < γ') (hγ'γ : γ' < γ) (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hD0 : 0 ≤ D)
    (hDs : D ≤ Ds) (hd : MonotoneOn d (Icc 1 γ)) (hdκ : κ ≤ d 1)
    (hDki : IntegrableOn Dk (Ioc 1 γ)) (hDki' : IntegrableOn Dk' (Ioc 1 γ))
    (hD : ∫ x in (1 : ℝ)..γ, Dk x = γ - 1 + q - v * q)
    (hD' : ∫ x in (1 : ℝ)..γ, Dk' x = γ - 1 + q' - v * q')
    (h21 : ∀ y ∈ Icc 1 γ,
      0 ≤ ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')))
    (h22 : γs ^ 2 * Ds / κ ≤ (γ - 1 + q - v * q) -
      (v - 1) * (q - q') / (Real.exp (-Q γ) / Real.exp (-Q γ') - 1)) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, d x * (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')) := by
  have h1γ : (1 : ℝ) ≤ γ := (hγ'.trans hγ'γ).le
  have hmu : IntegrableOn (fun x => Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ'))
      (Ioc 1 γ) := (hDki.mul_const _).sub (hDki'.mul_const _)
  have hI := analysisI h1γ hd hdκ hmu h21
  have hii : IntervalIntegrable Dk volume 1 γ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h1γ).2 hDki
  have hii' : IntervalIntegrable Dk' volume 1 γ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h1γ).2 hDki'
  have hII : ∫ x in (1 : ℝ)..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')) =
      (γ - 1 + q - v * q) * Real.exp (-Q γ) -
        ((γ - 1 + q - v * q) + (v - 1) * (q - q')) * Real.exp (-Q γ') := by
    rw [intervalIntegral.integral_sub (hii.mul_const _) (hii'.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hD, hD']
    ring
  rw [hII] at hI
  exact lemma20_E1 hκ hγ' hγ'γ hγ hR hD0 hDs hI h22

/-- **Lemma 20, inequality (E1), with Lemma 22 proved.** Let `1 < v* ≤ v ≤ γ*`, `1 < γ̄ < γ ≤ γ*`,
`R(γ̄) = R(γ) + ∆`, `0 ≤ ∆ ≤ ∆*` with `∆* = (v* - 1) / (3 γ*²) · κ · δ*`, `0 < κ ≤ 1`,
`0 < δ* ≤ 1/2`, and `q ∈ [0, 1)` with `R(γ) + ln(1 + v q / (1 - q)) ≤ R(v) - δ*`; let
`1 - q̄ = diminishCDF ∆ v (1 - q)`. Let `d`, `D`, `D̄` satisfy the hypotheses of
`lemma20_E1_of_lemmas` other than Lemma 22: `d` nondecreasing on `[1, γ]` with `κ ≤ d(1)`, `D` and
`D̄` integrable on `(1, γ]` with `∫₁^γ D = γ - 1 + q - v q` and `∫₁^γ D̄ = γ - 1 + q̄ - v q̄`, and
the Lemma 21 tails. Then

`∫_{γ̄}^{γ} (e^{-Q(x)} - e^{-Q(γ̄)}) dx ≤ ∫₁^{γ} d(x) (D(x) e^{-Q(γ)} - D̄(x) e^{-Q(γ̄)}) dx`.

Lemma 22 at `p = v` is proved by `le_slack_of_diminish`.

Source: Jin, Lu, Qi, Tang and Xiao, *Tight
approximation ratio of anonymous pricing*, arXiv:1811.00763v1, §5.5, proof of Lemma 20, inequality
(E1). In the paper `v` and `q` are buyer `k`'s monopoly price and quantile, `v*`, `γ*`, `δ*`, `κ*`
and `∆*` are the fixed parameters of Algorithm 1 (Lemma 13), `q̄` is the monopoly quantile after
DIMINISH, and the single-buyer slack at `v` is derived from the total-potential slack of Main Lemma
2; here these are hypotheses, and `κ` is any number in `(0, 1]` with `κ ≤ d(1)`. This is (E1) for
one process of one iteration. The paper's reduction of Lemma 20 (the objective of Program (P1) does
not decrease) to (E1), and the other processes, are not formalized here. -/
theorem lemma20_E1_integrated {d Dk Dk' : ℝ → ℝ} {κ γs Ds δs vs γ γ' D v q q' : ℝ}
    (hvs : 1 < vs) (hvv : vs ≤ v) (hvγs : v ≤ γs) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hD0 : 0 ≤ D) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hq' : 1 - q' = diminishCDF D v (1 - q))
    (hslack : R γ + Real.log (1 + v * q / (1 - q)) ≤ R v - δs)
    (hd : MonotoneOn d (Icc 1 γ)) (hdκ : κ ≤ d 1)
    (hDki : IntegrableOn Dk (Ioc 1 γ)) (hDki' : IntegrableOn Dk' (Ioc 1 γ))
    (hD : ∫ x in (1 : ℝ)..γ, Dk x = γ - 1 + q - v * q)
    (hD' : ∫ x in (1 : ℝ)..γ, Dk' x = γ - 1 + q' - v * q')
    (h21 : ∀ y ∈ Icc 1 γ,
      0 ≤ ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ'))) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, d x * (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')) := by
  have hv0 : 0 < v := by linarith
  have hq'' : 1 - q' =
      v * (1 - q) / (v * Real.exp (-D) + (v - 1) * (1 - q) * (1 - Real.exp (-D))) := by
    rw [hq', diminishCDF]
  have h22 : γs ^ 2 * Ds / κ ≤ (γ - 1 + q - v * q) -
      (v - 1) * (q - q') / (Real.exp (-Q γ) / Real.exp (-Q γ') - 1) := by
    have h := le_slack_of_diminish (F := fun _ => 1 - q) (F' := fun _ => 1 - q') hvs hvv hvγs hγ'
      hγ'γ hγ hR hDs hδ0 hδ1 hκ0 hκ1 hDs_def (show (0 : ℝ) < 1 - q by linarith)
      (show 1 - q ≤ 1 by linarith) hq''
      (by rw [pricingPotential_eq_log]; simpa only [sub_sub_cancel] using hslack)
    have hexp : Real.exp (Q γ' - Q γ) = Real.exp (-Q γ) / Real.exp (-Q γ') := by
      rw [← Real.exp_sub]
      ring_nf
    rw [hexp] at h
    have h1 : γ - (1 - q + v * (1 - (1 - q))) = γ - 1 + q - v * q := by ring
    have h2 : (1 - q') - (1 - q) = q - q' := by ring
    rwa [h1, h2] at h
  exact lemma20_E1_of_lemmas hκ0 hγ' hγ'γ hγ hR hD0 hDs hd hdκ hDki hDki' hD hD' h21 h22

/-! ### Buyers given by revenue curves -/

/-- **Lemma 21 with its inequality (8) premise discharged by Lemma 22.** -/
private theorem lemma21_with_lemma22 {Dk Dk' : ℝ → ℝ} {γs Ds δs κ vs γ γ' D u' φu Fu : ℝ}
    (hvs : 1 < vs) (hγ' : 1 < γ') (hγ : γ ≤ γs) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hu' : 1 < u') (hu'γ' : u' ≤ γ') (hγ'γ : γ' < γ)
    (hR : R γ' = R γ + D) (hφu1 : 1 ≤ φu) (hφuu' : φu ≤ u')
    (hFu0 : 0 < Fu) (hFu1 : Fu ≤ 1) (hpot_u : pricingPotential (fun _ => Fu) u' ≤ D)
    (hDk_mono : MonotoneOn Dk (Icc φu γ))
    (hDki : IntegrableOn Dk (Ioc 1 γ)) (hDki' : IntegrableOn Dk' (Ioc 1 γ))
    (hDk'_le : ∀ x ∈ Ioo φu γ, Dk' x ≤ 1)
    (hML4_u : ∫ x in φu..γ, (1 - Dk x) ≤ (u' - φu) * (1 - Fu))
    (hlower : ∀ y ∈ Ico 1 φu,
      ∃ (p φ' Fp Fp' : ℝ),
        vs ≤ p ∧ p ≤ γ' ∧ y ≤ φ' ∧ φ' ≤ γ ∧ 0 < Fp ∧ Fp ≤ 1 ∧
        Fp' = p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))) ∧
        (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, Dk x ∧
        (∀ x ∈ Ioo y φ', Dk' x ≤ Fp') ∧
        ∫ x in φ'..γ, Dk' x ≤ (γ - φ') - (p - φ') * (1 - Fp') ∧
        R γ + Real.log (1 + p * (1 - Fp) / Fp) ≤ R p - δs) :
    ∀ y ∈ Icc 1 γ,
      0 ≤ ∫ x in y..γ, (Dk x * Real.exp (-Q γ) - Dk' x * Real.exp (-Q γ')) := by
  refine integral_update_tail_nonneg hu' hu'γ' hγ'γ hR hφu1 hφuu' hFu0 hFu1 hpot_u hDk_mono hDki
    hDki' hDk'_le hML4_u fun y hy => ?_
  obtain ⟨p, φ', Fp, Fp', hvp, hpγ', hyφ', hφ'γ, hFp0, hFp1, hFp', h1, h2, h3, hsl⟩ := hlower y hy
  have h8 := le_slack_of_diminish (F := fun _ => Fp) (F' := fun _ => Fp') hvs hvp
    (hpγ'.trans (hγ'γ.le.trans hγ)) hγ' hγ'γ hγ hR hDs hδ0 hδ1 hκ0 hκ1 hDs_def hFp0 hFp1 hFp'
    (by rw [pricingPotential_eq_log]; exact hsl)
  have hpos : 0 ≤ γs ^ 2 * Ds / κ := by
    have hD0 : 0 ≤ Ds := by
      rw [hDs_def]
      have : 0 < vs - 1 := by linarith
      positivity
    positivity
  refine ⟨p, φ', Fp, Fp', hvs.trans_le hvp, hpγ', hyφ', hφ'γ, hFp0, hFp1, hFp', h1, h2, h3, ?_⟩
  rw [← mul_div_assoc]
  linarith

/-- **Lemma 20, inequality (E1), for buyers given by revenue curves.** The other buyers `i ∈ s`
have revenue curves `ρ i` with `virtualCDF (ρ i) 1 = 1 - q_i°`, `q_i° ≤ q_i* ≤ 1`, and
`κ ≤ ∏_{i ∈ s} (1 - q_i*)` (a lower bound on the product). Buyer `k` has curves `r` before and `r̄`
after the process, continuous and concave on `[0, 1]` with `r(0) = r̄(0) = 0`, maximized on `[0, 1]`
at `q ∈ [0, 1)` and `q̄ ∈ [0, 1]`, with `r(q) = v q` and `r̄(q̄) = v q̄`, right slopes at least `1`
on `(0, q)` and on `(0, q̄)` and at most `γ` on `(0, 1)`, and `1 - q̄ = diminishCDF ∆ v (1 - q)`.
With the iteration data of `lemma20_E1_integrated` and the Lemma 21 tails for `D = virtualCDF r` and
`D̄ = virtualCDF r̄`, (E1) holds for `d = ∏_{i ∈ s} virtualCDF (ρ i)`:

`∫_{γ̄}^{γ} (e^{-Q(x)} - e^{-Q(γ̄)}) dx ≤ ∫₁^{γ} d(x) (D(x) e^{-Q(γ)} - D̄(x) e^{-Q(γ̄)}) dx`.

The Main Lemma 4 integrals (`integral_virtualLaw_real_Iio_eq`), the monotonicity of `d` and
`κ ≤ d(1)` are proved.

Source: Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous
pricing*, arXiv:1811.00763v1, §5.5, proof of Lemma 20, inequality (E1). In the paper `r̄` is
constructed by DIMINISH and its concavity, constraint (C1) and monopoly price are Lemmas 18, 19 and
16.2; here they, and the Lemma 21 tails, are hypotheses. This is (E1) for one process of one
iteration. The paper's reduction of Lemma 20 (the objective of Program (P1) does not decrease) to
(E1), and the other processes, are not formalized here. -/
theorem lemma20_E1_curves {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) {qo qs : ι → ℝ}
    {r r' : ℝ → ℝ} {κ γs Ds δs vs γ γ' D v q q' : ℝ}
    -- the iteration data
    (hvs : 1 < vs) (hvv : vs ≤ v) (hvγs : v ≤ γs) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hD0 : 0 ≤ D) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hslack : R γ + Real.log (1 + v * q / (1 - q)) ≤ R v - δs)
    -- the other buyers
    (hρ1 : ∀ i ∈ s, virtualCDF (ρ i) 1 = 1 - qo i)
    (hqos : ∀ i ∈ s, qo i ≤ qs i) (hqs1 : ∀ i ∈ s, qs i ≤ 1) (hκ : κ ≤ ∏ i ∈ s, (1 - qs i))
    -- buyer `k` before the process
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hq : q ∈ Ico (0 : ℝ) 1) (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r q) (hrv : r q = v * q)
    (hC1 : ∀ u ∈ Ioo 0 q, 1 ≤ rightSlope r u) (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ)
    -- buyer `k` after the process
    (hr' : ConcaveOn ℝ (Icc 0 1) r') (hc' : ContinuousOn r' (Icc 0 1)) (hr0' : r' 0 = 0)
    (hq'm : q' ∈ Icc (0 : ℝ) 1) (hmax' : ∀ x ∈ Icc (0 : ℝ) 1, r' x ≤ r' q')
    (hrv' : r' q' = v * q') (hC1' : ∀ u ∈ Ioo 0 q', 1 ≤ rightSlope r' u)
    (htop' : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r' u ≤ γ)
    (hq' : 1 - q' = diminishCDF D v (1 - q))
    -- Lemma 21
    (h21 : ∀ y ∈ Icc 1 γ, 0 ≤ ∫ x in y..γ,
      (virtualCDF r x * Real.exp (-Q γ) - virtualCDF r' x * Real.exp (-Q γ'))) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) - virtualCDF r' x * Real.exp (-Q γ')) := by
  have h1γ : (1 : ℝ) ≤ γ := (hγ'.trans hγ'γ).le
  obtain ⟨hDi, hDint⟩ :=
    integral_virtualLaw_real_Iio_eq hr hc hr0 ⟨hq.1, hq.2.le⟩ hmax hrv hC1 h1γ htop
  obtain ⟨hDi', hDint'⟩ :=
    integral_virtualLaw_real_Iio_eq hr' hc' hr0' hq'm hmax' hrv' hC1' h1γ htop'
  have hd : MonotoneOn (fun x => ∏ i ∈ s, virtualCDF (ρ i) x) (Icc 1 γ) :=
    (monotone_prod s (fun i _ => virtualCDF_nonneg (ρ i))
      (fun i _ => virtualCDF_monotone (ρ i))).monotoneOn _
  have hdκ : κ ≤ ∏ i ∈ s, virtualCDF (ρ i) 1 := by
    rw [Finset.prod_congr rfl hρ1]
    refine hκ.trans ?_
    exact Finset.prod_le_prod₀ (fun i hi => by linarith [hqs1 i hi, hqos i hi])
      (fun i hi => by linarith [hqos i hi])
  exact lemma20_E1_integrated hvs hvv hvγs hγ' hγ'γ hγ hR hD0 hDs hδ0 hδ1 hκ0 hκ1 hDs_def
    hq.1 hq.2 hq' hslack hd hdκ hDi hDi' hDint hDint' h21

/-- **Lemma 20, inequality (E1), for buyers given by revenue curves, with Lemmas 21 and 22
proved.** Under the hypotheses of `lemma20_E1_curves` without the Lemma 21 tails, assume instead: a
price `ū` with `1 < ū ≤ γ̄`, a cutoff `φ ∈ [1, ū]` and a value `F ∈ (0, 1]` with
`ln(1 + ū (1 - F) / F) ≤ ∆` and `∫_φ^γ (1 - D) ≤ (ū - φ)(1 - F)`, and for every `y ∈ [1, φ)` a price
`p ∈ [v*, γ̄]`, a point `φ' ∈ [y, γ]` and values `F_p ∈ (0, 1]`,
`F̄_p = p F_p / (p e^{-∆} + (p - 1) F_p (1 - e^{-∆}))` with `(γ - y) - (p - y)(1 - F_p) ≤ ∫_y^γ D`,
`D̄ ≤ F̄_p` on `(y, φ')`, `∫_{φ'}^γ D̄ ≤ (γ - φ') - (p - φ')(1 - F̄_p)` and
`R(γ) + ln(1 + p (1 - F_p) / F_p) ≤ R(p) - δ*`, where `D = virtualCDF r` and `D̄ = virtualCDF r̄`.
Then, for `d = ∏_{i ∈ s} virtualCDF (ρ i)`,

`∫_{γ̄}^{γ} (e^{-Q(x)} - e^{-Q(γ̄)}) dx ≤ ∫₁^{γ} d(x) (D(x) e^{-Q(γ)} - D̄(x) e^{-Q(γ̄)}) dx`.

The Lemma 21 tails are proved by `integral_update_tail_nonneg`, with inequality (8) at each `p` from
`le_slack_of_diminish`.

Source: Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous
pricing*, arXiv:1811.00763v1, §5.5, proof of Lemma 20, inequality (E1). The data above are those of
the proof of Lemma 21 (Appendix I): there they are derived from DIMINISH (Lemma 16, `ū` the new
support top) and Main Lemma 4; here they are hypotheses, as are the properties of `r̄` listed in
`lemma20_E1_curves`. This is (E1) for one process of one iteration. The paper's reduction of Lemma
20 (the objective of Program (P1) does not decrease) to (E1), and the other processes, are not
formalized here. -/
theorem lemma20_E1_curves_full {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) {qo qs : ι → ℝ}
    {r r' : ℝ → ℝ} {κ γs Ds δs vs γ γ' D v q q' u' φu Fu : ℝ}
    (hvs : 1 < vs) (hvv : vs ≤ v) (hvγs : v ≤ γs) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hD0 : 0 ≤ D) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hslack : R γ + Real.log (1 + v * q / (1 - q)) ≤ R v - δs)
    (hρ1 : ∀ i ∈ s, virtualCDF (ρ i) 1 = 1 - qo i)
    (hqos : ∀ i ∈ s, qo i ≤ qs i) (hqs1 : ∀ i ∈ s, qs i ≤ 1) (hκ : κ ≤ ∏ i ∈ s, (1 - qs i))
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hq : q ∈ Ico (0 : ℝ) 1) (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r q) (hrv : r q = v * q)
    (hC1 : ∀ u ∈ Ioo 0 q, 1 ≤ rightSlope r u) (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ)
    (hr' : ConcaveOn ℝ (Icc 0 1) r') (hc' : ContinuousOn r' (Icc 0 1)) (hr0' : r' 0 = 0)
    (hq'm : q' ∈ Icc (0 : ℝ) 1) (hmax' : ∀ x ∈ Icc (0 : ℝ) 1, r' x ≤ r' q')
    (hrv' : r' q' = v * q') (hC1' : ∀ u ∈ Ioo 0 q', 1 ≤ rightSlope r' u)
    (htop' : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r' u ≤ γ)
    (hq' : 1 - q' = diminishCDF D v (1 - q))
    (hu' : 1 < u') (hu'γ' : u' ≤ γ') (hφu1 : 1 ≤ φu) (hφuu' : φu ≤ u')
    (hFu0 : 0 < Fu) (hFu1 : Fu ≤ 1) (hpot_u : pricingPotential (fun _ => Fu) u' ≤ D)
    (hML4_u : ∫ x in φu..γ, (1 - virtualCDF r x) ≤ (u' - φu) * (1 - Fu))
    (hlower : ∀ y ∈ Ico 1 φu,
      ∃ (p φ' Fp Fp' : ℝ),
        vs ≤ p ∧ p ≤ γ' ∧ y ≤ φ' ∧ φ' ≤ γ ∧ 0 < Fp ∧ Fp ≤ 1 ∧
        Fp' = p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))) ∧
        (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x ∧
        (∀ x ∈ Ioo y φ', virtualCDF r' x ≤ Fp') ∧
        ∫ x in φ'..γ, virtualCDF r' x ≤ (γ - φ') - (p - φ') * (1 - Fp') ∧
        R γ + Real.log (1 + p * (1 - Fp) / Fp) ≤ R p - δs) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) - virtualCDF r' x * Real.exp (-Q γ')) := by
  have h1γ : (1 : ℝ) ≤ γ := (hγ'.trans hγ'γ).le
  obtain ⟨hDi, -⟩ := integral_virtualLaw_real_Iio_eq hr hc hr0 ⟨hq.1, hq.2.le⟩ hmax hrv hC1 h1γ htop
  obtain ⟨hDi', -⟩ := integral_virtualLaw_real_Iio_eq hr' hc' hr0' hq'm hmax' hrv' hC1' h1γ htop'
  have h21 := lemma21_with_lemma22 (Dk := virtualCDF r) (Dk' := virtualCDF r') hvs hγ' hγ hDs
    hδ0 hδ1 hκ0 hκ1 hDs_def hu' hu'γ' hγ'γ hR hφu1 hφuu' hFu0 hFu1 hpot_u
    ((virtualCDF_monotone r).monotoneOn _) hDi hDi' (fun x _ => measureReal_le_one) hML4_u
    hlower
  exact lemma20_E1_curves s ρ hvs hvv hvγs hγ' hγ'γ hγ hR hD0 hDs hδ0 hδ1 hκ0 hκ1 hDs_def hslack
    hρ1 hqos hqs1 hκ hr hc hr0 hq hmax hrv hC1 htop hr' hc' hr0' hq'm hmax' hrv' hC1' htop'
    hq' h21

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
