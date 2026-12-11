/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/ResToImagAxis.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.ImaginaryAxis`; adapted the proofs to the current Mathlib API; kept a single name
`Function.resToImagAxis` for the restriction map and renamed lemmas to Mathlib conventions;
added the point `axisPt` of the imaginary axis and its lemmas.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.Identities
public import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Generators
public import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Helpers

/-!
# Polynomial decay on the imaginary axis

This file studies the restriction of functions `F : ℍ → ℂ` to the positive imaginary axis
`t ↦ F (I * t)` and proves polynomial decay results from exponential bounds at `atImInfty`.

## Main definitions
* `Function.resToImagAxis`
* `ResToImagAxis.Real`, `ResToImagAxis.Pos`, `ResToImagAxis.EventuallyPos`
* `axisPt`: the point `it` of the upper half-plane, for `t > 0`

## Main statements
* `tendsto_rpow_mul_resToImagAxis_of_isBigO_exp`
* `tendsto_rpow_mul_resToImagAxis_of_fourier_shift`
* `resToImagAxis_eq_axisPt`: `F.resToImagAxis t = F (axisPt t ht)`
* `S_smul_axisPt`: `S • it = i / t`
-/


open MathlibExt.SlashGenerators

open scoped Real Topology Manifold ModularForm MatrixGroups

open UpperHalfPlane hiding I
open Real Complex CongruenceSubgroup ModularGroup Filter Asymptotics


namespace Function

/--
Restrict a function `F : ℍ → ℂ` to the positive imaginary axis, i.e. `t ↦ F (I * t)`.
If $t \le 0$, then `F (I * t)` is not defined, and we return `0` in that case.
It lives in the root namespace `Function` so that it can be written `F.resToImagAxis` for a
function `F : ℍ → ℂ`.
-/
@[expose] public noncomputable def resToImagAxis (F : ℍ → ℂ) : ℝ → ℂ :=
  fun t => if ht : 0 < t then F ⟨(I * t), by simp [ht]⟩ else 0

/--
If `F` is continuous on `ℍ`, then its restriction to the imaginary axis is continuous on `Ioi 0`.
-/
public lemma continuousOn_resToImagAxis_Ioi_of {F : ℍ → ℂ} (hF : Continuous F) :
    ContinuousOn F.resToImagAxis (Set.Ioi (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let z : Set.Ioi (0 : ℝ) → UpperHalfPlane := fun t =>
    ⟨(Complex.I : ℂ) * (t : ℝ), by
      have ht : (0 : ℝ) < (t : ℝ) := t.property
      simpa [Complex.mul_im] using ht⟩
  refine (hF.comp (by fun_prop : Continuous z)).congr fun t => ?_
  have ht : (0 : ℝ) < (t : ℝ) := t.property
  simp [Function.resToImagAxis, z, ht]

/-- A variant of `continuousOn_resToImagAxis_Ioi_of` on the closed ray `Ici 1`. -/
public lemma continuousOn_resToImagAxis_Ici_one_of {F : ℍ → ℂ} (hF : Continuous F) :
    ContinuousOn F.resToImagAxis (Set.Ici (1 : ℝ)) := by
  refine (continuousOn_resToImagAxis_Ioi_of hF).mono fun _ ht => by
    simpa [Set.mem_Ioi] using lt_of_lt_of_le zero_lt_one ht

/-- If `F z → l` as `im z → ∞`, then `F (I * t) → l` as `t → ∞`. -/
public lemma tendsto_resToImagAxis_atImInfty (F : ℍ → ℂ) (l : ℂ)
    (hF : Tendsto F UpperHalfPlane.atImInfty (𝓝 l)) :
    Tendsto (fun t : ℝ => F.resToImagAxis t) atTop (𝓝 l) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  rcases (eventually_atImInfty).1 (by
    simpa [Metric.ball] using hF.eventually (Metric.ball_mem_nhds l hε)) with ⟨A, hA⟩
  refine (eventually_atTop.2 ⟨max A 1, ?_⟩)
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans ht)
  have hAt : A ≤ t := (le_max_left _ _).trans ht
  simpa [Function.resToImagAxis, ht0] using hA ⟨Complex.I * t, by simp [ht0]⟩
    (by simpa using hAt)

@[grind =] lemma resToImagAxis_im_add (F G : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    ((F + G).resToImagAxis t).im = (F.resToImagAxis t).im + (G.resToImagAxis t).im := by
  simp [Function.resToImagAxis, ht]

@[grind =] lemma resToImagAxis_im_mul (F G : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    ((F * G).resToImagAxis t).im =
      (F.resToImagAxis t).re * (G.resToImagAxis t).im +
        (F.resToImagAxis t).im * (G.resToImagAxis t).re := by
  simp [Function.resToImagAxis, ht, mul_im]

@[grind =] lemma resToImagAxis_im_smul (c : ℝ) (F : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    ((c • F).resToImagAxis t).im = c * (F.resToImagAxis t).im := by
  simp [Function.resToImagAxis, ht]

@[grind =] lemma resToImagAxis_re_add (F G : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    ((F + G).resToImagAxis t).re = (F.resToImagAxis t).re + (G.resToImagAxis t).re := by
  simp [Function.resToImagAxis, ht]

end Function

namespace MathlibExt.ImaginaryAxis

/--
Function $F : \mathbb{H} \to \mathbb{C}$ whose restriction to the imaginary axis is real-valued,
i.e. imaginary part is zero.
-/
@[expose] public noncomputable def ResToImagAxis.Real (F : ℍ → ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → (F.resToImagAxis t).im = 0

/--
Function $F : \mathbb{H} \to \mathbb{C}$ is real and positive on the imaginary axis.
-/
@[expose] public noncomputable def ResToImagAxis.Pos (F : ℍ → ℂ) : Prop :=
  ResToImagAxis.Real F ∧ ∀ t : ℝ, 0 < t → 0 < (F.resToImagAxis t).re

/--
Function $F : \mathbb{H} \to \mathbb{C}$ whose restriction to the imaginary axis is eventually
positive, i.e. there exists $t_0 > 0$ such that for all $t \ge t_0$, $F(it)$ is real and positive.
-/
@[expose] public noncomputable def ResToImagAxis.EventuallyPos (F : ℍ → ℂ) : Prop :=
  ResToImagAxis.Real F ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → 0 < (F.resToImagAxis t).re

/--
If `F` is complex-differentiable on `ℍ`, then `t ↦ F (I * t)` is real-differentiable for `t > 0`.
-/
public theorem differentiableAt_resToImagAxis (F : ℍ → ℂ) (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ F.resToImagAxis t := by
  have hd := hF ⟨Complex.I * t, by norm_num [Complex.I_re, ht]⟩
  rw [mdifferentiableAt_iff] at hd
  obtain ⟨f', hf'⟩ := hd
  have hres : DifferentiableAt ℝ (F ∘ ofComplex) (Complex.I * t) :=
    ⟨f'.restrictScalars ℝ, .of_isLittleO hf'.isLittleO⟩
  refine (hres.comp t (ofRealCLM.differentiableAt.const_mul Complex.I)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  simp [Function.resToImagAxis, hu, ofComplex_apply_of_im_pos]

/--
Restriction and slash action under `S`: for `t > 0`,
$(F |_k S)(it) = i^{-k} t^{-k} F(i/t)$, i.e.
`(F ∣[k] S).resToImagAxis t = I ^ (-k) * t ^ (-k) * F.resToImagAxis (1 / t)`.
-/
public theorem resToImagAxis_slash_S (F : ℍ → ℂ) (k : ℤ) {t : ℝ} (ht : 0 < t) :
    (F ∣[k] S).resToImagAxis t = (Complex.I) ^ (-k) * t ^ (-k) * F.resToImagAxis (1 / t) := by
  have ht' : 0 < (1 / t : ℝ) := one_div_pos.2 ht
  set z : ℍ := ⟨I * t, by simp [ht]⟩
  set z' : ℍ := ⟨I * (1 / t : ℝ), by simpa [ht']⟩
  have h : mk (-z)⁻¹ z.im_inv_neg_coe_pos = z' := by
    ext1
    simp [z, z', Complex.ofReal_inv, mul_comm]
  simp [Function.resToImagAxis, ht, SlashInvariantForm.slash_S_apply,
    mul_zpow I (t : ℂ) (-k), mul_assoc, mul_comm]

/-- The property `ResToImagAxis.Real` is closed under addition. -/
public theorem ResToImagAxis.Real.add {F G : ℍ → ℂ} (hF : ResToImagAxis.Real F)
    (hG : ResToImagAxis.Real G) : ResToImagAxis.Real (F + G) := by
  intro t ht
  grind [hF t ht, hG t ht]

/-- The property `ResToImagAxis.Real` is closed under multiplication. -/
public theorem ResToImagAxis.Real.mul {F G : ℍ → ℂ} (hF : ResToImagAxis.Real F)
    (hG : ResToImagAxis.Real G) : ResToImagAxis.Real (F * G) := by
  intro t ht
  grind [hF t ht, hG t ht]

/-- The property `ResToImagAxis.Real` is closed under real scalar multiplication. -/
public theorem ResToImagAxis.Real.smul {F : ℍ → ℂ} {c : ℝ} (hF : ResToImagAxis.Real F) :
    ResToImagAxis.Real (c • F) := by
  intro t ht
  grind [hF t ht]

/-- The property `ResToImagAxis.Real` is closed under negation. -/
public theorem ResToImagAxis.Real.neg {F : ℍ → ℂ} (hF : ResToImagAxis.Real F) :
    ResToImagAxis.Real (-F) := fun t ht => by
  simpa [Function.resToImagAxis, ht] using hF t ht

/-- The property `ResToImagAxis.Real` is closed under subtraction. -/
public theorem ResToImagAxis.Real.sub {F G : ℍ → ℂ} (hF : ResToImagAxis.Real F)
    (hG : ResToImagAxis.Real G) : ResToImagAxis.Real (F - G) := by
  simpa [sub_eq_add_neg] using ResToImagAxis.Real.add hF (ResToImagAxis.Real.neg hG)

/-- The property `ResToImagAxis.Pos` is closed under addition. -/
public theorem ResToImagAxis.Pos.add {F G : ℍ → ℂ} (hF : ResToImagAxis.Pos F)
    (hG : ResToImagAxis.Pos G) : ResToImagAxis.Pos (F + G) := by
  refine ⟨Real.add hF.1 hG.1, fun t ht => by grind [hF.2 t ht, hG.2 t ht]⟩

/-- The property `ResToImagAxis.Pos` is closed under multiplication. -/
public theorem ResToImagAxis.Pos.mul {F G : ℍ → ℂ} (hF : ResToImagAxis.Pos F)
    (hG : ResToImagAxis.Pos G) : ResToImagAxis.Pos (F * G) := by
  refine ⟨Real.mul hF.1 hG.1, fun t ht ↦ ?_⟩
  have hFreal := hF.1 t ht
  have hGreal := hG.1 t ht
  have hFpos := hF.2 t ht
  have hGpos := hG.2 t ht
  simp [Function.resToImagAxis, ht] at hFreal hGreal hFpos hGpos
  simpa [Function.resToImagAxis, ht, mul_re, hFreal, hGreal] using
    mul_pos hFpos hGpos

/-- The property `ResToImagAxis.Pos` is closed under positive scalar multiplication. -/
public theorem ResToImagAxis.Pos.smul {F : ℍ → ℂ} {c : ℝ} (hF : ResToImagAxis.Pos F)
    (hc : 0 < c) : ResToImagAxis.Pos (c • F) := by
  refine ⟨Real.smul hF.1, fun t ht ↦ ?_⟩
  have hF' : 0 < (F.resToImagAxis t).re := by simpa [Function.resToImagAxis, ht] using hF.2 t ht
  simpa [Function.resToImagAxis, ht] using mul_pos hc hF'

/-- The property `ResToImagAxis.EventuallyPos` is closed under addition. -/
public theorem ResToImagAxis.EventuallyPos.add {F G : ℍ → ℂ}
    (hF : ResToImagAxis.EventuallyPos F) (hG : ResToImagAxis.EventuallyPos G) :
    ResToImagAxis.EventuallyPos (F + G) := by
  rcases hF with ⟨hFreal, ⟨tF, hF0, hFpos⟩⟩
  rcases hG with ⟨hGreal, ⟨tG, hG0, hGpos⟩⟩
  refine ⟨ResToImagAxis.Real.add hFreal hGreal, ⟨max tF tG, by positivity, fun t ht => ?_⟩⟩
  have htpos : 0 < t := lt_of_lt_of_le hF0 ((le_max_left _ _).trans ht)
  rw [Function.resToImagAxis_re_add (F := F) (G := G) (t := t) htpos]
  exact add_pos (hFpos t ((le_max_left _ _).trans ht)) (hGpos t ((le_max_right _ _).trans ht))

/--
If `F : ℍ → ℂ` is `O(exp(-c * im τ))` at `atImInfty` for some `c > 0`, then
the restriction to the imaginary axis `t ↦ F(it)` is `O(exp(-c * t))` at `atTop`.
-/
public lemma isBigO_resToImagAxis_of_isBigO_atImInfty {F : ℍ → ℂ} {c : ℝ}
    (hF : F =O[atImInfty] fun τ => Real.exp (-c * τ.im)) :
    F.resToImagAxis =O[atTop] fun t => Real.exp (-c * t) := by
  rw [Asymptotics.isBigO_iff] at hF ⊢
  rcases hF with ⟨C, hC⟩
  rcases (eventually_atImInfty).1 hC with ⟨A, hA⟩
  refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max A 1)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_of_max_le_right ht)
  simpa [Function.resToImagAxis, ht_pos] using
    hA ⟨Complex.I * t, by simp [ht_pos]⟩ (by simpa using le_of_max_le_left ht)

/--
The analytic kernel: if `g : ℝ → ℂ` is eventually bounded by `C * exp(-b * t)` for some
`b > 0`, then `t^s * g(t) → 0` as `t → ∞` for any real power `s`.

This follows from the fact that `t^s * exp(-b * t) → 0` (mathlib's
`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`) combined with the big-O transfer lemma.
-/
public lemma tendsto_rpow_mul_of_isBigO_exp {g : ℝ → ℂ} {s b : ℝ} (hb : 0 < b)
    (hg : g =O[atTop] fun t => rexp (-b * t)) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ (s : ℂ) * g t) atTop (𝓝 0) := by
  refine ((isBigO_refl _ _).mul (Complex.isBigO_ofReal_right.mpr hg)).trans_tendsto ?_
  refine (tendsto_ofReal_iff.mpr (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]

/--
If `F : ℍ → ℂ` is `O(exp(-c * im τ))` at `atImInfty` for some `c > 0`, then
`t^s * F(it) → 0` as `t → ∞` for any real power `s`.
-/
public theorem tendsto_rpow_mul_resToImagAxis_of_isBigO_exp {F : ℍ → ℂ} {c : ℝ} (hc : 0 < c)
    (hF : F =O[atImInfty] fun τ => rexp (-c * τ.im)) (s : ℝ) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ (s : ℂ) * F.resToImagAxis t) atTop (𝓝 0) :=
  tendsto_rpow_mul_of_isBigO_exp hc (isBigO_resToImagAxis_of_isBigO_atImInfty hF)

/-- Real part of `2π i (m + n₀) z` is `-2π (m + n₀) im z`. -/
private lemma fourier_shift_re (m n₀ : ℕ) (z : ℍ) :
    (2 * π * I * ((m + n₀ : ℕ) : ℂ) * z).re = -(2 * π) * (m + n₀) * z.im := by
  simp only [Nat.cast_add, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
    Complex.I_re, mul_im, zero_mul, add_zero, Complex.I_im, mul_one, sub_self, add_re, natCast_re,
    add_im, natCast_im, coe_re, zero_add, coe_im, zero_sub, neg_mul]

/-- Exponential majorisation: for `im z ≥ c`, `exp(-2π m z.im) ≤ exp(-2π c m)`. -/
private lemma fourier_shift_exp_le (m : ℕ) {z : ℍ} {c : ℝ} (hz : c ≤ z.im) :
    rexp (-(2 * π) * m * z.im) ≤ rexp (-(2 * π * c) * m) := by
  rw [Real.exp_le_exp]
  have : (m : ℝ) * z.im ≥ m * c := by nlinarith
  nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m), z.im_pos]

/--
If `F` has a Fourier expansion `∑_{m≥0} a_m exp(2πi(m+n₀)z)` with `n₀ > 0`,
and the coefficients are absolutely summable at height `im z = c`,
then `F = O(exp(-2π n₀ · im z))` at `atImInfty`.

The key bound is: for `im z ≥ c`,
  `‖F(z)‖ ≤ (∑_m ‖a_m‖ · exp(-2π c m)) · exp(-2π n₀ · im z)`
-/
public lemma isBigO_atImInfty_of_fourier_shift
    {F : ℍ → ℂ} {a : ℕ → ℂ} {n₀ : ℕ} {c : ℝ}
    (hF : ∀ z : ℍ, F z =
      ∑' m : ℕ, a m * cexp (2 * π * I * ((m + n₀ : ℕ) : ℂ) * (z : ℂ)))
    (ha : Summable (fun m : ℕ => ‖a m‖ * rexp (-(2 * π * c) * (m : ℝ)))) :
    F =O[atImInfty] fun z : ℍ => rexp (-(2 * π * (n₀ : ℝ)) * z.im) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨∑' m, ‖a m‖ * rexp (-(2 * π * c) * m),
    eventually_atImInfty.2 ⟨c, fun z hz => ?_⟩⟩
  rw [hF z, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
  have hterm (m : ℕ) : ‖a m * cexp (2 * π * I * ((m + n₀ : ℕ) : ℂ) * z)‖ ≤
      ‖a m‖ * rexp (-(2 * π * c) * m) * rexp (-(2 * π) * n₀ * z.im) := by
    simp only [norm_mul, norm_exp, fourier_shift_re m n₀ z]
    rw [show rexp (-(2 * π) * (↑m + ↑n₀) * z.im) =
        rexp (-(2 * π) * m * z.im) * rexp (-(2 * π) * n₀ * z.im) from
      by rw [← Real.exp_add]; ring_nf, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (fourier_shift_exp_le m hz) (norm_nonneg _)) (le_of_lt (Real.exp_pos _))
  have hsum_norms := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (ha.mul_right _)
  calc ‖∑' m, a m * cexp (2 * π * I * ((m + n₀ : ℕ) : ℂ) * z)‖
      ≤ ∑' m, ‖a m * cexp (2 * π * I * ((m + n₀ : ℕ) : ℂ) * z)‖ :=
        norm_tsum_le_tsum_norm hsum_norms
    _ ≤ ∑' m, ‖a m‖ * rexp (-(2 * π * c) * m) * rexp (-(2 * π) * n₀ * z.im) :=
        Summable.tsum_le_tsum hterm hsum_norms (ha.mul_right _)
    _ = (∑' m, ‖a m‖ * rexp (-(2 * π * c) * m)) * rexp (-(2 * π) * n₀ * z.im) := tsum_mul_right
    _ = _ := by ring_nf

/--
If `F` has a Fourier expansion starting at index `n₀ > 0` with absolutely summable coefficients
at height `c > 0`, then `t^s * F(it) → 0` as `t → ∞` for any real power `s`.

This converts a Fourier expansion representation directly into polynomial decay on the
imaginary axis.
-/
public theorem tendsto_rpow_mul_resToImagAxis_of_fourier_shift
    {F : ℍ → ℂ} {a : ℕ → ℂ} {n₀ : ℕ} {c : ℝ} (hn₀ : 0 < n₀)
    (hF : ∀ z : ℍ, F z =
      ∑' m : ℕ, a m * Complex.exp (2 * π * Complex.I * ((m + n₀ : ℕ) : ℂ) * (z : ℂ)))
    (ha : Summable (fun m : ℕ => ‖a m‖ * rexp (-(2 * π * c) * (m : ℝ)))) (s : ℝ) :
    Tendsto (fun t : ℝ => t ^ (s : ℂ) * F.resToImagAxis t) atTop (𝓝 0) :=
  tendsto_rpow_mul_resToImagAxis_of_isBigO_exp (F := F) (c := 2 * π * (n₀ : ℝ)) (s := s)
    (by positivity [hn₀]) (isBigO_atImInfty_of_fourier_shift hF ha)

/-- The point `it` of the upper half-plane, for `t > 0`. -/
@[expose] public def axisPt (t : ℝ) (ht : 0 < t) : ℍ := ⟨I * t, by simp [ht]⟩

/-- The point `axisPt t ht` is `it`. -/
public lemma coe_axisPt {t : ℝ} (ht : 0 < t) : (axisPt t ht : ℂ) = I * t := rfl

/-- The imaginary part of `axisPt t ht` is `t`. -/
public lemma im_axisPt {t : ℝ} (ht : 0 < t) : (axisPt t ht).im = t := by
  simp [axisPt, UpperHalfPlane.im]

/-- For `t > 0`, the restriction of `F` to the imaginary axis takes the value `F (it)` at `t`. -/
public lemma resToImagAxis_eq_axisPt (F : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    F.resToImagAxis t = F (axisPt t ht) := by
  simp [Function.resToImagAxis, ht, axisPt]

/-- A function real on the imaginary axis takes at `it` the real value
`(F.resToImagAxis t).re`. -/
public lemma ResToImagAxis.Real.apply_axisPt {F : ℍ → ℂ} (hF : ResToImagAxis.Real F) {t : ℝ}
    (ht : 0 < t) : F (axisPt t ht) = ((F.resToImagAxis t).re : ℂ) := by
  have h := hF t ht
  rw [resToImagAxis_eq_axisPt F ht] at h ⊢
  exact Complex.ext (by simp) (by simpa using h)

/-- A function real on the imaginary axis is fixed by complex conjugation at each point `it`,
`t > 0`. -/
public lemma ResToImagAxis.Real.conj_apply {F : ℍ → ℂ} (hF : ResToImagAxis.Real F) {t : ℝ}
    (ht : 0 < t) (h : 0 < (I * t).im) : (starRingEnd ℂ) (F ⟨I * t, h⟩) = F ⟨I * t, h⟩ := by
  have hF' := hF t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte] at hF'
  exact Complex.conj_eq_iff_im.mpr hF'

/-- `S` maps the point `it` to `i / t`. -/
public lemma S_smul_axisPt {t : ℝ} (ht : 0 < t) :
    S • axisPt t ht = axisPt t⁻¹ (inv_pos.2 ht) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  apply UpperHalfPlane.ext
  rw [MathlibExt.SlashGenerators.coe_S_smul, coe_axisPt, coe_axisPt,
    div_eq_iff (mul_ne_zero I_ne_zero ht0), Complex.ofReal_inv,
    show I * (t : ℂ)⁻¹ * (I * t) = I ^ 2 * ((t : ℂ)⁻¹ * t) by ring,
    inv_mul_cancel₀ ht0, I_sq, mul_one]

end MathlibExt.ImaginaryAxis
