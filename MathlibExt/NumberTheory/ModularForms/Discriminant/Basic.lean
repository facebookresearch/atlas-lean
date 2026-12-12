/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/Delta.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.Discriminant`; adapted the proofs to the current Mathlib API; used Mathlib's
`CuspForm.discriminant` in place of a `Γ(1)` copy.
-/

module

public import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Generators
public import MathlibExt.NumberTheory.ModularForms.QSeries.Multipliable
public import MathlibExt.NumberTheory.ModularForms.ImaginaryAxis.Restriction
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Cusps

/-!
# Discriminant Product Formula

This file writes `Δ` for Mathlib's `ModularForm.discriminant` and proves the product expansion,
periodicity, `S`-transformation, decay at `i∞` and positivity on the imaginary axis used in the
sphere-packing argument.
-/

namespace MathlibExt.Discriminant

open MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.SlashGenerators

@[expose] public section

open ModularForm EisensteinSeries UpperHalfPlane TopologicalSpace Set MeasureTheory intervalIntegral
  Metric Filter Function Complex MatrixGroups

open scoped Interval Real NNReal ENNReal Topology BigOperators Nat Manifold

noncomputable section Definitions

/-- Mathlib's modular discriminant `ModularForm.discriminant`, written `Δ` (Mathlib uses the same
symbol as a local notation). This is not a new definition: it unfolds reducibly to Mathlib's. -/
abbrev Δ : ℍ → ℂ := ModularForm.discriminant

/-- `Δ` is holomorphic on the upper half-plane. -/
lemma Δ_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Δ := CuspForm.discriminant.holo'

/-- Unfold `Δ` to mathlib's q-product form. -/
lemma Δ_eq_qProd (z : ℍ) : Δ z = cexp (2 * π * Complex.I * z) * ∏' (n : ℕ),
    (1 - cexp (2 * π * Complex.I * (n + 1) * z)) ^ 24 := by
  simpa [Periodic.qParam, eta_q_eq_cexp] using discriminant_eq_q_prod z

/-- Reindex `Δ` from a product over `ℕ` to a product over `ℕ+`. -/
lemma Δ_eq_qProd_pnat (z : ℍ) :
    Δ z = cexp (2 * π * Complex.I * z) * ∏' (n : ℕ+),
    (1 - cexp (2 * π * Complex.I * (n) * z)) ^ 24 := by
  simpa [Δ_eq_qProd, Nat.cast_add, Nat.cast_one, add_mul] using
    (tprod_pnat_eq_tprod_succ (f := fun n : ℕ =>
      (1 - cexp (2 * π * Complex.I * (n : ℂ) * z)) ^ 24)).symm

/-- Δ is 1-periodic: Δ(z + 1) = Δ(z). -/
public lemma Δ_periodic (z : ℍ) : Δ ((1 : ℝ) +ᵥ z) = Δ z := by
  simpa [modular_slash_T_apply] using congrFun discriminant_T_invariant z

/-- Δ transforms under S as: Δ(-1/z) = z¹² · Δ(z). -/
public lemma Δ_S_transform (z : ℍ) : Δ (ModularGroup.S • z) = z ^ (12 : ℕ) * Δ z := by
  have h := congrFun discriminant_S_invariant z
  rw [SL_slash_apply] at h
  simp only [ModularGroup.denom_S, zpow_neg] at h
  field_simp [ne_zero z] at h
  change discriminant _ = _
  rw [h, mul_comm]

/-- The bounded factor in the discriminant product tends to `1` at `Im z → ∞`. -/
public theorem tendsto_atImInfty_tprod_one_sub_cexp_pow :
    Tendsto (fun x : ℍ ↦ ∏' (n : ℕ), (1 - cexp (2 * ↑π * Complex.I * (↑n + 1) * ↑x)) ^ 24)
      atImInfty (𝓝 1) :=
  tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr fun _ =>
    tprod_congr fun _ => by rw [eta_q_eq_cexp]

/-- The discriminant is `Θ`-equivalent to `exp(-2π Im z)` at `Im z → ∞`. -/
public lemma Δ_isTheta_rexp : Δ =Θ[atImInfty] (fun τ => Real.exp (-2 * π * τ.im)) :=
  ⟨by simpa using CuspFormClass.exp_decay_atImInfty (h := 1) CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL,
    exp_isBigO_discriminant⟩

private lemma Complex_im_finset_prod_eq_zero_of_im_eq_zero (s : Finset ℕ) (f : ℕ → ℂ)
    (h : ∀ i ∈ s, (f i).im = 0) : (∏ i ∈ s, f i).im = 0 := by
  refine (Complex.im_eq_zero_iff_isSelfAdjoint _).2 ?_
  revert h
  refine Finset.induction_on s (by intro; simp) ?_
  intro a s ha ih h
  simpa [Finset.prod_insert, ha] using
    IsSelfAdjoint.mul
      ((Complex.im_eq_zero_iff_isSelfAdjoint (f a)).1 (h a (by simp [ha])))
      (ih (fun i hi => h i (by simp [hi])))

private lemma Complex_im_tprod_eq_zero_of_im_eq_zero (f : ℕ → ℂ) (hf : Multipliable f)
    (him : ∀ n, (f n).im = 0) : (∏' n : ℕ, f n).im = 0 := by
  have hz : ∀ n, (∏ i ∈ Finset.range n, f i).im = 0 := fun n =>
    Complex_im_finset_prod_eq_zero_of_im_eq_zero (s := Finset.range n) (f := f)
      (by intro i _; simpa using him i)
  have h2 : Tendsto (fun n => (∏ i ∈ Finset.range n, f i).im) atTop (𝓝 (0 : ℝ)) := by simp [hz]
  exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hf.hasProd.tendsto_prod_nat) h2

/-- If `Im z = 0` then `Im (z^m) = 0`. -/
public lemma im_pow_eq_zero_of_im_eq_zero {z : ℂ} (hz : z.im = 0) (m : ℕ) :
    (z ^ m).im = 0 :=
  (Complex.im_eq_zero_iff_isSelfAdjoint _).2 <|
    IsSelfAdjoint.pow ((Complex.im_eq_zero_iff_isSelfAdjoint z).1 hz) m

/-- `Δ (i t)` is real for `t > 0`. -/
public lemma Delta_imag_axis_real : ResToImagAxis.Real Δ := by
  intro t ht
  have cexp_aux (t : ℝ) (n : ℕ) : (cexp (-2 * π * (n + 1) * t)).im = 0 := by
    simpa [Complex.ofReal_mul, Complex.ofReal_neg] using exp_ofReal_im (-2 * π * (n + 1) * t)
  simp only [Function.resToImagAxis, ht, ↓reduceDIte, Δ_eq_qProd, mul_im]
  set g : ℕ → ℂ := fun n => (1 - cexp (2 * π * Complex.I * (n + 1) * (Complex.I * t))) ^ 24
  have hArg (n : ℕ) :
      2 * (π : ℂ) * Complex.I * (n + 1) * (Complex.I * t) = -(2 * (π : ℂ) * (n + 1) * t) := by
    calc
      2 * (π : ℂ) * Complex.I * (n + 1) * (Complex.I * t)
        = 2 * (π : ℂ) * (Complex.I * Complex.I) * (n + 1) * t := by ring
      _ = -(2 * (π : ℂ) * (n + 1) * t) := by simp
  have him_g : ∀ n, (g n).im = 0 := fun n => by
    have : (cexp (-(2 * (π : ℂ) * ((n + 1) : ℂ) * t))).im = 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (cexp_aux t n)
    have : ((1 - cexp (2 * (π : ℂ) * Complex.I * (n + 1) * (Complex.I * t))) : ℂ).im = 0 := by
      simpa [Complex.sub_im, hArg n] using this
    simpa [g] using im_pow_eq_zero_of_im_eq_zero this 24
  let z : ℍ := ⟨Complex.I * t, by simp [ht]⟩
  have hmul : Multipliable g := by
    have hz : (z : ℂ) = Complex.I * t := rfl
    simpa [g, hz, Function.comp_def] using
      ((by simpa using multipliable_one_sub_cexp z : Multipliable _).map
        (g := powMonoidHom 24) (hg := continuous_pow 24))
  have htprod_im : (∏' n : ℕ, g n).im = 0 :=
    Complex_im_tprod_eq_zero_of_im_eq_zero g hmul him_g
  have him_pref : (cexp (2 * π * Complex.I * (Complex.I * t))).im = 0 := by
    have : (cexp (-(2 * π * t))).im = 0 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_neg] using exp_ofReal_im (-(2 * π * t))
    simpa [by simpa using hArg 0] using this
  simp [g, him_pref, htprod_im]

/-- Real-part formula for `Δ (i t)` on the imaginary axis, rewritten as a real infinite product. -/
public lemma re_resToImagAxis_Δ_eq_tprod (t : ℝ) (ht : 0 < t) :
    (Δ.resToImagAxis t).re =
      Real.exp (-2 * π * t) *
        ∏' (n : ℕ), (1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * t))) ^ 24 := by
  have cexp_aux2 (t : ℝ) (n : ℕ) :
      cexp (2 * π * Complex.I * (n + 1) * (Complex.I * t)) = rexp (-(2 * π * (n + 1) * t)) := by
    calc
      _ = cexp (2 * ↑π * (n + 1) * (Complex.I * Complex.I) * t) := by ring_nf
      _ = rexp (-(2 * π * (n + 1) * t)) := by simp
  have cexp_aux1 (t : ℝ) : cexp (2 * ↑π * Complex.I * (Complex.I * t)) = rexp (-2 * π * t) := by
    simpa using (cexp_aux2 t 0)
  set fR : ℕ → ℝ := fun n => (1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * t))) ^ 24
  have hMap' :
      Complex.ofReal (∏' n : ℕ, fR n) = ∏' n : ℕ, ((fR n : ℝ) : ℂ) := by
    simpa using
      (Function.LeftInverse.map_tprod (f := fR)
        (g := Complex.ofRealHom.toMonoidHom)
        (hg := Complex.continuous_ofReal)
        (hg' := Complex.continuous_re)
        (hgg' := by intro x; simp))
  simpa [Function.resToImagAxis, ht, Δ_eq_qProd, cexp_aux1, cexp_aux2, hMap', fR] using
    Complex.ofReal_re (Real.exp (-2 * π * t) * ∏' n : ℕ, fR n)

private lemma Delta_tprod_pos_nat_im (z : ℍ) :
    0 < ∏' (n : ℕ), (1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * z.im))) ^ 24 := by
  have hpos_pow : ∀ n : ℕ, 0 < (1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * z.im))) ^ 24 := fun n =>
    pow_pos (sub_pos.2 ((Real.exp_lt_one_iff).2 (neg_lt_zero.2 (by positivity)))) _
  have hsum_log :
      Summable (fun n : ℕ => Real.log ((1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * z.im))) ^ 24)) := by
    simp only [Real.log_pow, Nat.cast_ofNat, ← smul_eq_mul]
    refine (Real.summable_log_one_add_of_summable ?_).const_smul _
    refine .neg ?_
    have h0 : Summable (fun n : ℕ => Real.exp (n * (-(2 * π * z.im)))) :=
      Real.summable_exp_nat_mul_iff.mpr
        (by simpa using (neg_lt_zero.mpr (by positivity : 0 < 2 * π * z.im)))
    simpa [Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc] using
      ((summable_nat_add_iff 1).2 h0)
  rw [← Real.rexp_tsum_eq_tprod
        (f := fun n : ℕ => (1 - Real.exp (-(2 * π * ((n + 1) : ℝ) * z.im))) ^ 24)
        hpos_pow hsum_log]
  exact Real.exp_pos _

/-- `Δ (i t)` is positive for `t > 0`. -/
public lemma Delta_imag_axis_pos : ResToImagAxis.Pos Δ := by
  refine ⟨Delta_imag_axis_real, fun t ht => ?_⟩
  rw [re_resToImagAxis_Δ_eq_tprod t ht]
  exact mul_pos (Real.exp_pos _)
    (by simpa [UpperHalfPlane.im] using
      Delta_tprod_pos_nat_im (z := ⟨Complex.I * t, by simp [ht]⟩))

end Definitions

end
end MathlibExt.Discriminant
