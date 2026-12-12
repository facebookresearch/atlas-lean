/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/EisensteinBase.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.Quasimodular`; adapted the proofs to the current Mathlib API; used Mathlib's
`ModularForm.E₄`, `ModularForm.E₆`, `ModularForm.E` and `EisensteinSeries.E2` in place of local
copies and deleted the re-proved boundedness and limit of `E2`; stated `E₄_imag_axis_real` and
`E₆_imag_axis_real` for the coercions of `E₄` and `E₆` to functions.
-/

module

public import MathlibExt.NumberTheory.ModularForms.Quasimodular.E2
public import MathlibExt.NumberTheory.ModularForms.Discriminant.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import Mathlib.NumberTheory.ModularForms.Identities
public import MathlibExt.NumberTheory.ModularForms.QSeries.SummablePNat
public import MathlibExt.NumberTheory.ModularForms.QSeries.SummableExp

/-!
# Level-one Eisenstein series and auxiliary ratios

For Mathlib's level-one Eisenstein series `ModularForm.E₄`, `ModularForm.E₆` and
`EisensteinSeries.E2`, this file proves periodicity, the `S`-transformation, the `q`-coefficients
and reality on the imaginary axis, and defines the auxiliary ratios `φ₀`, `φ₂'`, `φ₄'` (and their
extensions to `ℂ`) used in the sphere packing argument.
-/

namespace MathlibExt.Quasimodular

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.SlashGenerators

open scoped Interval Real NNReal ENNReal Topology BigOperators Nat
open scoped ArithmeticFunction.sigma

open ModularForm
open EisensteinSeries UpperHalfPlane TopologicalSpace Set MeasureTheory intervalIntegral
  Metric Filter Function Complex Real MatrixGroups

noncomputable section

section Definitions

/-- `E₄` is `1`-periodic: `E₄ (1 +ᵥ z) = E₄ z`. -/
public lemma E₄_periodic (z : ℍ) : E₄ ((1 : ℝ) +ᵥ z) = E₄ z :=
  SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₄ z one_mem_strictPeriods_SL

/-- `E₆` is `1`-periodic: `E₆ (1 +ᵥ z) = E₆ z`. -/
public lemma E₆_periodic (z : ℍ) : E₆ ((1 : ℝ) +ᵥ z) = E₆ z :=
  SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₆ z one_mem_strictPeriods_SL

/-- A level-one modular form `F` of weight `m` satisfies `F (S • z) = z ^ m * F z`. -/
private lemma S_transform_of_level_one (m : ℕ) (F : ModularForm 𝒮ℒ (m : ℤ)) (z : ℍ) :
    F (ModularGroup.S • z) = z ^ m * F z := by
  have h : (F.toFun ∣[(m : ℤ)] ModularGroup.S) z = F.toFun z := by
    exact congrFun (F.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩) z
  simp [SL_slash_apply, ModularGroup.denom_S, zpow_neg] at h
  field_simp [ne_zero z] at h
  exact h

/-- `E₄` transforms under `S` as `E₄ (S • z) = z ^ 4 * E₄ z`. -/
public lemma E₄_S_transform (z : ℍ) : E₄ (ModularGroup.S • z) = z ^ (4 : ℕ) * E₄ z :=
  S_transform_of_level_one 4 E₄ z

/-- `E₆` transforms under `S` as `E₆ (S • z) = z ^ 6 * E₆ z`. -/
public lemma E₆_S_transform (z : ℍ) : E₆ (ModularGroup.S • z) = z ^ (6 : ℕ) * E₆ z :=
  S_transform_of_level_one 6 E₆ z

end Definitions

/-- The ratio `φ₀ = (E₂ * E₄ - E₆)^2 / Δ` on `ℍ`. -/
@[expose] public def φ₀ (z : ℍ) := (((E2 z) * (E₄ z) - (E₆ z)) ^ 2) / (Δ z)

/-- The ratio `φ₂' = E₄ * (E₂ * E₄ - E₆) / Δ` on `ℍ`. -/
@[expose] public def φ₂' (z : ℍ) := (E₄ z) * ((E2 z) * (E₄ z) - (E₆ z)) / (Δ z)

/-- The ratio `φ₄' = E₄^2 / Δ` on `ℍ`. -/
@[expose] public def φ₄' (z : ℍ) := ((E₄ z) ^ 2) / (Δ z)

/-- Extend `φ₀` to a function `ℂ → ℂ` by setting it to `0` outside the upper half-plane. -/
@[expose] public def φ₀'' (z : ℂ) : ℂ := if hz : 0 < z.im then φ₀ ⟨z, hz⟩ else 0

/-- Extend `φ₂'` to a function `ℂ → ℂ` by setting it to `0` outside the upper half-plane. -/
@[expose] public def φ₂'' (z : ℂ) : ℂ := if hz : 0 < z.im then φ₂' ⟨z, hz⟩ else 0

/-- Extend `φ₄'` to a function `ℂ → ℂ` by setting it to `0` outside the upper half-plane. -/
@[expose] public def φ₄'' (z : ℂ) : ℂ := if hz : 0 < z.im then φ₄' ⟨z, hz⟩ else 0

/-- Unfold `φ₀''` on the upper half-plane. -/
@[simp] public lemma φ₀''_def {z : ℂ} (hz : 0 < z.im) : φ₀'' z = φ₀ ⟨z, hz⟩ := by
  simp [φ₀'', hz]

/-- Unfold `φ₀''` on an upper-half-plane point `z : ℍ`. -/
@[simp] public lemma φ₀''_coe_upperHalfPlane (z : ℍ) : φ₀'' (z : ℂ) = φ₀ z := by
  simp [φ₀'', UpperHalfPlane.im_pos z]

open SlashInvariantFormClass ModularFormClass

open scoped Real MatrixGroups CongruenceSubgroup

local notation "𝕢" => Periodic.qParam

/-- Explicit `q`-coefficients for `E₄`. -/
public lemma E4_q_exp : (fun m ↦ (qExpansion 1 E₄).coeff m) =
    fun m ↦ if m = 0 then 1 else (240 : ℂ) * (σ 3 m) := by
  funext m
  have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) (by decide) m
  rw [show (qExpansion 1 ((ModularForm.E (show 3 ≤ 4 by norm_num)) : ℍ → ℂ)).coeff m =
      (qExpansion 1 (E₄ : ℍ → ℂ)).coeff m from rfl] at h
  rw [h]
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, Nat.cast_ofNat]
    have hb : bernoulli 4 = (-1/30 : ℚ) := by decide +kernel
    push_cast [hb]; ring

/-- The constant `q`-coefficient of `E₄` is `1`. -/
public lemma E4_q_exp_zero : (qExpansion 1 E₄).coeff 0 = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) (by decide)

/-- Explicit `q`-coefficients for `E₆`. -/
public lemma E6_q_exp : (fun m ↦ (qExpansion 1 E₆).coeff m) =
    fun m ↦ if m = 0 then 1 else -(504 : ℂ) * (σ 5 m) := by
  funext m
  have h := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) (by decide) m
  rw [show (qExpansion 1 ((ModularForm.E (show 3 ≤ 6 by norm_num)) : ℍ → ℂ)).coeff m =
      (qExpansion 1 (E₆ : ℍ → ℂ)).coeff m from rfl] at h
  rw [h]
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, Nat.cast_ofNat]
    have hb : bernoulli 6 = (1/42 : ℚ) := by decide +kernel
    push_cast [hb]; ring

/-- The constant `q`-coefficient of `E₆` is `1`. -/
public lemma E6_q_exp_zero : (qExpansion 1 E₆).coeff 0 = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero (k := 6) (by norm_num) (by decide)

open ArithmeticFunction

section ImagAxisProperties

open _root_.Complex hiding I

/-- `(-2πi)^k` is real for even k. -/
lemma neg_two_pi_I_pow_even_real (k : ℕ) (hk : Even k) :
    ((-2 * Real.pi * Complex.I) ^ k : ℂ).im = 0 := by
  have h : (-2 * Real.pi * Complex.I) ^ k = (-(2 * Real.pi) : ℂ) ^ k * Complex.I ^ k := by ring
  rw [h]
  obtain ⟨m, rfl⟩ := hk
  simp only [Complex.mul_im, ← two_mul, pow_mul, I_sq]
  rcases m.even_or_odd with hm | hm <;> simp [hm.neg_one_pow] <;> norm_cast

/-- On imaginary axis z = I*t, the q-expansion exponent 2πi·n·z reduces to -(2πnt).
This is useful for reusing the same algebraic simplification across `E₂`, `E₄`, `E₆`. -/
lemma exp_imag_axis_arg (t : ℝ) (ht : 0 < t) (n : ℕ+) :
    2 * Real.pi * Complex.I * (⟨Complex.I * t, by simp [ht]⟩ : ℍ) * n =
    (-(2 * Real.pi * (n : ℝ) * t) : ℝ) := by
  push_cast
  ring_nf
  simp [I_sq]

/-- `ζ(2k)` is real for all `k ≥ 1`. -/
public lemma riemannZeta_even_im_eq_zero (k : ℕ) (hk : k ≠ 0) :
    (riemannZeta (2 * k : ℕ)).im = 0 :=
  riemannZeta_im_eq_zero_of_one_lt (show (1 : ℝ) < ((2 * k : ℕ) : ℝ) by
    exact_mod_cast (show 1 < 2 * k from by omega))

/-- Mathlib's `q`-expansion of `E k` (`EisensteinSeries.q_expansion_riemannZeta`), with the
`n`-th power of `exp (2πiz)` written as `exp (2πizn)`. -/
private lemma E_eq_one_add_tsum_cexp {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (z : ℍ) :
    ModularForm.E hk z = 1 +
        (1 / (riemannZeta (k))) * ((-2 * ↑π * Complex.I) ^ k / (k - 1)!) *
        ∑' n : ℕ+, σ (k - 1) n * Complex.exp (2 * ↑π * Complex.I * z * n) := by
  have h := EisensteinSeries.q_expansion_riemannZeta hk hk2 z
  have h2 : ∀ n : ℕ+, Complex.exp (2 * (↑π : ℂ) * Complex.I * z) ^ ((n : ℕ) : ℤ) =
      Complex.exp (2 * (↑π : ℂ) * Complex.I * z * n) := fun n => by
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [h, tsum_congr (fun n => by rw [h2 n])]
  ring

/-- `E_k(it)` is real for all `t > 0` when `k ≥ 3` is even. -/
theorem E_even_imag_axis_real (k : ℕ) (hk : 3 ≤ k) (hk2 : Even k) :
    ResToImagAxis.Real (ModularForm.E hk) := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  let z : ℍ := ⟨Complex.I * t, by simp [ht]⟩
  change (ModularForm.E hk z).im = 0
  have hq := E_eq_one_add_tsum_cexp hk hk2 z
  rw [hq]
  simp only [add_im, one_im, zero_add]
  -- Step 1: Show each term in the sum is real on the imaginary axis
  have hterm_im : ∀ n : ℕ+, (↑((ArithmeticFunction.sigma (k - 1)) ↑n) *
      cexp (2 * ↑Real.pi * Complex.I * z * n)).im = 0 := by
    intro n
    have hexp_arg : 2 * ↑Real.pi * Complex.I * z * n = (-(2 * Real.pi * (n : ℝ) * t) : ℝ) := by
      simpa [z] using exp_imag_axis_arg (t := t) ht n
    rw [hexp_arg]
    -- Using simp only: `simp` gives false positive linter warning but args are needed
    simp only [mul_im, exp_ofReal_im, natCast_im, mul_zero, zero_mul, add_zero]
  -- Summability of the series
  have hsum : Summable fun n : ℕ+ ↦ ↑((ArithmeticFunction.sigma (k - 1)) ↑n) *
      cexp (2 * ↑Real.pi * Complex.I * z * n) := by
    refine .of_norm (.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_norm_iff.mpr (by simpa using summable_pow_mul_exp_nat k 1 z)))
    simp only [norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_pow, Complex.norm_natCast]
    have := ArithmeticFunction.sigma_le_pow_succ (k - 1) n
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
    exact_mod_cast this
  -- The sum has zero imaginary part
  have hsum_im : (∑' (n : ℕ+), ↑((ArithmeticFunction.sigma (k - 1)) ↑n) *
      cexp (2 * ↑Real.pi * Complex.I * z * n)).im = 0 := by
    rw [im_tsum hsum]
    simp [hterm_im]
  obtain ⟨m, hm⟩ := hk2
  have hk2m : k = 2 * m := by omega
  have hzeta_im : (riemannZeta k).im = 0 := by
    rw [hk2m]; exact riemannZeta_even_im_eq_zero m (by omega)
  have hinv_zeta_im : (1 / riemannZeta k).im = 0 := by simp [hzeta_im]
  have hfact_im : ((k - 1).factorial : ℂ).im = 0 := by simp
  simp only [mul_im, div_im, hinv_zeta_im, hsum_im, neg_two_pi_I_pow_even_real k ⟨m, hm⟩, hfact_im]
  ring

/-- `E₄(it)` is real for all `t > 0`. -/
public theorem E₄_imag_axis_real : ResToImagAxis.Real (E₄ : ℍ → ℂ) :=
  E_even_imag_axis_real 4 (by decide) (by decide)

/-- `E₆(it)` is real for all `t > 0`. -/
public theorem E₆_imag_axis_real : ResToImagAxis.Real (E₆ : ℍ → ℂ) :=
  E_even_imag_axis_real 6 (by decide) (by decide)

/-- `E₂(it)` is real for all `t > 0`. -/
public theorem E₂_imag_axis_real : ResToImagAxis.Real E2 := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  let z : ℍ := ⟨Complex.I * t, by simp [ht]⟩
  change (E2 z).im = 0
  have hq := E₂_eq z
  rw [hq]
  simp only [sub_im, one_im, zero_sub]
  -- Step 1: Show each term in the sum is real on the imaginary axis
  have hterm_im : ∀ n : ℕ+, (↑n * cexp (2 * ↑Real.pi * Complex.I * n * z) /
      (1 - cexp (2 * ↑Real.pi * Complex.I * n * z))).im = 0 := by
    intro n
    have hexp_arg : 2 * ↑Real.pi * Complex.I * n * z = (-(2 * Real.pi * (n : ℝ) * t) : ℝ) := by
      simpa [mul_assoc, mul_left_comm, mul_comm, z] using exp_imag_axis_arg (t := t) ht n
    have h1 : (1 - cexp (2 * ↑Real.pi * Complex.I * ↑↑n * ↑z)).im = 0 := by
      simp only [Complex.sub_im, Complex.one_im, hexp_arg, exp_ofReal_im, sub_zero]
    have h2 : (↑n * cexp (2 * ↑Real.pi * Complex.I * n * z)).im = 0 := by
      simp only [mul_im, natCast_im, hexp_arg, exp_ofReal_im, mul_zero, zero_mul, add_zero]
    simp [Complex.div_im, h2, h1]
  -- Step 2: Summability of the series
  have hsum : Summable fun n : ℕ+ ↦ ↑n * cexp (2 * ↑Real.pi * Complex.I * n * z) /
      (1 - cexp (2 * ↑Real.pi * Complex.I * n * z)) := by
    set r : ℂ := cexp (2 * ↑Real.pi * Complex.I * z) with hr
    have hr_norm : ‖r‖ < 1 := by
      simpa [hr] using UpperHalfPlane.norm_exp_two_pi_I_lt_one z
    have hs : Summable fun n : ℕ ↦ (n : ℂ) * r ^ n / (1 - r ^ n) := by
      simpa [pow_one] using
        (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 1 (r := r) hr_norm)
    refine (hs.comp_injective PNat.coe_injective).congr ?_
    intro n
    have hpow : r ^ (n : ℕ) = cexp (2 * ↑Real.pi * Complex.I * (↑n : ℂ) * z) := by
      rw [hr]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (Complex.exp_nat_mul (2 * ↑Real.pi * Complex.I * z) (n : ℕ)).symm
    simp [hpow]
  -- Step 3: The sum has zero imaginary part
  have hsum_im : (∑' (n : ℕ+), ↑n * cexp (2 * ↑Real.pi * Complex.I * n * z) /
      (1 - cexp (2 * ↑Real.pi * Complex.I * n * z))).im = 0 := by
    rw [Complex.im_tsum hsum]
    simp [hterm_im]
  -- 24 * sum is real, so its imaginary part is 0
  simp [Complex.mul_im, hsum_im]

end ImagAxisProperties

end

end MathlibExt.Quasimodular
