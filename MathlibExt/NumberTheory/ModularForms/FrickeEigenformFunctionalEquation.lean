/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeFunctionalEquation
public import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# The functional equation of `Λ(f, s)` for a weight-two Fricke eigenform, as a Mellin integral

For `N ≥ 1` and a cusp form `f ∈ S₂(Γ₀(N))` with `f ∣[2] W_N = ε f`, let
`Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt`. Then the integral converges absolutely for every
`s ∈ ℂ`, `Λ(f, ·)` is entire, `Λ(f, s) = (2π)^{-s} Γ(s) N^{s/2} L(f, s)` wherever the Dirichlet
series `L(f, s) = ∑ aₙ n^{-s}` converges absolutely, and `Λ(f, s) = -ε Λ(f, 2 - s)` for every `s`
(`CuspForm.mellin_functional_equation_of_fricke_eq_smul`).

* The convergence comes from the strong FE-pair `CuspForm.frickeFEPair`
  (`IsStrongFEPair.hasMellin`), rescaled by `√N`.
* Entireness and the functional equation are `CuspForm.differentiable_completedLFunction` and
  `CuspForm.completedLFunction_eq_neg_smul_two_sub_of_fricke_eq_smul`, through
  `CuspForm.completedLFunction_eq_mellin`.
* For the Dirichlet series: if `Re s > 0` this is
  `CuspForm.completedLSeries_Gamma0_two_eq_mellin`. If `Re s ≤ 0` and the series converges
  absolutely, then `∑ ‖aₙ‖` converges, so `f` is bounded by `∑ ‖aₙ‖`; since
  `f(γ τ) = (N m τ + 1)² f(τ)` for `γ = !![1, 0; N m, 1] ∈ Γ₀(N)`, this forces `f = 0`, and both
  sides vanish.
-/

@[expose] public section

set_option autoImplicit false

open Complex Set CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

namespace CuspForm

-- `!![1, 0; N m, 1]`, an element of `Γ₀(N)`.
private def lowerSL (N m : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (N : ℤ) * m, 1], by rw [Matrix.det_fin_two_of]; ring⟩

private lemma lowerSL_mem (N m : ℕ) : lowerSL N m ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [lowerSL]

variable {N : ℕ} [NeZero N]

-- `t ↦ f(it)` has an absolutely convergent Mellin transform at every `s`.
private lemma mellinConvergent_ofComplex_I_mul (f : CuspForm (Gamma0 N) 2) (s : ℂ) :
    MellinConvergent (fun t : ℝ ↦ f (ofComplex (I * t))) s := by
  have hN : 0 < √(N : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have h := (MellinConvergent.comp_mul_left (f := (frickeFEPair N f).f) (s := s) hN).2
    ((isStrongFEPair_frickeFEPair N f).hasMellin s).1
  have heq : (fun t : ℝ ↦ (frickeFEPair N f).f (√(N : ℝ) * t)) =
      fun t : ℝ ↦ f (ofComplex (I * t)) := by
    funext t
    change f (ofComplex (I * (((√(N : ℝ))⁻¹ * (√(N : ℝ) * t) : ℝ) : ℂ))) = _
    rw [inv_mul_cancel_left₀ hN.ne']
  rwa [heq] at h

omit [NeZero N] in
-- If `∑ ‖aₙ‖` converges, then `‖f(τ)‖ ≤ ∑ ‖aₙ‖` on the upper half-plane.
private lemma norm_le_tsum_norm_qCoeff (f : CuspForm (Gamma0 N) 2)
    (hsum : Summable fun n : ℕ ↦ ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖) (τ : ℍ) :
    ‖f τ‖ ≤ ∑' n : ℕ, ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ := by
  have hΓ := one_mem_strictPeriods_Gamma0 N
  have : Fact (IsCusp OnePoint.infty
      ((Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.coe_im_pos
  refine (ModularForm.hasSum_qExpansion f one_pos hΓ τ).norm_le_of_bounded hsum.hasSum
    fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)

-- If `∑ ‖aₙ‖` converges, then `f = 0`.
private lemma apply_eq_zero_of_summable_norm_qCoeff (f : CuspForm (Gamma0 N) 2)
    (hsum : Summable fun n : ℕ ↦ ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖) (τ : ℍ) :
    f τ = 0 := by
  set C := ∑' n : ℕ, ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ with hCdef
  have hbound : ∀ m : ℕ, ‖f τ‖ * ((N : ℝ) * m * τ.im) ^ 2 ≤ C := by
    intro m
    have hinv := SlashInvariantFormClass.slash_action_eq f _
      (Subgroup.mem_map_of_mem (Matrix.SpecialLinearGroup.mapGL ℝ) (lowerSL_mem N m))
    have h := congrFun ((ModularForm.SL_slash (k := 2) ⇑f (lowerSL N m)).trans hinv) τ
    rw [ModularForm.SL_slash_apply] at h
    have hd := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (lowerSL N m))) τ
    have hden : denom (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (lowerSL N m))) τ =
        (N : ℂ) * m * τ + 1 := by
      change (((Int.castRingHom ℝ) ((N : ℤ) * m) : ℝ) : ℂ) * τ +
        (((Int.castRingHom ℝ) 1 : ℝ) : ℂ) = _
      simp only [Int.coe_castRingHom]
      push_cast
      ring
    rw [hden] at h hd
    have him : (N : ℝ) * m * τ.im ≤ ‖(N : ℂ) * m * τ + 1‖ := by
      have hre : ((N : ℂ) * m * τ + 1).im = N * m * τ.im := by simp
      rw [← hre]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have hnorm : ‖f τ‖ * ‖(N : ℂ) * m * τ + 1‖ ^ 2 = ‖f (lowerSL N m • τ)‖ := by
      rw [← h, norm_mul, norm_zpow, mul_assoc, ← zpow_natCast,
        ← zpow_add₀ (norm_ne_zero_iff.2 hd)]
      norm_num
    calc ‖f τ‖ * ((N : ℝ) * m * τ.im) ^ 2
        ≤ ‖f τ‖ * ‖(N : ℂ) * m * τ + 1‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (by positivity) τ.im_pos.le) him 2) (norm_nonneg _)
      _ = ‖f (lowerSL N m • τ)‖ := hnorm
      _ ≤ C := norm_le_tsum_norm_qCoeff f hsum _
  by_contra hne
  have hpos : 0 < ‖f τ‖ := norm_pos_iff.2 hne
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha : 0 < ‖f τ‖ * ((N : ℝ) * τ.im) ^ 2 := by
    have := τ.im_pos
    positivity
  have hC : 0 ≤ C := tsum_nonneg fun n ↦ norm_nonneg _
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (‖f τ‖ * ((N : ℝ) * τ.im) ^ 2))
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg hC ha.le) hm
  have hm1 : (1 : ℝ) ≤ m := by
    have : m ≠ 0 := by
      rintro rfl
      simp at hm0
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have h2 := (div_lt_iff₀ ha).1 hm
  have h3 : ‖f τ‖ * ((N : ℝ) * τ.im) ^ 2 * m ≤ ‖f τ‖ * ((N : ℝ) * m * τ.im) ^ 2 := by
    have : ‖f τ‖ * ((N : ℝ) * m * τ.im) ^ 2 = ‖f τ‖ * ((N : ℝ) * τ.im) ^ 2 * (m * m) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hm0.le hm1) ha.le
  linarith [hbound m]

-- Wherever `L(f, s)` converges absolutely, `N^{s/2} ∫₀^∞ f(it) t^{s-1} dt` equals
-- `(2π)^{-s} Γ(s) N^{s/2} L(f, s)`.
private lemma mellin_eq_LSeries_of_LSeriesSummable (f : CuspForm (Gamma0 N) 2) {s : ℂ}
    (hs : LSeriesSummable (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s) :
    (N : ℂ) ^ (s / 2) * mellin (fun t : ℝ ↦ f (ofComplex (I * t))) s =
      (2 * π) ^ (-s) * Gamma s * (N : ℂ) ^ (s / 2) *
        LSeries (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s := by
  have ha0 : (UpperHalfPlane.qExpansion 1 f).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f one_pos (one_mem_strictPeriods_Gamma0 N)
  have hnorm := hs.norm
  rcases lt_or_ge 0 s.re with hre | hre
  · refine ((completedLSeries_Gamma0_two_eq_mellin N f hre (hnorm.congr fun n ↦ ?_)).2).symm
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · subst hn
      rw [ha0, norm_zero, zero_div]
    · rfl
  · have hsum : Summable fun n : ℕ ↦ ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ := by
      refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hnorm
      rw [LSeries.norm_term_eq]
      split_ifs with hn
      · subst hn
        rw [ha0, norm_zero]
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
        rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos hn' hre)
    have hf0 : ⇑f = 0 := funext (apply_eq_zero_of_summable_norm_qCoeff f hsum)
    have hL : LSeries (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s = 0 := by
      rw [hf0, qExpansion_zero]
      simp only [map_zero]
      exact congrFun LSeries_zero s
    have hM : mellin (fun t : ℝ ↦ f (ofComplex (I * t))) s = 0 := by
      simp [hf0, mellin]
    rw [hL, hM, mul_zero, mul_zero]

/-- **Functional equation of the `L`-function of a newform.** Let `N ≥ 1` and let `f` be a cusp
form of weight `2` on `Γ₀(N)` that is an eigenform of the Fricke involution, `f ∣₂ W_N = ε f`,
where `(f ∣₂ W_N)(z) = N⁻¹ z⁻² f(-1/(Nz))` (`CuspForm.fricke`; for example a newform, with
`ε ∈ {1, -1}`), and let `Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt`. Then the integral converges
for every `s ∈ ℂ` and defines an entire function, which agrees with
`(2π)^{-s} Γ(s) N^{s/2} L(f, s)` where the Dirichlet series converges absolutely, and
`Λ(f, s) = -ε Λ(f, 2 - s)` for every `s ∈ ℂ`. In terms of the root number `w = -ε`, this reads
`Λ(f, 2 - s) = w Λ(f, s)`.

Here `f(it)` is `f (UpperHalfPlane.ofComplex (Complex.I * t))`, the integral is Mathlib's
`mellin` (`MellinConvergent`: it converges absolutely), `L(f, s) = ∑ aₙ n^{-s}` is Mathlib's
`LSeries` of the `q`-expansion coefficients `aₙ = (UpperHalfPlane.qExpansion 1 f).coeff n`, and
its absolute convergence at `s` is `LSeriesSummable`. Only `f ∣₂ W_N = ε f` is used: `f` need
not be a newform, and `ε ∈ {1, -1}` is not needed. -/
theorem mellin_functional_equation_of_fricke_eq_smul (f : CuspForm (Gamma0 N) 2) (ε : ℂ)
    (hf : fricke N 2 f = ε • f) :
    (∀ s : ℂ, MellinConvergent (fun t : ℝ ↦ f (ofComplex (I * t))) s) ∧
      Differentiable ℂ
        (fun s : ℂ ↦ (N : ℂ) ^ (s / 2) * mellin (fun t : ℝ ↦ f (ofComplex (I * t))) s) ∧
      (∀ s : ℂ, LSeriesSummable (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s →
        (N : ℂ) ^ (s / 2) * mellin (fun t : ℝ ↦ f (ofComplex (I * t))) s =
          (2 * π) ^ (-s) * Gamma s * (N : ℂ) ^ (s / 2) *
            LSeries (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s) ∧
      ∀ s : ℂ, (N : ℂ) ^ (s / 2) * mellin (fun t : ℝ ↦ f (ofComplex (I * t))) s =
        -ε * ((N : ℂ) ^ ((2 - s) / 2) *
          mellin (fun t : ℝ ↦ f (ofComplex (I * t))) (2 - s)) := by
  refine ⟨mellinConvergent_ofComplex_I_mul f, ?_,
    fun s hs ↦ mellin_eq_LSeries_of_LSeriesSummable f hs, fun s ↦ ?_⟩
  · have h := differentiable_completedLFunction N f
    rwa [funext (completedLFunction_eq_mellin N f)] at h
  · have h := completedLFunction_eq_neg_smul_two_sub_of_fricke_eq_smul N f ε hf s
    rwa [completedLFunction_eq_mellin, completedLFunction_eq_mellin] at h

end CuspForm

end
