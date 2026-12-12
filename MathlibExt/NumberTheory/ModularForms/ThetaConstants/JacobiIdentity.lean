/-
Copyright (c) 2025 Sphere Packing Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/JacobiTheta/DeltaIdentity.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.ThetaConstants`; adapted the proofs to the current Mathlib API; stated the level-one
cusp forms for `𝒮ℒ` and used Mathlib's `CuspForm.discriminant` and cusp-form dimension results.
-/

module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
public import Mathlib.Order.CompletePartialOrder
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.Basic
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.SlashActions
public import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Cusps
public import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Helpers
public import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Generators
public import MathlibExt.NumberTheory.ModularForms.Discriminant.Basic

/-!
# Jacobi theta functions: Jacobi identity and the discriminant identity

This file proves Jacobi's classical identity `H₂ + H₄ = H₃` (that is, `Θ₂⁴ + Θ₄⁴ = Θ₃⁴`) using the
dimension-zero vanishing theorem for weight-4 cusp forms of level one. It also proves the identity
expressing the modular discriminant `Δ` as the product `H₂ * H₃ * H₄` (up to a normalization
constant), and derives the non-vanishing of `H₂`, `H₃`, `H₄` on the upper half-plane.

## Main declarations
* `jacobi_identity`
* `discriminant_eq_H₂_H₃_H₄`
* `H₂_ne_zero`, `H₃_ne_zero`, `H₄_ne_zero`
-/

namespace MathlibExt.ThetaConstants

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.SlashGenerators

open scoped Real MatrixGroups ModularForm
open UpperHalfPlane hiding I
open Complex Real Asymptotics Filter Topology Manifold SlashInvariantForm Matrix ModularGroup
  ModularForm SlashAction MatrixGroups

local notation "GL(" n ", " R ")" "⁺" => Matrix.GLPos (Fin n) R
local notation "Γ " n:100 => CongruenceSubgroup.Gamma n

section JacobiIdentity

/-- The difference g := H₂ + H₄ - H₃ -/
noncomputable def jacobi_g : ℍ → ℂ := H₂ + H₄ - H₃

/-- The squared difference f := g² -/
noncomputable def jacobi_f : ℍ → ℂ := jacobi_g ^ 2

/-- S-action on g: g|[2]S = -g -/
@[grind =]
lemma jacobi_g_S_action : (jacobi_g ∣[(2 : ℤ)] S) = -jacobi_g := by
  ext z
  simp [jacobi_g, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
    H₂_S_action, H₃_S_action, H₄_S_action, add_assoc, add_comm]

/-- T-action on g: g|[2]T = -g -/
@[grind =]
lemma jacobi_g_T_action : (jacobi_g ∣[(2 : ℤ)] T) = -jacobi_g := by
  ext z
  simp [jacobi_g, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
    H₂_T_action, H₃_T_action, H₄_T_action, add_assoc, add_comm]

/-- S-invariance of f: f|[4]S = f, because g|[2]S = -g. -/
lemma jacobi_f_S_action : (jacobi_f ∣[(4 : ℤ)] S) = jacobi_f := by
  simpa [jacobi_f, sq, jacobi_g_S_action, show (4 : ℤ) = 2 + 2 from rfl] using
    (mul_slash_SL2 2 2 S jacobi_g jacobi_g)

/-- T-invariance of f: f|[4]T = f, because g|[2]T = -g. -/
lemma jacobi_f_T_action : (jacobi_f ∣[(4 : ℤ)] T) = jacobi_f := by
  simpa [jacobi_f, sq, jacobi_g_T_action, show (4 : ℤ) = 2 + 2 from rfl] using
    (mul_slash_SL2 2 2 T jacobi_g jacobi_g)

/-- jacobi_f as a SlashInvariantForm of weight 4 and level `𝒮ℒ` -/
noncomputable def jacobi_f_SIF : SlashInvariantForm 𝒮ℒ 4 where
  toFun := jacobi_f
  slash_action_eq' := slash_eq_of_mem_SL_of_S_T jacobi_f_S_action jacobi_f_T_action

/-- jacobi_f is holomorphic (MDifferentiable) since jacobi_g is -/
lemma jacobi_f_MDifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jacobi_f := by
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jacobi_g :=
    (H₂_SIF_MDifferentiable.add H₄_SIF_MDifferentiable).sub H₃_SIF_MDifferentiable
  simpa [jacobi_f, pow_two] using hg.mul hg

end JacobiIdentity

/-- Summability of the dominating bound for `jacobiTheta₂_half_mul_apply_tendsto_atImInfty`. -/
private lemma summable_bound_half_mul :
    Summable fun n : ℤ ↦ rexp (π / 4) * rexp (-π * ((n : ℝ) + 1 / 2) ^ 2) := by
  apply summable_ofReal.mp
  have (n : ℤ) := jacobiTheta₂_rel_aux n 1
  simp_rw [mul_one] at this
  simp_rw [ofReal_mul, this, ← smul_eq_mul]
  apply Summable.const_smul
  apply Summable.const_smul
  rw [summable_jacobiTheta₂_term_iff]
  simp

/-- Pointwise limit of each non-special term (after `ring_nf`) in the `jacobiTheta₂ (x/2) x`
expansion is `0`. -/
private lemma tendsto_term_half_mul_of_notMem {n : ℤ} (hn : n ∉ ({-1, 0} : Set ℤ)) :
    Tendsto (fun x : ℍ ↦ cexp (π * I * n * x + π * I * n ^ 2 * x)) atImInfty (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h₁ (n : ℤ) (z : ℂ) : (π * I * n * z + π * I * n ^ 2 * z) = π * (n + n ^ 2) * z * I := by
    ring_nf
  have h_base' : rexp (-π) ^ ((n : ℝ) + n ^ 2) < 1 := by
    apply Real.rpow_lt_one
    · positivity
    · exact Real.exp_lt_one_iff.mpr (by simpa using (neg_lt_zero.mpr Real.pi_pos))
    convert_to 0 < ((n * (n + 1) : ℤ) : ℝ)
    · push_cast; ring_nf
    · apply Int.cast_pos.mpr
      by_cases hn' : 0 < n
      · exact mul_pos hn' (by omega)
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
        exact mul_pos_of_neg_of_neg (by omega) (by omega)
  simp_rw [h₁, norm_exp_mul_I, mul_assoc, im_ofReal_mul, ← Int.cast_pow, ← Int.cast_add,
    ← ofReal_intCast, im_ofReal_mul, ← mul_assoc, Int.cast_add, Int.cast_pow, ← neg_mul,
    Real.exp_mul, coe_im]
  refine (tendsto_rpow_atTop_of_base_lt_one _ ?_ h_base').comp tendsto_im_atImInfty
  exact neg_one_lt_zero.trans (by positivity)

/-- Eventual bound for the terms of the `jacobiTheta₂ (x/2) x` expansion:
each term is bounded by the dominating exponential. -/
private lemma eventually_bound_half_mul :
    ∀ᶠ z : ℍ in atImInfty, ∀ k : ℤ,
      ‖cexp (2 * π * I * k * ((z : ℂ) / 2) + π * I * k ^ 2 * z)‖ ≤
        rexp (π / 4) * rexp (-π * ((k : ℝ) + 1 / 2) ^ 2) := by
  rw [eventually_atImInfty]
  refine ⟨1, fun z hz k => ?_⟩
  simp_rw [← Real.exp_add]
  ring_nf
  trans ‖cexp (((π * k + π * k ^ 2 : ℝ) * z) * I)‖
  · apply le_of_eq; simpa [add_mul] using by ring_nf
  · rw [norm_exp_mul_I, im_ofReal_mul]
    have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 2 + k := by
      nth_rw 2 [← mul_one k]
      rw [sq, Int.cast_mul, Int.cast_one, ← mul_add]
      rcases lt_trichotomy (-1) k with (hk | rfl | hk)
      · apply mul_nonneg <;> norm_cast; omega
      · norm_num
      · apply mul_nonneg_of_nonpos_of_nonpos <;> norm_cast <;> omega
    simpa using le_mul_of_one_le_right
      (by rw [← mul_add, add_comm]; exact mul_nonneg Real.pi_nonneg hnn) hz

/-- The function `x ↦ jacobiTheta₂ (x / 2) x` tends to `2` at `Im x → ∞`. -/
public theorem jacobiTheta₂_half_mul_apply_tendsto_atImInfty :
    Tendsto (fun x : ℍ ↦ jacobiTheta₂ (x / 2) x) atImInfty (𝓝 2) := by
  simp_rw [jacobiTheta₂, jacobiTheta₂_term]
  convert tendsto_tsum_of_dominated_convergence
    (f := fun z (n : ℤ) ↦ cexp (2 * π * I * n * (z / 2) + π * I * n ^ 2 * z))
    (𝓕 := atImInfty)
    (g := Set.indicator {-1, 0} 1)
    (bound := fun n : ℤ ↦ rexp (π / 4) * rexp (-π * ((n : ℝ) + 1 / 2) ^ 2))
    summable_bound_half_mul ?_ eventually_bound_half_mul
  · simp [← tsum_subtype]
  · intro n
    have : n = -1 ∨ n = 0 ∨ n ∉ ({-1, 0} : Set ℤ) := by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rcases this with (rfl | rfl | hn) <;> ring_nf
    · simp
    · simp
    · simpa only [hn, not_false_eq_true, Set.indicator_of_notMem] using
        tendsto_term_half_mul_of_notMem hn

private theorem tsum_weighted_exp_sq_tendsto_atImInfty
    (w : ℤ → ℂ) (hw0 : w 0 = 1) (hw : ∀ n, ‖w n‖ ≤ 1) :
    Tendsto (fun x : ℍ ↦ ∑' n : ℤ, w n * cexp (π * I * n ^ 2 * x)) atImInfty (𝓝 1) := by
  convert tendsto_tsum_of_dominated_convergence
    (f := fun (z : ℍ) (n : ℤ) ↦ w n * cexp (π * I * n ^ 2 * z))
    (𝓕 := atImInfty)
    (g := fun k ↦ if k = 0 then 1 else 0)
    (bound := fun n : ℤ ↦ rexp (-π * n ^ 2)) ?_ ?_ ?_
  · simp
  · apply summable_ofReal.mp
    have := (summable_jacobiTheta₂_term_iff 0 I).mpr (by simp)
    rw [← summable_norm_iff, ← summable_ofReal] at this
    simp_rw [jacobiTheta₂_term, mul_zero, zero_add, mul_right_comm _ I, mul_assoc, ← sq, I_sq,
      mul_neg_one, norm_exp, re_ofReal_mul, neg_re, mul_neg, ← neg_mul, ← ofReal_intCast,
      ← ofReal_pow, ofReal_re] at this
    exact this
  · intro k
    by_cases hk : k = 0
    · subst hk
      simp [hw0]
    · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hpos : 0 < π * (k : ℝ) ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hk')
      have hk_im : Tendsto (fun z : ℍ ↦ (π * (k : ℝ) ^ 2) * z.im) atImInfty atTop :=
        tendsto_im_atImInfty.const_mul_atTop hpos
      have hk_exp : Tendsto (fun z : ℍ ↦ ‖cexp (π * I * k ^ 2 * z)‖) atImInfty (𝓝 0) := by
        simp_rw [mul_right_comm _ I, norm_exp_mul_I, mul_assoc, im_ofReal_mul, ← ofReal_intCast,
          ← ofReal_pow, im_ofReal_mul, ← mul_assoc, coe_im]
        exact tendsto_exp_neg_atTop_nhds_zero.comp hk_im
      have : Tendsto (fun z : ℍ ↦ w k * cexp (π * I * k ^ 2 * z)) atImInfty (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [norm_mul, mul_assoc, mul_left_comm, mul_comm] using (tendsto_const_nhds.mul hk_exp)
      simpa [hk] using this
  · rw [eventually_atImInfty]
    refine ⟨1, fun z hz k ↦ ?_⟩
    have hwk : ‖w k‖ ≤ 1 := hw k
    have hmul : ‖w k * cexp (π * I * k ^ 2 * z)‖ ≤ ‖cexp (π * I * k ^ 2 * z)‖ := by simpa
    refine hmul.trans ?_
    simp_rw [mul_right_comm _ I, norm_exp_mul_I]
    simpa [← ofReal_intCast, ← ofReal_pow] using le_mul_of_one_le_right (by positivity) hz

theorem jacobiTheta₂_zero_apply_tendsto_atImInfty :
    Tendsto (fun x : ℍ ↦ jacobiTheta₂ 0 x) atImInfty (𝓝 1) := by
  simpa [jacobiTheta₂, jacobiTheta₂_term, mul_zero, zero_add] using
    (tsum_weighted_exp_sq_tendsto_atImInfty (w := fun _ : ℤ ↦ (1 : ℂ)) (by simp)
      (by intro n; simp))

theorem jacobiTheta₂_half_apply_tendsto_atImInfty :
    Tendsto (fun x : ℍ ↦ jacobiTheta₂ (1 / 2 : ℂ) x) atImInfty (𝓝 1) := by
  have hΘ₄ : Tendsto (fun τ ↦ Θ₄ τ) atImInfty (𝓝 1) := by
    simpa [Θ₄, Θ₄_term] using
      (tsum_weighted_exp_sq_tendsto_atImInfty (w := fun n : ℤ ↦ (-1 : ℂ) ^ n) (by simp)
        (by intro n; simp))
  simpa [funext Θ₄_as_jacobiTheta₂] using hΘ₄

/-- The theta function `Θ₂` tends to `0` at `Im z → ∞`. -/
public theorem Θ₂_tendsto_atImInfty : Tendsto Θ₂ atImInfty (𝓝 0) := by
  rw [funext Θ₂_as_jacobiTheta₂, ← zero_mul (2 : ℂ)]
  refine Tendsto.mul ?_ jacobiTheta₂_half_mul_apply_tendsto_atImInfty
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  -- simp_rw directly below fails
  have (z : ℍ) : ‖cexp (π * I * z / 4)‖ = rexp (-π * z.im / 4) := by
    rw [mul_right_comm, mul_div_right_comm, norm_exp_mul_I]
    simp [neg_div]
  simp_rw [this]
  exact (Real.tendsto_exp_atBot).comp <|
    (tendsto_div_const_atBot_of_pos zero_lt_four).mpr
      (tendsto_im_atImInfty.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))

/-- The theta function `Θ₃` tends to `1` at `Im z → ∞`. -/
public theorem Θ₃_tendsto_atImInfty : Tendsto Θ₃ atImInfty (𝓝 1) := by
  simpa [funext Θ₃_as_jacobiTheta₂] using jacobiTheta₂_zero_apply_tendsto_atImInfty

/-- The theta function `Θ₄` tends to `1` at `Im z → ∞`. -/
public theorem Θ₄_tendsto_atImInfty : Tendsto Θ₄ atImInfty (𝓝 1) := by
  simpa [funext Θ₄_as_jacobiTheta₂] using jacobiTheta₂_half_apply_tendsto_atImInfty

/-- The function `H₂ = Θ₂^4` tends to `0` at `Im z → ∞`. -/
public theorem H₂_tendsto_atImInfty : Tendsto H₂ atImInfty (𝓝 0) := by
  change Tendsto (fun τ ↦ H₂ τ) atImInfty (𝓝 0)
  simpa [H₂] using Θ₂_tendsto_atImInfty.pow 4

/-- The function `H₃ = Θ₃^4` tends to `1` at `Im z → ∞`. -/
public theorem H₃_tendsto_atImInfty : Tendsto H₃ atImInfty (𝓝 1) := by
  change Tendsto (fun τ ↦ H₃ τ) atImInfty (𝓝 1)
  simpa [H₃] using Θ₃_tendsto_atImInfty.pow 4

/-- The function `H₄ = Θ₄^4` tends to `1` at `Im z → ∞`. -/
public theorem H₄_tendsto_atImInfty : Tendsto H₄ atImInfty (𝓝 1) := by
  change Tendsto (fun τ ↦ H₄ τ) atImInfty (𝓝 1)
  simpa [H₄] using Θ₄_tendsto_atImInfty.pow 4

/-- Jacobi's identity `H₂ + H₄ = H₃`, that is, `Θ₂⁴ + Θ₄⁴ = Θ₃⁴`. -/
public theorem jacobi_identity : H₂ + H₄ = H₃ := by
  have h_tendsto : Tendsto jacobi_f atImInfty (𝓝 0) := by
    change Tendsto (fun z => (H₂ z + H₄ z - H₃ z) ^ 2) atImInfty (𝓝 0)
    simpa using ((H₂_tendsto_atImInfty.add H₄_tendsto_atImInfty).sub H₃_tendsto_atImInfty).pow 2
  have hf0 : jacobi_f = 0 := congr_arg (·.toFun) <|
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 4) (by norm_num))
      (cuspFormOfSIFTendstoZero jacobi_f_SIF jacobi_f_MDifferentiable h_tendsto)
  ext z
  have hg2 : (jacobi_g z) ^ 2 = 0 := by simpa [jacobi_f] using congr_fun hf0 z
  simpa [jacobi_g, sub_eq_zero] using pow_eq_zero_iff two_ne_zero |>.mp hg2

noncomputable def thetaDelta_f : ℍ → ℂ := H₂ * (H₃ * H₄)

noncomputable def thetaDeltaFun : ℍ → ℂ := ((256 : ℂ)⁻¹) • (thetaDelta_f ^ 2)

/-- Pointwise factorization: `(Θ₂ * Θ₃ * Θ₄) z ^ 8 = exp(2πiz) * (g * h * k) ^ 8`, where
`g, h, k` are the Jacobi theta evaluations underlying `Θ₂, Θ₃, Θ₄`. -/
private lemma Θ_prod_pow_eight (z : ℍ) :
    (Θ₂ z * Θ₃ z * Θ₄ z) ^ 8 =
      cexp (2 * π * I * (z : ℂ)) *
        (jacobiTheta₂ ((z : ℂ) / 2) z * jacobiTheta₂ 0 z * jacobiTheta₂ (1 / 2 : ℂ) z) ^ 8 := by
  have hΘprod : Θ₂ z * Θ₃ z * Θ₄ z = cexp (π * I * (z : ℂ) / 4) *
      (jacobiTheta₂ ((z : ℂ) / 2) z * jacobiTheta₂ 0 z * jacobiTheta₂ (1 / 2 : ℂ) z) := by
    rw [Θ₂_as_jacobiTheta₂, Θ₃_as_jacobiTheta₂, Θ₄_as_jacobiTheta₂]; ring
  have hexp : cexp (π * I * (z : ℂ) / 4) ^ 8 = cexp (2 * π * I * (z : ℂ)) := by
    have h₈ := (Complex.exp_nat_mul (π * I * (z : ℂ) / 4) 8).symm
    have harg : (8 : ℂ) * (π * I * (z : ℂ) / 4) = 2 * π * I * (z : ℂ) := by ring_nf
    simpa [harg] using h₈
  rw [hΘprod, mul_pow, hexp]

/-- Pointwise factorization of `thetaDeltaFun z / exp(2π i z)` as `(g z * h z * k z)^8 / 256`. -/
private lemma thetaDeltaFun_div_exp_eq (z : ℍ) :
    thetaDeltaFun z / cexp (2 * π * I * (z : ℂ)) =
      (jacobiTheta₂ ((z : ℂ) / 2) z * jacobiTheta₂ 0 z * jacobiTheta₂ (1 / 2 : ℂ) z) ^ 8 /
        (256 : ℂ) := by
  have hfz2 : (thetaDelta_f z) ^ 2 = (Θ₂ z * Θ₃ z * Θ₄ z) ^ 8 := by
    have : thetaDelta_f z = (Θ₂ z * Θ₃ z * Θ₄ z) ^ 4 := by
      dsimp [thetaDelta_f, H₂, H₃, H₄]; ring
    rw [this]; ring
  have ha : cexp (2 * π * I * (z : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [show thetaDeltaFun z = ((256 : ℂ)⁻¹) * (thetaDelta_f z) ^ 2 by
        simp [thetaDeltaFun, Pi.smul_apply, smul_eq_mul], hfz2, Θ_prod_pow_eight z]
  field_simp

lemma thetaDeltaFun_div_exp_tendsto_atImInfty :
    Tendsto (fun z : ℍ => thetaDeltaFun z / cexp (2 * π * I * (z : ℂ))) atImInfty (𝓝 1) := by
  -- Rewrite `thetaDeltaFun / exp(2π i z) = (g*h*k)^8 / 256` and use that `g*h*k → 2`,
  -- so `(g*h*k)^8 / 256 → 2^8 / 256 = 1`.
  set g : ℍ → ℂ := fun z => jacobiTheta₂ ((z : ℂ) / 2) z
  set h : ℍ → ℂ := fun z => jacobiTheta₂ 0 z
  set k : ℍ → ℂ := fun z => jacobiTheta₂ (1 / 2 : ℂ) z
  have hghk : Tendsto (fun z : ℍ => g z * h z * k z) atImInfty (𝓝 (2 : ℂ)) := by
    have hg : Tendsto g atImInfty (𝓝 2) := jacobiTheta₂_half_mul_apply_tendsto_atImInfty
    have hh : Tendsto h atImInfty (𝓝 1) := jacobiTheta₂_zero_apply_tendsto_atImInfty
    have hk : Tendsto k atImInfty (𝓝 1) := jacobiTheta₂_half_apply_tendsto_atImInfty
    simpa [mul_assoc] using hg.mul (hh.mul hk)
  have hlim : Tendsto (fun z : ℍ => (g z * h z * k z) ^ 8 / (256 : ℂ)) atImInfty (𝓝 1) := by
    have := (hghk.pow 8).mul (tendsto_const_nhds (x := ((256 : ℂ)⁻¹)))
    simpa [div_eq_mul_inv, show ((2 : ℂ) ^ 8 * (256 : ℂ)⁻¹ = 1) by norm_num] using this
  exact hlim.congr fun z => (thetaDeltaFun_div_exp_eq z).symm

/-- Slash factorization for `thetaDelta_f = H₂ * (H₃ * H₄)` at weight 6. -/
private lemma thetaDelta_f_slash (A : SL(2, ℤ)) :
    (thetaDelta_f ∣[(6 : ℤ)] A) =
      (H₂ ∣[(2 : ℤ)] A) * ((H₃ ∣[(2 : ℤ)] A) * (H₄ ∣[(2 : ℤ)] A)) := by
  have h34 : ((H₃ * H₄) ∣[(4 : ℤ)] A) = (H₃ ∣[(2 : ℤ)] A) * (H₄ ∣[(2 : ℤ)] A) := by
    simpa [show (4 : ℤ) = 2 + 2 from rfl] using mul_slash_SL2 2 2 A H₃ H₄
  have h234 : ((H₂ * (H₃ * H₄)) ∣[(6 : ℤ)] A) =
      (H₂ ∣[(2 : ℤ)] A) * ((H₃ * H₄) ∣[(4 : ℤ)] A) := by
    simpa [show (6 : ℤ) = 2 + 4 from rfl, mul_assoc] using mul_slash_SL2 2 4 A H₂ (H₃ * H₄)
  simp [thetaDelta_f, h234, h34]

/-- Squaring removes the sign: `thetaDeltaFun ∣[12] A = thetaDeltaFun`. -/
private lemma thetaDeltaFun_slash_invariant (A : SL(2, ℤ))
    (hA : (thetaDelta_f ∣[(6 : ℤ)] A) = -thetaDelta_f) :
    (thetaDeltaFun ∣[(12 : ℤ)] A) = thetaDeltaFun := by
  have hsq : ((thetaDelta_f ^ 2) ∣[(12 : ℤ)] A) = thetaDelta_f ^ 2 := by
    simpa [pow_two, show (12 : ℤ) = 6 + 6 from rfl, hA] using
      mul_slash_SL2 6 6 A thetaDelta_f thetaDelta_f
  dsimp [thetaDeltaFun]; rw [SL_smul_slash]; simp [hsq]

/-- `Δ z / exp(2 π i z)` tends to `1` at `i∞` (the leading-coefficient identification). -/
private lemma discriminant_div_exp_tendsto_one_atImInfty :
    Tendsto (fun z : ℍ => Δ z / cexp (2 * π * I * (z : ℂ))) atImInfty (𝓝 1) := by
  refine (tendsto_atImInfty_tprod_one_sub_cexp_pow).congr fun z => ?_
  simp [Δ_eq_qProd, div_eq_mul_inv, mul_left_comm, mul_comm]

/-- `thetaDeltaFun` as a `CuspForm 𝒮ℒ 12`, built from the S/T anti-invariance of the product. -/
private noncomputable def thetaDelta_CF : CuspForm 𝒮ℒ 12 :=
  have hprod_S : (thetaDelta_f ∣[(6 : ℤ)] S) = -thetaDelta_f := by
    rw [thetaDelta_f_slash S, H₂_S_action, H₃_S_action, H₄_S_action]
    ext z
    simp [thetaDelta_f]
    ring
  have hprod_T : (thetaDelta_f ∣[(6 : ℤ)] T) = -thetaDelta_f := by
    rw [thetaDelta_f_slash T, H₂_T_action, H₃_T_action, H₄_T_action]
    ext z; simp [thetaDelta_f, mul_comm]
  cuspFormOfSIFTendstoZero
    { toFun := thetaDeltaFun
      slash_action_eq' := slash_eq_of_mem_SL_of_S_T
        (thetaDeltaFun_slash_invariant S hprod_S) (thetaDeltaFun_slash_invariant T hprod_T) }
    (by
      have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) thetaDelta_f := by
        exact H₂_SIF_MDifferentiable.mul (H₃_SIF_MDifferentiable.mul H₄_SIF_MDifferentiable)
      simpa [thetaDeltaFun, pow_two] using (hf.mul hf).const_smul ((256 : ℂ)⁻¹))
    (by
      have hf0 : Tendsto thetaDelta_f atImInfty (𝓝 0) := by
        exact (by
          simpa using H₂_tendsto_atImInfty.mul (H₃_tendsto_atImInfty.mul H₄_tendsto_atImInfty) :
          Tendsto (fun x ↦ H₂ x * (H₃ x * H₄ x)) atImInfty (𝓝 0))
      have h2 : Tendsto (fun z : ℍ => (256 : ℂ)⁻¹ * thetaDelta_f z ^ 2) atImInfty (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (hf0.pow 2)
      exact h2)

private lemma thetaDelta_CF_apply (z : ℍ) : thetaDelta_CF z = thetaDeltaFun z := rfl

/-- Jacobi's identity relating the discriminant `Δ` to the product `H₂ * H₃ * H₄`:
`Δ τ = (H₂ τ * H₃ τ * H₄ τ) ^ 2 / 256`. -/
public lemma discriminant_eq_H₂_H₃_H₄ (τ : ℍ) :
    Δ τ = ((H₂ τ) * (H₃ τ) * (H₄ τ))^2 / (256 : ℂ) := by
  -- The product `H₂ * H₃ * H₄` is anti-invariant under `S` and `T` at weight 6, so its square
  -- yields a weight-12 cusp form `thetaDelta_CF`. By 1-dimensionality of the weight-12 cusp
  -- space, `thetaDelta_CF = c • Δ`; we identify `c = 1` by comparing leading exponential decay.
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve thetaDelta_CF
  have hCFeq : (thetaDelta_CF : ℍ → ℂ) = fun z => c * Δ z := funext fun z => by
    simpa [Pi.smul_apply, smul_eq_mul] using
      congrArg (fun f : CuspForm 𝒮ℒ 12 => (f : ℍ → ℂ) z) hc.symm
  have hc_one : c = (1 : ℂ) := tendsto_nhds_unique
    (show Tendsto (fun z : ℍ => (thetaDelta_CF z) / cexp (2 * π * I * (z : ℂ))) atImInfty (𝓝 c) by
      simpa [hCFeq, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (tendsto_const_nhds.mul discriminant_div_exp_tendsto_one_atImInfty :
          Tendsto (fun z : ℍ => c * (Δ z / cexp (2 * π * I * (z : ℂ))))
            atImInfty (𝓝 (c * 1))))
    (by simpa [thetaDelta_CF_apply] using thetaDeltaFun_div_exp_tendsto_atImInfty)
  have hEqFun : thetaDeltaFun τ = Δ τ := by
    rw [← thetaDelta_CF_apply, hCFeq, hc_one]
    exact one_mul _
  simpa [thetaDeltaFun, thetaDelta_f, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_assoc, mul_left_comm, mul_comm] using hEqFun.symm

/-- The product `H₂ z * H₃ z * H₄ z` is nonzero for `z ∈ ℍ`. -/
public lemma H₂_mul_H₃_mul_H₄_ne_zero (z : ℍ) : H₂ z * H₃ z * H₄ z ≠ 0 := by
  intro h0
  exact ModularForm.discriminant_ne_zero z (by simpa [h0] using discriminant_eq_H₂_H₃_H₄ z)

/-- The function `H₂` does not vanish on `ℍ`. -/
public lemma H₂_ne_zero (z : ℍ) : H₂ z ≠ 0 := by
  simpa using (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (H₂_mul_H₃_mul_H₄_ne_zero z)).1).1

/-- The function `H₃` does not vanish on `ℍ`. -/
public lemma H₃_ne_zero (z : ℍ) : H₃ z ≠ 0 := by
  simpa using (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (H₂_mul_H₃_mul_H₄_ne_zero z)).1).2

/-- The function `H₄` does not vanish on `ℍ`. -/
public lemma H₄_ne_zero (z : ℍ) : H₄ z ≠ 0 := by
  simpa using (mul_ne_zero_iff.mp (H₂_mul_H₃_mul_H₄_ne_zero z)).2

end MathlibExt.ThetaConstants
