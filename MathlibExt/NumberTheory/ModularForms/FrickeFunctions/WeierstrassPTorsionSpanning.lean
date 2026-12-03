/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ZInQKernel/Contrib/EisensteinWt2/Combination.lean`,
`ZInQKernel/Contrib/EisensteinWt2/CTWp.lean`,
`ZInQKernel/Contrib/EisensteinWt2/CharSum.lean` and
`ZInQKernel/Contrib/EisensteinWt2/Spanning.lean`
(Deicyde/diophantine-z-q, commit a521d8c0c2240de0e9e3195419075dd27c15a534):
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jack McCarthy
-/

/-
Changes from the source files named above:

* The functions are the existing `WLight.weierstrassTorsion N v` at labels
  `v : Fin 2 → ZMod N` and the modular forms `WLight.weierstrassTorsionMF N hv`, in place of the
  source's `wpTorsion N (liftVec w)` and `wpTorsionMF`; so `cast_liftVec_vecMul`, `redSL`,
  `redSL_apply`, `vecMulEquivR`, `vecMulEquivR_apply`, `vecMul_vecMul_inv`, `wpTorsion_congr` and
  `wpComb_smul` are dropped: the
  action on labels is `WLight.labelVecMul` (with `WLight.labelVecMul_mul` and
  `WLight.labelVecMul_one`), and the slash law is `WLight.weierstrassTorsion_slash`.
* The values at `i∞` come from the `q`-expansion of `WLight.weierstrassTorsionMF` through
  `ModularFormClass.tendsto_atImInfty` and `WLight.coeff_qExpansion_weierstrassTorsionMF`, so the
  source's `WpLimit.lean` (dominated convergence for the `q`-expansion) is not adapted. The
  constant term is `1 / 12 + ζ ^ b / (1 - ζ ^ b) ^ 2`, normalized by `(2πi)⁻²`, instead of
  `-π² / 3 + ∑ₙ (b / N + n)⁻²`.
* `CharSum.lean`: `sum_char_mul_rowZ_ne_zero` is replaced by the private `zetaTermHat_ne_zero`,
  proved with Mathlib's even Hurwitz zeta function (`HurwitzZeta.hasSum_int_hurwitzZetaEven`,
  `ZMod.LFunction_def_even`, `DirichletCharacter.LFunction_eq_LSeries`) and the new private
  `tsum_one_div_add_int_sq` (from `EisensteinSeries.qExpansion_identity`), instead of the source's
  private `resEquiv` and `charTerm` lemmas; `rowZ` became the private `zetaTerm`.
  `sum_even_char_apply` became private.
* `exists_eq_cuspForm_add_wpComb` became `exists_isCuspForm_sub_sum_smul_weierstrassTorsionMF`,
  with coefficients indexed by the nonzero labels and Mathlib's `ModularForm.IsCuspForm` in place
  of `∃ g : CuspForm _ _, ⇑F = ⇑g + wpComb N W`; the corollary
  `cuspFormSubmodule_sup_span_weierstrassTorsionMF` is new.
* Made private: `wpCombMF` (as `combMF`), `ct_wpCombMF` (as `valueAtInfty_combMF_slash`),
  `cperp`, `IsPrim`, `isPrim_cperp`, `isUnit_of_isPrim_smul`, `not_isPrim_zero`, `cperp_neg`,
  `ctVec`, `ct_eq_ctVec` (as `valueAtInfty_eq_ctVec`), `ctVec_neg`, `ctVec_of_not_isPrim`,
  `ct_sub` (as `valueAtInfty_sub_slash`), `sum_eq_sum_units`, `rowZHat` (as `zetaTermHat`),
  `kerK`, `inv_apply_neg_one_eq_one`, `apply_units_inv`, `sum_units_rowZ_mul_kerK` (as
  `sum_units_zetaTerm_mul_kerK`), `ctWeight` and `sum_ctWeight_smul_cperp`.
  `sum_vecMul_eq_sum_smul_cperp` is folded into `valueAtInfty_combMF_slash`; `slash_wpComb` and
  `wpConst_liftVec` are dropped.
* Not adapted: `wpComb` and `coe_wpCombMF` (the combination is the modular form itself), and
  `wpComb_smul_of_law`, `hasSum_wpComb_qExpansion`, `hasSum_period_one` and the sequences and
  weights of the source's `Weights.lean`, which only later files of the source use.
* Dropped the namespace `ZInQ.Contrib.EisensteinWt2` for `WLight`; module-system header with
  narrow imports; `=>` became `↦`; docstrings rewritten to state every hypothesis.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.WeierstrassPTorsionModularForm
public import MathlibExt.NumberTheory.ModularForms.ValueAtCuspsGammaN
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Weight-two forms for `Γ(N)` are cusp forms plus combinations of the `℘_v`

Let `N ≥ 1` (`[NeZero N]`). For a nonzero label `v : Fin 2 → ZMod N`,
`WLight.weierstrassTorsionMF N hv` is the modular form of weight two for `Γ(N)` with underlying
function `weierstrassTorsion N v`, `τ ↦ (2πi)⁻² ℘(ℤτ + ℤ; ((v 0).val τ + (v 1).val) / N)`. This
file shows that every modular form of weight two for `Γ(N)` is a cusp form plus a `ℂ`-linear
combination of these forms.

The value at `i∞` of `weierstrassTorsion N v ∣[2] γ` is `weierstrassTorsionCoeff N (v γ) 0`, the
constant term of the expansion at the label `v γ = labelVecMul N v γ`: it is
`1 / 12 + ζ ^ b.val / (1 - ζ ^ b.val) ^ 2` if `v γ = (0, b)` and `1 / 12` otherwise, where
`ζ = exp (2πi / N)`. Write `Z(b) = ζ ^ b.val / (1 - ζ ^ b.val) ^ 2`. For coefficients `W v`, the
value at `i∞` of `(∑_v W v • ℘_v) ∣[2] γ`, where `(a, c)` is the first column of `γ`, is therefore
`(∑_v W v) / 12 + ∑_μ W (μ • (-c, a)) * Z(μ)`.

For `N ≥ 2` and every even Dirichlet character `χ` modulo `N`,
`∑_μ χ μ * Z(μ) = 2 (2πi)⁻² N² L(2, χ) ≠ 0`, by the identity
`∑ₙ 1 / (x + n) ^ 2 = (2πi) ^ 2 * (e / (1 - e) ^ 2)`, `e = exp (2πix)`, for real `x ∉ ℤ`, and the
even Hurwitz zeta function. So convolution with `Z` on the units of `ZMod N` is invertible on even
functions, and coefficients built from the inverse kernel match the values of any `F` at the cusps
up to a constant. That constant vanishes by the weight-two relation
`ModularForm.eq_zero_of_forall_valueAtInfty_slash_eq`, and
`ModularForm.isCuspForm_iff_forall_valueAtInfty_slash_eq_zero` concludes.

## Main results

* `WLight.valueAtInfty_weierstrassTorsion`, `WLight.valueAtInfty_weierstrassTorsion_slash`: the
  values at `i∞` of `℘_v` and of `℘_v ∣[2] γ`.
* `WLight.exists_isCuspForm_sub_sum_smul_weierstrassTorsionMF`: every `F` of weight two for `Γ(N)`
  is a cusp form plus `∑_v W v • weierstrassTorsionMF N v` for some coefficients `W v`.
* `WLight.cuspFormSubmodule_sup_span_weierstrassTorsionMF`: the cusp forms and the forms
  `weierstrassTorsionMF N v` together span the modular forms of weight two for `Γ(N)`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  228, Springer, 2005, Section 4.6, *Eisenstein series of weight 2*.
-/

public section

noncomputable section

open Complex Matrix CongruenceSubgroup ModularForm Filter
open UpperHalfPlane hiding I
open scoped Real MatrixGroups Topology

namespace WLight

section ValueAtInfty

variable {N : ℕ} [NeZero N]

private lemma tendsto_weierstrassTorsion_atImInfty {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    Tendsto (weierstrassTorsion N v) atImInfty (𝓝 (weierstrassTorsionCoeff N v 0)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hper : (N : ℝ) ∈ (Γ(N) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  have h := ModularFormClass.tendsto_atImInfty (weierstrassTorsionMF N hv) hN hper
  rwa [coeff_qExpansion_weierstrassTorsionMF, coe_weierstrassTorsionMF] at h

/-- **The value of `℘_v` at `i∞`.** For `N ≥ 1` and a nonzero label `v : Fin 2 → ZMod N`, the
value at `i∞` of `weierstrassTorsion N v` is the constant term `weierstrassTorsionCoeff N v 0` of
its expansion in powers of `q_N = exp (2πiτ / N)`. -/
theorem valueAtInfty_weierstrassTorsion {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    valueAtInfty (weierstrassTorsion N v) = weierstrassTorsionCoeff N v 0 :=
  (tendsto_weierstrassTorsion_atImInfty hv).limUnder_eq

/-- **The values of `℘_v` at the cusps.** For `N ≥ 1`, a nonzero label `v : Fin 2 → ZMod N` and
`γ ∈ SL₂(ℤ)`, the value at `i∞` of `weierstrassTorsion N v ∣[2] γ` is
`weierstrassTorsionCoeff N (v γ) 0`, where `v γ = labelVecMul N v γ`. -/
theorem valueAtInfty_weierstrassTorsion_slash {v : Fin 2 → ZMod N} (hv : v ≠ 0)
    (γ : SL(2, ℤ)) :
    valueAtInfty (weierstrassTorsion N v ∣[(2 : ℤ)] γ) =
      weierstrassTorsionCoeff N (labelVecMul N v γ) 0 := by
  rw [weierstrassTorsion_slash, valueAtInfty_weierstrassTorsion (labelVecMul_ne_zero hv γ)]

end ValueAtInfty

section Series

/-- For a real `x` with `x + n ≠ 0` for every integer `n`,
`∑ₙ 1 / (x + n) ^ 2 = (2πi) ^ 2 * (e / (1 - e) ^ 2)` with `e = exp (2πix)`: the identity
`EisensteinSeries.qExpansion_identity` on the upper half-plane, in the limit `x + it → x`. -/
private lemma tsum_one_div_add_int_sq {x : ℝ} (hx : ∀ n : ℤ, x + n ≠ 0) :
    ∑' n : ℤ, 1 / ((x : ℂ) + n) ^ 2 =
      (2 * π * I) ^ 2 * (cexp (2 * π * I * x) / (1 - cexp (2 * π * I * x)) ^ 2) := by
  have hx' (n : ℤ) : (x : ℂ) + n ≠ 0 := by
    have h : ((x + n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx n)
    simpa using h
  have hlim (n : ℤ) : Tendsto (fun t : ℝ ↦ 1 / ((x : ℂ) + t * I + n) ^ 2) (𝓝[>] 0)
      (𝓝 (1 / ((x : ℂ) + n) ^ 2)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ 1 / ((x : ℂ) + t * I + n) ^ 2) 0 :=
      continuousAt_const.div (by fun_prop) (by simpa using pow_ne_zero 2 (hx' n))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Summable fun n : ℤ ↦ 1 / |(n : ℝ) + x| ^ 2 := by
    simpa using (Real.summable_one_div_int_add_rpow x 2).mpr one_lt_two
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ n : ℤ,
      ‖1 / ((x : ℂ) + t * I + n) ^ 2‖ ≤ 1 / |(n : ℝ) + x| ^ 2 := by
    refine Eventually.of_forall fun t n ↦ ?_
    have hpos : 0 < |(n : ℝ) + x| := abs_pos.mpr (by rw [add_comm]; exact hx n)
    have hre : |(n : ℝ) + x| ≤ ‖(x : ℂ) + t * I + n‖ := by
      have h := Complex.abs_re_le_norm ((x : ℂ) + t * I + n)
      have h' : ((x : ℂ) + t * I + n).re = (n : ℝ) + x := by
        simp only [add_re, ofReal_re, mul_re, Complex.I_re, Complex.I_im, ofReal_im, intCast_re]
        ring
      rwa [h'] at h
    rw [norm_div, norm_one, norm_pow]
    exact one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hre 2)
  have hT := tendsto_tsum_of_dominated_convergence
    (f := fun (t : ℝ) (n : ℤ) ↦ 1 / ((x : ℂ) + t * I + n) ^ 2) hsum hlim hbound
  have hE : (fun t : ℝ ↦ ∑' n : ℤ, 1 / ((x : ℂ) + t * I + n) ^ 2) =ᶠ[𝓝[>] 0]
      fun t ↦ (2 * π * I) ^ 2 * (cexp (2 * π * I * ((x : ℂ) + t * I)) /
        (1 - cexp (2 * π * I * ((x : ℂ) + t * I))) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have him : 0 < ((x : ℂ) + t * I).im := by simpa using ht
    have h1 : ∑' n : ℤ, 1 / ((x : ℂ) + t * I + n) ^ 2 =
        (-2 * π * I) ^ 2 / (Nat.factorial 1 : ℂ) *
          ∑' n : ℕ, (n : ℂ) ^ 1 * cexp (2 * π * I * ((x : ℂ) + t * I)) ^ n :=
      EisensteinSeries.qExpansion_identity le_rfl (UpperHalfPlane.mk _ him)
    have h2 : ∑' n : ℕ, (n : ℂ) ^ 1 * cexp (2 * π * I * ((x : ℂ) + t * I)) ^ n =
        cexp (2 * π * I * ((x : ℂ) + t * I)) /
          (1 - cexp (2 * π * I * ((x : ℂ) + t * I))) ^ 2 := by
      simp only [pow_one]
      exact (hasSum_coe_mul_geometric_of_norm_lt_one
        (norm_exp_two_pi_I_lt_one (UpperHalfPlane.mk _ him))).tsum_eq
    rw [h1, h2, Nat.factorial_one, Nat.cast_one, div_one]
    ring
  have h2πi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have he1 : 1 - cexp (2 * π * I * x) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have h : (2 * π * I : ℂ) * x = (2 * π * I) * n := by rw [hn]; ring
    have hxn : x = n := by exact_mod_cast mul_left_cancel₀ h2πi h
    exact hx (-n) (by rw [hxn]; push_cast; ring)
  have hR : Tendsto (fun t : ℝ ↦ (2 * π * I) ^ 2 * (cexp (2 * π * I * ((x : ℂ) + t * I)) /
      (1 - cexp (2 * π * I * ((x : ℂ) + t * I))) ^ 2)) (𝓝[>] 0)
      (𝓝 ((2 * π * I) ^ 2 * (cexp (2 * π * I * x) / (1 - cexp (2 * π * I * x)) ^ 2))) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (2 * π * I) ^ 2 *
        (cexp (2 * π * I * ((x : ℂ) + t * I)) /
          (1 - cexp (2 * π * I * ((x : ℂ) + t * I))) ^ 2)) 0 :=
      continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop)
        (by simpa using pow_ne_zero 2 he1))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hT.congr' hE) hR

end Series

section Kernel

variable {N : ℕ} [NeZero N]

/-- `Z(b) = ζ ^ b.val / (1 - ζ ^ b.val) ^ 2` with `ζ = exp (2πi / N)`. -/
private def zetaTerm (N : ℕ) (b : ZMod N) : ℂ :=
  cexp (2 * π * I / N) ^ b.val / (1 - cexp (2 * π * I / N) ^ b.val) ^ 2

omit [NeZero N] in
private lemma weierstrassTorsionCoeff_zero (u : Fin 2 → ZMod N) :
    weierstrassTorsionCoeff N u 0 = 1 / 12 + if u 0 = 0 then zetaTerm N (u 1) else 0 := by
  rw [weierstrassTorsionCoeff, ite_eq_left rfl]
  rfl

/-- For `μ ≠ 0`, `Z(μ) = 2 (2πi)⁻² ζ_even(μ / N, 2)`, with `ζ_even` the even Hurwitz zeta
function. -/
private lemma zetaTerm_eq_hurwitzZetaEven {μ : ZMod N} (hμ : μ ≠ 0) :
    zetaTerm N μ = 2 * ((2 * π * I) ^ 2)⁻¹ *
      HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle μ) 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hval : (0 : ℝ) < μ.val := by
    exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hμ ((ZMod.val_eq_zero μ).mp h)
  have hlt : (μ.val : ℝ) < N := by exact_mod_cast ZMod.val_lt μ
  set x : ℝ := (μ.val : ℝ) / N with hxdef
  have hx0 : 0 < x := div_pos hval hNpos
  have hx1 : x < 1 := (div_lt_one hNpos).mpr hlt
  have hx (n : ℤ) : x + n ≠ 0 := by
    intro h
    have h1 : (0 : ℤ) < -n := by exact_mod_cast (show (0 : ℝ) < -(n : ℝ) by linarith)
    have h2 : -n < (1 : ℤ) := by exact_mod_cast (show -(n : ℝ) < 1 by linarith)
    omega
  have h2πi : ((2 * π * I) ^ 2 : ℂ) ≠ 0 :=
    pow_ne_zero 2 (by simp [Real.pi_ne_zero, I_ne_zero])
  have he : cexp (2 * π * I / N) ^ μ.val = cexp (2 * π * I * x) := by
    rw [← Complex.exp_nat_mul, hxdef]
    congr 1
    push_cast
    ring
  have hterm (n : ℤ) : 1 / ((|(n : ℝ) + x| : ℝ) : ℂ) ^ (2 : ℂ) / 2 =
      1 / ((x : ℂ) + n) ^ 2 / 2 := by
    have h : ((|(n : ℝ) + x| : ℝ) : ℂ) ^ (2 : ℂ) = ((x : ℂ) + n) ^ 2 := by
      rw [Complex.cpow_ofNat, ← Complex.ofReal_pow, sq_abs]
      push_cast
      ring
    rw [h]
  have hH := (HurwitzZeta.hasSum_int_hurwitzZetaEven x (s := 2) (by norm_num)).tsum_eq
  rw [tsum_congr hterm, tsum_div_const, tsum_one_div_add_int_sq hx] at hH
  rw [zetaTerm, he, ZMod.toAddCircle_apply, ← hxdef, ← hH]
  field_simp

/-- `Ẑ(χ) = ∑_μ χ μ * Z(μ)`. -/
private def zetaTermHat (χ : DirichletCharacter ℂ N) : ℂ := ∑ μ : ZMod N, χ μ * zetaTerm N μ

/-- For `N ≥ 2` and an even character `χ`, `Ẑ(χ) = 2 (2πi)⁻² N² L(2, χ) ≠ 0`. -/
private lemma zetaTermHat_ne_zero (hN : 2 ≤ N) {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = 1) :
    zetaTermHat χ ≠ 0 := by
  have : Fact (1 < N) := ⟨hN⟩
  have hχ0 : χ 0 = 0 := MulChar.map_nonunit χ not_isUnit_zero
  have hsum : zetaTermHat χ = 2 * ((2 * π * I) ^ 2)⁻¹ *
      ∑ μ : ZMod N, χ μ * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle μ) 2 := by
    rw [zetaTermHat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    by_cases hμ : μ = 0
    · rw [hμ, hχ0]
      ring
    · rw [zetaTerm_eq_hurwitzZetaEven hμ]
      ring
  have hL : DirichletCharacter.LFunction χ 2 = (N : ℂ) ^ (-(2 : ℂ)) *
      ∑ μ : ZMod N, χ μ * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle μ) 2 :=
    ZMod.LFunction_def_even (DirichletCharacter.Even.to_fun hχ) 2
  have hL0 : DirichletCharacter.LFunction χ 2 ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ (by norm_num)
  rw [hsum]
  refine mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 ?_))) fun h ↦ ?_
  · simp [Real.pi_ne_zero, I_ne_zero]
  · exact hL0 (by rw [hL, h, mul_zero])

omit [NeZero N] in
private lemma inv_apply_neg_one_eq_one {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = 1) :
    χ⁻¹ (-1) = 1 := by
  rw [MulChar.inv_apply_eq_inv', hχ, inv_one]

omit [NeZero N] in
private lemma apply_units_inv (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = χ⁻¹ (u : ZMod N) := by
  rw [MulChar.inv_apply_eq_inv']
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

/-- A sum over `ZMod N` of a function vanishing off the units is a sum over the units. -/
private lemma sum_eq_sum_units (f : ZMod N → ℂ) (hf : ∀ μ, ¬ IsUnit μ → f μ = 0) :
    ∑ μ : ZMod N, f μ = ∑ u : (ZMod N)ˣ, f u := by
  classical
  rw [show (∑ u : (ZMod N)ˣ, f u) = ∑ μ ∈ (Finset.univ : Finset (ZMod N)ˣ).map
      ⟨Units.val, Units.val_injective⟩, f μ from
      (Finset.sum_map Finset.univ ⟨Units.val, Units.val_injective⟩ f).symm]
  exact (Finset.sum_subset (Finset.subset_univ _) fun μ _ hμ ↦ hf μ fun hu ↦
    hμ (Finset.mem_map.mpr ⟨hu.unit, Finset.mem_univ _, rfl⟩)).symm

/-- The sum of `χ a` over the even characters `χ` modulo `N`. -/
private lemma sum_even_char_apply (a : ZMod N) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N ↦ χ (-1) = 1), χ a =
      (N.totient : ℂ) / 2 * ((if a = 1 then 1 else 0) + (if a = -1 then 1 else 0)) := by
  have key (χ : DirichletCharacter ℂ N) :
      (if χ (-1) = 1 then χ a else 0) = (χ a + χ (-a)) / 2 := by
    rw [← neg_one_mul a, map_mul]
    split_ifs with h
    · rw [h]
      ring
    · rw [χ.even_or_odd.resolve_left h]
      ring
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun χ _ ↦ key χ), ← Finset.sum_div,
    Finset.sum_add_distrib, DirichletCharacter.sum_characters_eq ℂ a,
    DirichletCharacter.sum_characters_eq ℂ (-a)]
  simp only [neg_eq_iff_eq_neg]
  split_ifs <;> ring

/-- The convolution inverse of `Z` on even functions on the units of `ZMod N`. -/
private def kerK (N : ℕ) [NeZero N] (ν : ZMod N) : ℂ :=
  ((N.totient : ℂ))⁻¹ * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N ↦ χ (-1) = 1),
    χ ν / zetaTermHat χ⁻¹

/-- **The kernel identity**: for `N ≥ 2`, `∑_u Z(u) K(a u⁻¹) = ([a = 1] + [a = -1]) / 2`. -/
private lemma sum_units_zetaTerm_mul_kerK (hN : 2 ≤ N) (a : ZMod N) :
    ∑ u : (ZMod N)ˣ, zetaTerm N u * kerK N (a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) =
      (1 / 2 : ℂ) * ((if a = 1 then 1 else 0) + (if a = -1 then 1 else 0)) := by
  have hφ : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
  have hterm (χ : DirichletCharacter ℂ N) (hχ : χ (-1) = 1) :
      ∑ u : (ZMod N)ˣ, zetaTerm N u * (χ (a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) /
        zetaTermHat χ⁻¹) = χ a := by
    have hne : zetaTermHat χ⁻¹ ≠ 0 := zetaTermHat_ne_zero hN (inv_apply_neg_one_eq_one hχ)
    have hsum : ∑ u : (ZMod N)ˣ, χ⁻¹ (u : ZMod N) * zetaTerm N u = zetaTermHat χ⁻¹ := by
      rw [zetaTermHat, sum_eq_sum_units]
      intro μ hμ
      rw [MulChar.map_nonunit _ hμ, zero_mul]
    have h : ∑ u : (ZMod N)ˣ, zetaTerm N u * (χ (a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) /
        zetaTermHat χ⁻¹) = χ a * (∑ u : (ZMod N)ˣ, χ⁻¹ (u : ZMod N) * zetaTerm N u) /
          zetaTermHat χ⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_mul, apply_units_inv]
      ring
    rw [h, hsum]
    field_simp
  have hswap : ∑ u : (ZMod N)ˣ, zetaTerm N u * kerK N (a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) =
      ((N.totient : ℂ))⁻¹ * ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ N ↦ χ (-1) = 1),
        ∑ u : (ZMod N)ˣ, zetaTerm N u * (χ (a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) /
          zetaTermHat χ⁻¹) := by
    simp only [kerK, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  rw [hswap, Finset.sum_congr rfl fun χ hχ ↦ hterm χ (Finset.mem_filter.mp hχ).2,
    sum_even_char_apply]
  field_simp

end Kernel

section Spanning

variable {N : ℕ} [NeZero N]

/-- `(-c, a)` for the first column `(a, c)` of `γ`, modulo `N`. -/
private def cperp (N : ℕ) (γ : SL(2, ℤ)) : Fin 2 → ZMod N :=
  ![-((γ 1 0 : ℤ) : ZMod N), ((γ 0 0 : ℤ) : ZMod N)]

/-- Primitive vectors of `(ZMod N)²`. -/
private def IsPrim (p : Fin 2 → ZMod N) : Prop := ∃ s : Fin 2 → ZMod N, p 0 * s 0 + p 1 * s 1 = 1

omit [NeZero N] in
private lemma isPrim_cperp (γ : SL(2, ℤ)) : IsPrim (cperp N γ) := by
  refine ⟨![((γ 0 1 : ℤ) : ZMod N), ((γ 1 1 : ℤ) : ZMod N)], ?_⟩
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  have h := congrArg (fun z : ℤ ↦ (z : ZMod N)) hdet
  push_cast at h
  simp only [cperp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination h

omit [NeZero N] in
private lemma isUnit_of_isPrim_smul {μ : ZMod N} {p : Fin 2 → ZMod N} (h : IsPrim (μ • p)) :
    IsUnit μ := by
  obtain ⟨s, hs⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  exact isUnit_iff_exists_inv.mpr ⟨p 0 * s 0 + p 1 * s 1, by linear_combination hs⟩

omit [NeZero N] in
private lemma not_isPrim_zero (hN : 2 ≤ N) : ¬ IsPrim (0 : Fin 2 → ZMod N) := by
  rintro ⟨s, hs⟩
  have : Fact (1 < N) := ⟨hN⟩
  simp at hs

omit [NeZero N] in
private lemma cperp_neg (γ : SL(2, ℤ)) : cperp N (-γ) = -cperp N γ := by
  funext i
  fin_cases i <;> simp [cperp, Matrix.SpecialLinearGroup.coe_neg]

open Classical in
/-- The values of `F` at the cusps, as a function of `cperp`. -/
private def ctVec (F : ModularForm Γ(N) 2) (p : Fin 2 → ZMod N) : ℂ :=
  if h : ∃ γ : SL(2, ℤ), cperp N γ = p then valueAtInfty (⇑F ∣[(2 : ℤ)] h.choose) else 0

private lemma valueAtInfty_eq_ctVec (F : ModularForm Γ(N) 2) (γ : SL(2, ℤ)) :
    valueAtInfty (⇑F ∣[(2 : ℤ)] γ) = ctVec F (cperp N γ) := by
  have h : ∃ γ' : SL(2, ℤ), cperp N γ' = cperp N γ := ⟨γ, rfl⟩
  have hc := h.choose_spec
  have h0 : ((h.choose 0 0 : ℤ) : ZMod N) = ((γ 0 0 : ℤ) : ZMod N) := by
    simpa [cperp] using congrFun hc 1
  have h1 : ((h.choose 1 0 : ℤ) : ZMod N) = ((γ 1 0 : ℤ) : ZMod N) := by
    simpa [cperp] using congrFun hc 0
  simp only [ctVec, h, ↓reduceDIte]
  exact (valueAtInfty_slash_eq_of_col F h0 h1).symm

private lemma ctVec_neg (F : ModularForm Γ(N) 2) (p : Fin 2 → ZMod N) :
    ctVec F (-p) = ctVec F p := by
  by_cases h : ∃ γ : SL(2, ℤ), cperp N γ = p
  · obtain ⟨γ, rfl⟩ := h
    rw [← cperp_neg, ← valueAtInfty_eq_ctVec, ← valueAtInfty_eq_ctVec,
      valueAtInfty_slash_neg _ even_two]
  · have h' : ¬ ∃ γ : SL(2, ℤ), cperp N γ = -p := by
      rintro ⟨γ, hγ⟩
      exact h ⟨-γ, by rw [cperp_neg, hγ, neg_neg]⟩
    simp only [ctVec, h, h', ↓reduceDIte]

omit [NeZero N] in
private lemma ctVec_of_not_isPrim (F : ModularForm Γ(N) 2) {p : Fin 2 → ZMod N}
    (hp : ¬ IsPrim p) : ctVec F p = 0 := by
  have h : ¬ ∃ γ : SL(2, ℤ), cperp N γ = p := by
    rintro ⟨γ, rfl⟩
    exact hp (isPrim_cperp γ)
  simp only [ctVec, h, ↓reduceDIte]

/-- The modular form `∑_{v ≠ 0} W v • weierstrassTorsionMF N v`. -/
private def combMF (W : (Fin 2 → ZMod N) → ℂ) : ModularForm Γ(N) 2 :=
  ∑ v : {v : Fin 2 → ZMod N // v ≠ 0}, W v • weierstrassTorsionMF N v.2

/-- Right multiplication by `γ ∈ SL₂(ℤ)` as a permutation of the labels. -/
private def labelVecMulEquiv (γ : SL(2, ℤ)) : (Fin 2 → ZMod N) ≃ (Fin 2 → ZMod N) where
  toFun v := labelVecMul N v γ
  invFun v := labelVecMul N v γ⁻¹
  left_inv v := by
    change labelVecMul N (labelVecMul N v γ) γ⁻¹ = v
    rw [← labelVecMul_mul, mul_inv_cancel, labelVecMul_one]
  right_inv v := by
    change labelVecMul N (labelVecMul N v γ⁻¹) γ = v
    rw [← labelVecMul_mul, inv_mul_cancel, labelVecMul_one]

/-- The values at the cusps of `combMF W`, for a weight `W` with `W 0 = 0`. -/
private lemma valueAtInfty_combMF_slash (W : (Fin 2 → ZMod N) → ℂ) (hW0 : W 0 = 0)
    (γ : SL(2, ℤ)) :
    valueAtInfty (⇑(combMF W) ∣[(2 : ℤ)] γ) =
      (1 / 12 : ℂ) * ∑ v, W v + ∑ μ : ZMod N, W (μ • cperp N γ) * zetaTerm N μ := by
  -- the slashed form, term by term
  have hfun : ⇑(combMF W) ∣[(2 : ℤ)] γ = fun τ ↦
      ∑ v : {v : Fin 2 → ZMod N // v ≠ 0}, W v * weierstrassTorsion N (labelVecMul N v γ) τ := by
    funext τ
    rw [SL_slash_apply, combMF, FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coe_weierstrassTorsionMF, mul_assoc,
      ← SL_slash_apply, weierstrassTorsion_slash]
  have hlim : Tendsto (⇑(combMF W) ∣[(2 : ℤ)] γ) atImInfty
      (𝓝 (∑ v : {v : Fin 2 → ZMod N // v ≠ 0},
        W v * weierstrassTorsionCoeff N (labelVecMul N v γ) 0)) := by
    rw [hfun]
    exact tendsto_finsetSum _ fun v _ ↦
      (tendsto_weierstrassTorsion_atImInfty (labelVecMul_ne_zero v.2 γ)).const_mul _
  refine hlim.limUnder_eq.trans ?_
  -- the sum over the nonzero labels is the sum over all labels
  have hsub : ∑ v : {v : Fin 2 → ZMod N // v ≠ 0},
      W v * weierstrassTorsionCoeff N (labelVecMul N v γ) 0 =
      ∑ v, W v * weierstrassTorsionCoeff N (labelVecMul N v γ) 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (a := (0 : Fin 2 → ZMod N)), hW0, zero_mul, zero_add]
  rw [hsub]
  simp only [weierstrassTorsionCoeff_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · -- substitute `u = v γ`, then split `u = (u₀, u₁)`
    rw [← (labelVecMulEquiv γ).symm.sum_comp]
    simp only [labelVecMulEquiv, Equiv.coe_fn_symm_mk]
    simp only [← labelVecMul_mul, inv_mul_cancel, labelVecMul_one]
    rw [← (finTwoArrowEquiv (ZMod N)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 2
    funext i
    rw [labelVecMul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases i <;> simp [cperp]

/-- The weight matching the values of `F` at the cusps. -/
private def ctWeight (F : ModularForm Γ(N) 2) (p : Fin 2 → ZMod N) : ℂ :=
  if p = 0 then 0 else ∑ ν : ZMod N, kerK N ν * ctVec F (ν • p)

/-- **The values of `F` at the cusps are reproduced by `ctWeight F`**, for `N ≥ 2`. -/
private lemma sum_ctWeight_smul_cperp (hN : 2 ≤ N) (F : ModularForm Γ(N) 2) (γ : SL(2, ℤ)) :
    ∑ μ : ZMod N, ctWeight F (μ • cperp N γ) * zetaTerm N μ = valueAtInfty (⇑F ∣[(2 : ℤ)] γ) := by
  set p := cperp N γ with hp
  have hx0 : ctVec F 0 = 0 := ctVec_of_not_isPrim F (not_isPrim_zero hN)
  have h1 (μ : ZMod N) : ctWeight F (μ • p) = ∑ ν, kerK N ν * ctVec F ((ν * μ) • p) := by
    by_cases hμ : μ • p = 0
    · simp only [ctWeight, hμ, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [mul_smul, hμ, smul_zero, hx0, mul_zero]
    · simp only [ctWeight, hμ, ↓reduceIte, mul_smul]
  have h2 (μ : ZMod N) (hμ : ¬ IsUnit μ) :
      (∑ ν, kerK N ν * ctVec F ((ν * μ) • p)) * zetaTerm N μ = 0 := by
    rw [Finset.sum_eq_zero fun ν _ ↦ ?_, zero_mul]
    rw [ctVec_of_not_isPrim F, mul_zero]
    intro hpr
    exact hμ (isUnit_of_mul_isUnit_right (isUnit_of_isPrim_smul hpr))
  have h4 (u : (ZMod N)ˣ) : ∑ ν, kerK N ν * ctVec F ((ν * (u : ZMod N)) • p) =
      ∑ b, kerK N (b * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) * ctVec F (b • p) := by
    refine Fintype.sum_equiv (Units.mulRight u) _ _ fun ν ↦ ?_
    simp only [Units.mulRight_apply, mul_assoc, Units.mul_inv, mul_one]
  have hstep : ∑ μ : ZMod N, ctWeight F (μ • p) * zetaTerm N μ =
      ∑ b : ZMod N, ctVec F (b • p) *
        ∑ u : (ZMod N)ˣ, zetaTerm N u * kerK N (b * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
    simp only [h1]
    rw [sum_eq_sum_units _ h2]
    simp only [h4, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  rw [hstep]
  simp only [sum_units_zetaTerm_mul_kerK hN, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [one_smul, _root_.neg_smul, one_smul, ctVec_neg, valueAtInfty_eq_ctVec F γ, ← hp]
  ring

private lemma valueAtInfty_sub_slash (F G : ModularForm Γ(N) 2) (γ : SL(2, ℤ)) :
    valueAtInfty (⇑(F - G) ∣[(2 : ℤ)] γ) =
      valueAtInfty (⇑F ∣[(2 : ℤ)] γ) - valueAtInfty (⇑G ∣[(2 : ℤ)] γ) := by
  have h : ⇑(F - G) ∣[(2 : ℤ)] γ = ⇑F ∣[(2 : ℤ)] γ - ⇑G ∣[(2 : ℤ)] γ := by
    rw [FunLike.coe_sub, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
      ← sub_eq_add_neg]
  rw [h]
  exact ((tendsto_slash_atImInfty F γ).sub (tendsto_slash_atImInfty G γ)).limUnder_eq

/-- **Weight-two forms for `Γ(N)` are cusp forms plus combinations of the `℘_v`.** For `N ≥ 1`
and a modular form `F` of weight two for `Γ(N)`, there are coefficients `W v ∈ ℂ`, one for each
nonzero label `v : Fin 2 → ZMod N`, such that `F - ∑_v W v • weierstrassTorsionMF N v` is a cusp
form. -/
theorem exists_isCuspForm_sub_sum_smul_weierstrassTorsionMF (F : ModularForm Γ(N) 2) :
    ∃ W : {v : Fin 2 → ZMod N // v ≠ 0} → ℂ,
      (F - ∑ v, W v • weierstrassTorsionMF N v.2).IsCuspForm := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have hN1 : N = 1 := by
      have := NeZero.ne N
      omega
    subst hN1
    refine ⟨0, ?_⟩
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
    have hconst (γ : SL(2, ℤ)) :
        valueAtInfty (⇑F ∣[(2 : ℤ)] γ) = valueAtInfty (⇑F ∣[(2 : ℤ)] (1 : SL(2, ℤ))) :=
      valueAtInfty_slash_eq_of_col F (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have h0 := eq_zero_of_forall_valueAtInfty_slash_eq F _ hconst
    exact (isCuspForm_iff_forall_valueAtInfty_slash_eq_zero F).mpr fun γ ↦ (hconst γ).trans h0
  · have hW0 : ctWeight F 0 = 0 := by simp [ctWeight]
    refine ⟨fun v ↦ ctWeight F v, ?_⟩
    change (F - combMF (ctWeight F)).IsCuspForm
    have hct (γ : SL(2, ℤ)) : valueAtInfty (⇑(F - combMF (ctWeight F)) ∣[(2 : ℤ)] γ) =
        -((1 / 12 : ℂ) * ∑ v, ctWeight F v) := by
      rw [valueAtInfty_sub_slash, valueAtInfty_combMF_slash _ hW0,
        sum_ctWeight_smul_cperp hN F γ]
      ring
    have h0 := eq_zero_of_forall_valueAtInfty_slash_eq _ _ hct
    exact (isCuspForm_iff_forall_valueAtInfty_slash_eq_zero _).mpr fun γ ↦ (hct γ).trans h0

/-- **`M₂(Γ(N))` is spanned by the cusp forms and the `℘_v`.** For `N ≥ 1`, the cusp forms of
weight two for `Γ(N)` and the forms `weierstrassTorsionMF N v`, `v : Fin 2 → ZMod N` nonzero,
together span the space of modular forms of weight two for `Γ(N)`. -/
theorem cuspFormSubmodule_sup_span_weierstrassTorsionMF :
    cuspFormSubmodule Γ(N) 2 ⊔ Submodule.span ℂ
      (Set.range fun v : {v : Fin 2 → ZMod N // v ≠ 0} ↦ weierstrassTorsionMF N v.2) = ⊤ := by
  refine eq_top_iff.mpr fun F _ ↦ ?_
  obtain ⟨W, hW⟩ := exists_isCuspForm_sub_sum_smul_weierstrassTorsionMF F
  rw [show F = (F - ∑ v, W v • weierstrassTorsionMF N v.2) +
    ∑ v, W v • weierstrassTorsionMF N v.2 by abel]
  refine Submodule.add_mem_sup hW (Submodule.sum_mem _ fun v _ ↦ ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

end Spanning

end WLight
