/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Backward bifurcation in the `bistableParams` family

For the leaky-vaccine model of `Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation`
(Tegegn and Terefe, arXiv:2311.18369v3, Eq. (11)), varying the transmission rate `β` in
`bistableParams` (`ρ = 3/4`), for every `ε > 0` there is a rate with `1 - ε < R₀ < 1` for which
an equilibrium with all entries positive lies within `ε` of the disease-free state. The proof
fixes the force of infection `λ`, solves the linear `S`, `V` equations for `S(λ)`, `V(λ)`,
sets `β(λ)` to make `λ` consistent, and picks `λ = min (1/8) (ε/400)`.

## Main definitions

* `D`, `Sfun`, `Vfun`, `P4`, `Q4`, `betafun`, `xfun`: the denominator, susceptible and
  vaccinated susceptibles, numerator and denominator of `β(λ)`, the rate and the state as
  functions of `λ`.

## Main results

* `backwardBifurcation_bistableParams`: the backward bifurcation (Theorem 3.7, for that family).

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.7, and Appendix C.
-/

@[expose] public section

open Matrix

namespace Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcationBackwardBifurcationBistableParams

open Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation

private def D (lam : ℝ) : ℝ := 60 * lam ^ 2 + 201 * lam + 61

private noncomputable def Sfun (lam : ℝ) : ℝ := 40 * (3 + 11 * lam) / (3 * D lam)

private noncomputable def Vfun (lam : ℝ) : ℝ := 160 * (45 + 4 * lam) / (3 * D lam)

private def P4 (lam : ℝ) : ℝ := 434302920 + 509059980 * lam + 230599820 * lam ^ 2

private def Q4 (lam : ℝ) : ℝ := 29808240 + 96049800 * lam

private noncomputable def betafun (lam : ℝ) : ℝ := P4 lam / Q4 lam

private noncomputable def xfun (lam : ℝ) : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim ![lam * Sfun lam, 3 * lam * Sfun lam, lam * Vfun lam / 7,
      2 * lam * Vfun lam / 21]
    ![Sfun lam, Vfun lam, lam * (3 / 2 * Sfun lam + 5 / 28 * Vfun lam),
      lam * (2 * Sfun lam + 1 / 2 * Vfun lam)]

private theorem D_pos (lam : ℝ) (hlam : 0 ≤ lam) : 0 < D lam := by
  unfold D
  positivity

private theorem D_ne (lam : ℝ) (hlam : 0 ≤ lam) : D lam ≠ 0 :=
  (D_pos lam hlam).ne'

private theorem Q4_pos (lam : ℝ) (hlam : 0 ≤ lam) : 0 < Q4 lam := by
  unfold Q4
  linarith

private theorem Q4_ne (lam : ℝ) (hlam : 0 ≤ lam) : Q4 lam ≠ 0 :=
  (Q4_pos lam hlam).ne'

private theorem Sfun_pos (lam : ℝ) (hlam : 0 ≤ lam) : 0 < Sfun lam := by
  unfold Sfun D
  positivity

private theorem Vfun_pos (lam : ℝ) (hlam : 0 ≤ lam) : 0 < Vfun lam := by
  unfold Vfun D
  positivity

private theorem Sfun_le_one (lam : ℝ) (hlam : 0 ≤ lam) : Sfun lam ≤ 1 := by
  have hD : 0 < 3 * D lam := by
    have := D_pos lam hlam
    positivity
  unfold Sfun
  rw [div_le_one hD]
  unfold D
  nlinarith [sq_nonneg lam, hlam]

private theorem Vfun_le_40 (lam : ℝ) (hlam : 0 ≤ lam) : Vfun lam ≤ 40 := by
  have hD : 0 < 3 * D lam := by
    have := D_pos lam hlam
    positivity
  unfold Vfun
  rw [div_le_iff₀ hD]
  unfold D
  nlinarith [sq_nonneg lam, hlam]

private theorem xfun_pos (lam : ℝ) (hlam : 0 < lam) (i : Fin 4 ⊕ Fin 4) :
    0 < xfun lam i := by
  have hS := Sfun_pos lam hlam.le
  have hV := Vfun_pos lam hlam.le
  rcases i with i | i <;> fin_cases i <;>
    simp only [xfun, one_div, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gt_iff_lt, Nat.ofNat_pos, div_pos_iff_of_pos_right] <;> positivity

private theorem R0_scaling (b : ℝ) :
    reproductionNumber { bistableParams with β := b } = b * 248402 / 3619191 := by
  norm_num only [reproductionNumber, bistableParams, Params.k₁, Params.k₂, Params.k₃,
    Params.k₄]
  field_simp
  ring

private theorem dfe_inl (j : Fin 4) : dfe bistableParams (.inl j) = 0 := rfl

private theorem dfe_S : dfe bistableParams (.inr 0) = 40 / 61 := by
  norm_num [dfe, bistableParams]

private theorem dfe_V : dfe bistableParams (.inr 1) = 2400 / 61 := by
  norm_num [dfe, bistableParams]

private theorem dfe_Q : dfe bistableParams (.inr 2) = 0 := by
  norm_num [dfe, bistableParams]

private theorem dfe_R : dfe bistableParams (.inr 3) = 0 := by
  norm_num [dfe, bistableParams]

private theorem totalPopulation_pos (lam : ℝ) (hlam : 0 ≤ lam) :
    0 < totalPopulation (xfun lam) := by
  have hS := Sfun_pos lam hlam
  have hV := Vfun_pos lam hlam
  unfold totalPopulation
  simp only [xfun, Fintype.sum_sum_type, Fin.sum_univ_four]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  positivity

private theorem force_eq (lam : ℝ) (hlam : 0 ≤ lam) :
    forceOfInfection { bistableParams with β := betafun lam } (xfun lam) = lam := by
  have hQ4 : Q4 lam ≠ 0 := Q4_ne lam hlam
  have hD : D lam ≠ 0 := D_ne lam hlam
  have hN : totalPopulation (xfun lam) ≠ 0 := (totalPopulation_pos lam hlam).ne'
  have h3D : (3 : ℝ) * D lam ≠ 0 := by
    have := D_pos lam hlam
    positivity
  norm_num only [forceOfInfection, infectiousLoad, totalPopulation, betafun, xfun, Sfun,
    Vfun, P4, Q4, D, bistableParams, Fintype.sum_sum_type, Fin.sum_univ_four,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp
  ring

private theorem field_eq (lam : ℝ) (hlam : 0 ≤ lam) :
    field { bistableParams with β := betafun lam } (xfun lam) = 0 := by
  have hf := force_eq lam hlam
  have hD : D lam ≠ 0 := D_ne lam hlam
  have h3D : (3 : ℝ) * D lam ≠ 0 := by
    have := D_pos lam hlam
    positivity
  funext i
  rcases i with i | i
  · fin_cases i
    · simp only [field, Fin.isValue, Fin.zero_eta, Sum.elim_inl,
      Matrix.cons_val_zero, Pi.zero_apply]
      rw [hf]
      simp only [xfun, one_div, Fin.isValue, Sum.elim_inr, Matrix.cons_val_zero,
        Sum.elim_inl]
      norm_num [Params.k₁, bistableParams]
      ring
    · simp only [field, Fin.isValue, Fin.mk_one, Sum.elim_inl, Matrix.cons_val_one,
      Matrix.cons_val_zero, Pi.zero_apply]
      rw [hf]
      simp only [xfun, one_div, Fin.isValue, Sum.elim_inr, Matrix.cons_val_zero,
        Sum.elim_inl, Matrix.cons_val_one]
      norm_num [Params.k₂, bistableParams]
      ring
    · simp only [field, Fin.isValue, Fin.reduceFinMk, Sum.elim_inl, Matrix.cons_val,
      Pi.zero_apply]
      rw [hf]
      simp only [xfun, one_div, Fin.isValue, Sum.elim_inr, Matrix.cons_val_one,
        Matrix.cons_val_zero, Sum.elim_inl, Matrix.cons_val]
      norm_num [Params.k₃, bistableParams]
      ring
    · simp only [field, Fin.isValue, Fin.reduceFinMk, Sum.elim_inl, Matrix.cons_val,
      Pi.zero_apply]
      rw [hf]
      simp only [xfun, one_div, Fin.isValue, Sum.elim_inr, Matrix.cons_val_one,
        Matrix.cons_val_zero, Sum.elim_inl, Matrix.cons_val]
      norm_num [Params.k₄, bistableParams]
      ring
  · fin_cases i
    · simp only [field, Fin.isValue, Fin.zero_eta, Sum.elim_inr, Matrix.cons_val_zero,
      Pi.zero_apply]
      rw [hf]
      simp only [bistableParams, one_div, xfun, Sfun, D, Vfun, Fin.isValue,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val]
      field_simp
      ring
    · simp only [field, Fin.isValue, Fin.mk_one, Sum.elim_inr, Matrix.cons_val_one,
      Matrix.cons_val_zero, Pi.zero_apply]
      rw [hf]
      simp only [bistableParams, one_div, xfun, Sfun, D, Vfun, Fin.isValue,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring
    · simp only [field, Fin.isValue, Fin.reduceFinMk, Sum.elim_inr, Matrix.cons_val,
      Pi.zero_apply]
      simp only [xfun, one_div, Fin.isValue, Sum.elim_inl, Matrix.cons_val_zero,
        Matrix.cons_val, Matrix.cons_val_one, Sum.elim_inr]
      norm_num [Params.k₅, bistableParams]
      ring
    · simp only [field, Fin.isValue, Fin.reduceFinMk, Sum.elim_inr, Matrix.cons_val,
      Pi.zero_apply]
      simp only [xfun, one_div, Fin.isValue, Sum.elim_inl, Matrix.cons_val_zero,
        Matrix.cons_val_one, Sum.elim_inr, Matrix.cons_val]
      norm_num [bistableParams]
      ring

private theorem R0_lt_one (lam : ℝ) (hpos : 0 < lam) (hle : lam ≤ 1 / 4) :
    reproductionNumber { bistableParams with β := betafun lam } < 1 := by
  have hQ4 : 0 < Q4 lam := Q4_pos lam hpos.le
  have hR0 := R0_scaling (betafun lam)
  rw [hR0]
  unfold betafun
  have hden : 0 < Q4 lam * 3619191 := by positivity
  have heq : P4 lam / Q4 lam * 248402 / 3619191
      = P4 lam * 248402 / (Q4 lam * 3619191) := by
    field_simp
  rw [heq]
  rw [div_lt_one hden]
  have hlam2 : lam ^ 2 ≤ lam / 4 := by
    have h1 : lam * lam ≤ lam * (1 / 4) :=
      mul_le_mul_of_nonneg_left hle hpos.le
    have h2 : lam ^ 2 = lam * lam := by ring
    have h3 : lam / 4 = lam * (1 / 4) := by ring
    linarith
  have hnum : (509059980 : ℝ) * 248402 + 230599820 * 248402 / 4 < 96049800 * 3619191 := by
    norm_num
  unfold P4 Q4 at *
  nlinarith [hlam2, hnum, hpos, hle, sq_nonneg lam]

private theorem R0_gt (lam eps : ℝ) (hlam : 0 ≤ lam)
    (heps : 0 < eps) (hlt : lam < eps * 98393 / 201718) :
    1 - eps < reproductionNumber { bistableParams with β := betafun lam } := by
  have hQ4 : 0 < Q4 lam := Q4_pos lam hlam
  have hR0 := R0_scaling (betafun lam)
  rw [hR0]
  unfold betafun
  have hden : 0 < Q4 lam * 3619191 := by positivity
  have heq : P4 lam / Q4 lam * 248402 / 3619191
      = P4 lam * 248402 / (Q4 lam * 3619191) := by
    field_simp
  rw [heq]
  rw [lt_div_iff₀ hden]
  have hcancel : (434302920 : ℝ) * 248402 = 29808240 * 3619191 := by norm_num
  have hL1 : (96049800 : ℝ) * 3619191 - 509059980 * 248402 = 221171054559840 := by
    norm_num
  have hC2 : (230599820 : ℝ) * 248402 = 57281456487640 := by norm_num
  have hR' : (98393 : ℝ) * 221171054559840 = 201718 * (29808240 * 3619191) := by
    norm_num
  have hQ4ge : (29808240 : ℝ) ≤ Q4 lam := by
    unfold Q4
    linarith
  have hN : Q4 lam * 3619191 - P4 lam * 248402
      = lam * 221171054559840 - lam ^ 2 * 57281456487640 := by
    unfold P4 Q4
    linarith [hcancel, hL1, hC2]
  have hsq : (0 : ℝ) ≤ lam ^ 2 * 57281456487640 := by positivity
  have hNle : Q4 lam * 3619191 - P4 lam * 248402 ≤ lam * 221171054559840 := by
    linarith
  have hL1pos : (0 : ℝ) < 221171054559840 := by norm_num
  have h1 : lam * 221171054559840 < (eps * 98393 / 201718) * 221171054559840 :=
    mul_lt_mul_of_pos_right hlt hL1pos
  have h2 : (eps * 98393 / 201718) * 221171054559840
      = eps * (29808240 * 3619191) := by
    have h3 : eps * (98393 * 221171054559840)
        = eps * (201718 * (29808240 * 3619191)) := by rw [hR']
    field_simp
    linarith [h3]
  have hlamL1 : lam * 221171054559840 < eps * (29808240 * 3619191) := by
    linarith [h1, h2]
  have hepsD : eps * (29808240 * 3619191) ≤ eps * (Q4 lam * 3619191) := by
    apply mul_le_mul_of_nonneg_left _ heps.le
    have h4 : (29808240 : ℝ) * 3619191 ≤ Q4 lam * 3619191 := by
      apply mul_le_mul_of_nonneg_right hQ4ge
      norm_num
    linarith
  have hgoal : (1 - eps) * (Q4 lam * 3619191) < P4 lam * 248402 := by
    have h5 : (1 - eps) * (Q4 lam * 3619191)
        = Q4 lam * 3619191 - eps * (Q4 lam * 3619191) := by ring
    rw [h5]
    linarith [hNle, hlamL1, hepsD]
  linarith [hgoal]

private theorem Sfun_ge_S0 (lam : ℝ) (hlam : 0 ≤ lam) (hle : lam ≤ 1 / 8) :
    40 / 61 ≤ Sfun lam := by
  have hD : 0 < 3 * D lam := by
    have := D_pos lam hlam
    positivity
  unfold Sfun
  rw [le_div_iff₀ hD]
  unfold D
  nlinarith [sq_nonneg lam, hlam, hle]

private theorem Sfun_sub_le (lam : ℝ) (hlam : 0 ≤ lam) :
    Sfun lam - 40 / 61 ≤ lam := by
  have hD : 0 < 3 * D lam := by
    have := D_pos lam hlam
    positivity
  have h1 : Sfun lam - 40 / 61 ≤ lam ↔ Sfun lam ≤ 40 / 61 + lam := by
    constructor <;> intro h <;> linarith
  rw [h1]
  unfold Sfun
  rw [div_le_iff₀ hD]
  unfold D
  nlinarith [sq_nonneg lam, hlam, mul_nonneg hlam hlam]

private theorem Vfun_le_V0 (lam : ℝ) (hlam : 0 ≤ lam) :
    Vfun lam ≤ 2400 / 61 := by
  have hD : 0 < 3 * D lam := by
    have := D_pos lam hlam
    positivity
  unfold Vfun
  rw [div_le_iff₀ hD]
  unfold D
  nlinarith [sq_nonneg lam, hlam]

private theorem Vfun_sub_le (lam : ℝ) (hlam : 0 ≤ lam) :
    2400 / 61 - Vfun lam ≤ 136 * lam := by
  have hD : 0 < 3 * D lam := by
    have := D_pos lam hlam
    positivity
  have h1 : 2400 / 61 - Vfun lam ≤ 136 * lam
      ↔ 2400 / 61 - 136 * lam ≤ Vfun lam := by
    constructor <;> intro h <;> linarith
  rw [h1]
  unfold Vfun
  rw [le_div_iff₀ hD]
  unfold D
  nlinarith [sq_nonneg lam, hlam, mul_nonneg hlam hlam]
/-- **Backward bifurcation in the `bistableParams` family.** For every `ε > 0` there are a
transmission rate `β` with `1 - ε < R₀ < 1` for `bistableParams` with that `β`, and an
equilibrium of that model whose entries are all positive and whose sup-norm distance to the
disease-free state is less than `ε`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.7, and Appendix C. -/
public theorem backwardBifurcation_bistableParams {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, 1 - ε < reproductionNumber { bistableParams with β := β } ∧
      reproductionNumber { bistableParams with β := β } < 1 ∧
      ∃ x : Fin 4 ⊕ Fin 4 → ℝ, (∀ i, 0 < x i) ∧ field { bistableParams with β := β } x = 0 ∧
        ‖x - dfe bistableParams‖ < ε := by
  set lam0 : ℝ := min (1 / 8) (ε / 400) with hlam0
  have hlam_pos : 0 < lam0 := lt_min (by norm_num) (by linarith)
  have hlam_le8 : lam0 ≤ 1 / 8 := min_le_left _ _
  have hlam_le400 : lam0 ≤ ε / 400 := min_le_right _ _
  have hlam : 0 ≤ lam0 := hlam_pos.le
  have hlam_le4 : lam0 ≤ 1 / 4 := le_trans hlam_le8 (by norm_num)
  have hlam_lt_eps : lam0 < ε := by
    have h1 : ε / 400 < ε := by linarith
    linarith
  have hfrac : (1 / 400 : ℝ) < 98393 / 201718 := by norm_num
  have hlam_lt_R : lam0 < ε * 98393 / 201718 := by
    have h1 : ε * (1 / 400) < ε * (98393 / 201718) :=
      mul_lt_mul_of_pos_left hfrac hε
    have h2 : ε / 400 = ε * (1 / 400) := by ring
    have h3 : ε * 98393 / 201718 = ε * (98393 / 201718) := by ring
    linarith [hlam_le400]
  have hR0gt := R0_gt lam0 ε hlam hε hlam_lt_R
  have hR0lt := R0_lt_one lam0 hlam_pos hlam_le4
  have hpos := xfun_pos lam0 hlam_pos
  have hfield := field_eq lam0 hlam
  have hS := Sfun_pos lam0 hlam
  have hV := Vfun_pos lam0 hlam
  have hSle := Sfun_le_one lam0 hlam
  have hVle := Vfun_le_40 lam0 hlam
  have hSge := Sfun_ge_S0 lam0 hlam hlam_le8
  have hSsub := Sfun_sub_le lam0 hlam
  have hVle0 := Vfun_le_V0 lam0 hlam
  have hVsub := Vfun_sub_le lam0 hlam
  have hdist : ‖xfun lam0 - dfe bistableParams‖ < ε := by
    rw [pi_norm_lt_iff hε]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases i with i | i <;> fin_cases i
    · simp only [xfun, one_div, Fin.zero_eta, Fin.isValue, Sum.elim_inl,
      Matrix.cons_val_zero]
      rw [dfe_inl]
      rw [sub_zero, abs_of_nonneg (mul_nonneg hlam hS.le)]
      have h1 : lam0 * Sfun lam0 ≤ lam0 * 1 :=
        mul_le_mul_of_nonneg_left hSle hlam
      have h2 : lam0 * (1 : ℝ) = lam0 := mul_one _
      linarith
    · simp only [xfun, one_div, Fin.mk_one, Fin.isValue, Sum.elim_inl,
      Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [dfe_inl]
      rw [sub_zero]
      have hnn : (0 : ℝ) ≤ 3 * lam0 * Sfun lam0 := by positivity
      rw [abs_of_nonneg hnn]
      have h1 : 3 * lam0 * Sfun lam0 ≤ 3 * lam0 * 1 :=
        mul_le_mul_of_nonneg_left hSle (by positivity)
      have h2 : 3 * lam0 * (1 : ℝ) = 3 * lam0 := by ring
      have h3 : 3 * lam0 < ε := by
        have : lam0 ≤ ε / 400 := hlam_le400
        linarith
      linarith
    · simp only [xfun, one_div, Fin.reduceFinMk, Fin.isValue, Sum.elim_inl,
      Matrix.cons_val]
      rw [dfe_inl]
      rw [sub_zero]
      have hnn : (0 : ℝ) ≤ lam0 * Vfun lam0 / 7 := by positivity
      rw [abs_of_nonneg hnn]
      have h1 : lam0 * Vfun lam0 / 7 ≤ lam0 * 40 / 7 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hVle hlam
      have h2 : lam0 * 40 / 7 < ε := by
        have : lam0 ≤ ε / 400 := hlam_le400
        linarith
      linarith
    · simp only [xfun, one_div, Fin.reduceFinMk, Fin.isValue, Sum.elim_inl,
      Matrix.cons_val]
      rw [dfe_inl]
      rw [sub_zero]
      have hnn : (0 : ℝ) ≤ 2 * lam0 * Vfun lam0 / 21 := by positivity
      rw [abs_of_nonneg hnn]
      have h1 : 2 * lam0 * Vfun lam0 / 21 ≤ 2 * lam0 * 40 / 21 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        have : 2 * lam0 * Vfun lam0 ≤ 2 * lam0 * 40 :=
          mul_le_mul_of_nonneg_left hVle (by positivity)
        linarith
      have h2 : 2 * lam0 * 40 / 21 < ε := by
        have : lam0 ≤ ε / 400 := hlam_le400
        linarith
      linarith
    · simp only [xfun, one_div, Fin.zero_eta, Fin.isValue, Sum.elim_inr,
      Matrix.cons_val_zero]
      rw [dfe_S]
      have habs : |Sfun lam0 - 40 / 61| = Sfun lam0 - 40 / 61 :=
        abs_of_nonneg (sub_nonneg.mpr hSge)
      rw [habs]
      linarith [hSsub, hlam_lt_eps]
    · simp only [xfun, one_div, Fin.mk_one, Fin.isValue, Sum.elim_inr,
      Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [dfe_V]
      have habs : |Vfun lam0 - 2400 / 61| = 2400 / 61 - Vfun lam0 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hVle0)]
        ring
      rw [habs]
      have h136 : 136 * lam0 < ε := by
        have : lam0 ≤ ε / 400 := hlam_le400
        linarith
      linarith [hVsub, h136]
    · simp only [xfun, one_div, Fin.reduceFinMk, Fin.isValue, Sum.elim_inr,
      Matrix.cons_val]
      rw [dfe_Q]
      rw [sub_zero]
      have hnn : (0 : ℝ) ≤ lam0 * (3 / 2 * Sfun lam0 + 5 / 28 * Vfun lam0) := by
        positivity
      rw [abs_of_nonneg hnn]
      have hsum : 3 / 2 * Sfun lam0 + 5 / 28 * Vfun lam0 ≤ 121 / 14 := by
        have h1 : 3 / 2 * Sfun lam0 ≤ 3 / 2 * 1 :=
          mul_le_mul_of_nonneg_left hSle (by norm_num)
        have h2 : 5 / 28 * Vfun lam0 ≤ 5 / 28 * 40 :=
          mul_le_mul_of_nonneg_left hVle (by norm_num)
        linarith
      have hle : lam0 * (3 / 2 * Sfun lam0 + 5 / 28 * Vfun lam0)
          ≤ lam0 * (121 / 14) :=
        mul_le_mul_of_nonneg_left hsum hlam
      have hlt : lam0 * (121 / 14) < ε := by
        have : lam0 ≤ ε / 400 := hlam_le400
        linarith
      linarith
    · simp only [xfun, one_div, Fin.reduceFinMk, Fin.isValue, Sum.elim_inr,
      Matrix.cons_val]
      rw [dfe_R]
      rw [sub_zero]
      have hnn : (0 : ℝ) ≤ lam0 * (2 * Sfun lam0 + 2⁻¹ * Vfun lam0) := by
        positivity
      rw [abs_of_nonneg hnn]
      have hsum : 2 * Sfun lam0 + 2⁻¹ * Vfun lam0 ≤ 22 := by
        have h1 : 2 * Sfun lam0 ≤ 2 * 1 :=
          mul_le_mul_of_nonneg_left hSle (by norm_num)
        have h2 : 2⁻¹ * Vfun lam0 ≤ 2⁻¹ * 40 :=
          mul_le_mul_of_nonneg_left hVle (by norm_num)
        have h3 : (2⁻¹ : ℝ) * 40 = 20 := by norm_num
        linarith
      have hle : lam0 * (2 * Sfun lam0 + 2⁻¹ * Vfun lam0) ≤ lam0 * 22 :=
        mul_le_mul_of_nonneg_left hsum hlam
      have hlt : lam0 * 22 < ε := by
        have : lam0 ≤ ε / 400 := hlam_le400
        linarith
      linarith
  exact ⟨betafun lam0, hR0gt, hR0lt, xfun lam0, hpos, hfield, hdist⟩

end Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcationBackwardBifurcationBistableParams
