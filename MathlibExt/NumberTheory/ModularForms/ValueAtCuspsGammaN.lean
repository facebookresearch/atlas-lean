/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ZInQKernel/Contrib/EisensteinWt2/CuspCT.lean`
(Deicyde/diophantine-z-q, commit a521d8c0c2240de0e9e3195419075dd27c15a534):
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jack McCarthy
-/

/-
Changes from the source file named above:

* The source's constant term `ct F γ = valueAtInfty (F ∣[2] γ)` is not defined here: the
  statements are about `valueAtInfty (⇑F ∣[k] γ)` itself, and those that hold in every weight are
  stated for any weight `k`.
* `exists_cuspForm_of_ct_eq_zero` became the reverse implication of
  `isCuspForm_iff_forall_valueAtInfty_slash_eq_zero`, which concludes Mathlib's
  `ModularForm.IsCuspForm` (through `ModularForm.isCuspForm_iff`) instead of the existence of a
  `CuspForm` with the same function; the forward implication is new.
* Renamed: `eq_zero_of_forall_ct_eq` to `eq_zero_of_forall_valueAtInfty_slash_eq`, `ct_eq_of_col`
  to `valueAtInfty_slash_eq_of_col`, `ct_neg` to `valueAtInfty_slash_neg` and `tendsto_ct` to
  `tendsto_slash_atImInfty`.
* `slashSL` became the private `slashGammaN`, built with `ModularForm.restrict` instead of a cast
  along an equality of subgroups (so `coe_eqRec` is dropped). `conjAct_smul_Gamma`,
  `slash_T_zpow_apply`, `ct_mul_left`, `ct_mul_right` and `ct_mul_T_zpow` became private;
  `slash_neg` (now for any even weight) is folded into `valueAtInfty_slash_neg`;
  `natCast_mem_strictPeriods_Gamma`, `tendsto_valueAtInfty_Gamma`, `ct_eq_of_tendsto` and
  `slash_mem_Gamma` are inlined or private; the trace argument uses Mathlib's
  `SlashInvariantForm.quotientFunc_mk`.
* Module-system header with narrow imports; docstrings rewritten to state every hypothesis.
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# Values at the cusps of modular forms for `Γ(N)`

Let `N ≥ 1` (`[NeZero N]`) and let `F` be a modular form of weight `k` for `Γ(N)`. For
`γ ∈ SL₂(ℤ)` the slash `F ∣[k] γ` is again a modular form for `Γ(N)`, since `Γ(N)` is normal in
`SL₂(ℤ)`; its value at `i∞`, `valueAtInfty (F ∣[k] γ)`, is the constant term of `F` at the cusp
`γ • ∞` (relative to `γ`). This file shows that these values decide whether `F` is a cusp form, and
that in weight two they cannot all be equal unless they vanish.

## Main results

* `ModularForm.tendsto_slash_atImInfty`: `F ∣[k] γ` tends to `valueAtInfty (F ∣[k] γ)` at `i∞`.
* `ModularForm.valueAtInfty_slash_eq_of_col`: the value depends only on the first column of `γ`
  modulo `N`; `ModularForm.valueAtInfty_slash_neg`: in even weight, `γ` and `-γ` give the same
  value.
* `ModularForm.isCuspForm_iff_forall_valueAtInfty_slash_eq_zero`: `F` is a cusp form if and only
  if `valueAtInfty (F ∣[k] γ) = 0` for every `γ ∈ SL₂(ℤ)`.
* `ModularForm.eq_zero_of_forall_valueAtInfty_slash_eq`: in weight two, if
  `valueAtInfty (F ∣[2] γ) = c` for every `γ ∈ SL₂(ℤ)`, then `c = 0`.

## Implementation notes

The last result uses the trace of `F` to level one, `ModularForm.trace`: it is a modular form of
weight two for `SL₂(ℤ)`, hence zero by `ModularForm.levelOne_weight_two_rank_zero`, while its value
at `i∞` is the index of `Γ(N)` in `SL₂(ℤ)` times `c`.
-/

public section

noncomputable section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix Filter
open scoped MatrixGroups Topology Pointwise

namespace ModularForm

variable {N : ℕ} {k : ℤ}

/-- `Γ(N)`, as a subgroup of `GL₂(ℝ)`, is normalized by the image of `SL₂(ℤ)`. -/
private lemma conjAct_smul_gammaN (γ : SL(2, ℤ)) :
    ConjAct.toConjAct ((SpecialLinearGroup.mapGL ℝ γ)⁻¹) • (Γ(N) : Subgroup (GL (Fin 2) ℝ)) =
      Γ(N) := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct]
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨δ, hδ, hδx⟩
    refine ⟨γ⁻¹ * δ * γ, by simpa using (Gamma_normal N).conj_mem δ hδ γ⁻¹, ?_⟩
    rw [map_mul, map_mul, hδx, map_inv]
    group
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨γ * δ * γ⁻¹, (Gamma_normal N).conj_mem δ hδ γ, by rw [map_mul, map_mul, map_inv]⟩

/-- For `γ ∈ SL₂(ℤ)`, the slash `F ∣[k] γ` of a modular form `F` for `Γ(N)`, as a modular form
for `Γ(N)`. -/
private def slashGammaN (F : ModularForm Γ(N) k) (γ : SL(2, ℤ)) : ModularForm Γ(N) k :=
  restrict (conjAct_smul_gammaN γ).ge (translate F (SpecialLinearGroup.mapGL ℝ γ))

private lemma coe_slashGammaN (F : ModularForm Γ(N) k) (γ : SL(2, ℤ)) :
    ⇑(slashGammaN F γ) = ⇑F ∣[k] γ := by
  rw [slashGammaN, coe_restrict, coe_translate, SL_slash]
  rfl

/-- A modular form for `Γ(N)` tends at `i∞` to its value there. -/
private lemma tendsto_atImInfty_valueAtInfty [NeZero N] (F : ModularForm Γ(N) k) :
    Tendsto F atImInfty (𝓝 (valueAtInfty F)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hper : (N : ℝ) ∈ (Γ(N) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  have h := ModularFormClass.tendsto_atImInfty F hN hper
  have h' : valueAtInfty F = _ := h.limUnder_eq
  rw [h']
  exact h

/-- **The value at a cusp is a limit.** For `N ≥ 1`, a modular form `F` of weight `k` for `Γ(N)`
and `γ ∈ SL₂(ℤ)`, the function `F ∣[k] γ` tends at `i∞` to `valueAtInfty (F ∣[k] γ)`. -/
theorem tendsto_slash_atImInfty [NeZero N] (F : ModularForm Γ(N) k) (γ : SL(2, ℤ)) :
    Tendsto (⇑F ∣[k] γ) atImInfty (𝓝 (valueAtInfty (⇑F ∣[k] γ))) := by
  have h := tendsto_atImInfty_valueAtInfty (slashGammaN F γ)
  rwa [coe_slashGammaN] at h

private lemma slash_of_mem (F : ModularForm Γ(N) k) {δ : SL(2, ℤ)} (hδ : δ ∈ Γ(N)) :
    ⇑F ∣[k] δ = ⇑F := by
  rw [SL_slash]
  exact SlashInvariantForm.slash_action_eqn F _ ⟨δ, hδ, rfl⟩

private lemma valueAtInfty_slash_mul_left (F : ModularForm Γ(N) k) {δ : SL(2, ℤ)}
    (hδ : δ ∈ Γ(N)) (γ : SL(2, ℤ)) :
    valueAtInfty (⇑F ∣[k] (δ * γ)) = valueAtInfty (⇑F ∣[k] γ) := by
  rw [SlashAction.slash_mul, slash_of_mem F hδ]

private lemma valueAtInfty_slash_mul_right (F : ModularForm Γ(N) k) (γ : SL(2, ℤ))
    {δ : SL(2, ℤ)} (hδ : δ ∈ Γ(N)) :
    valueAtInfty (⇑F ∣[k] (γ * δ)) = valueAtInfty (⇑F ∣[k] γ) := by
  rw [show γ * δ = (γ * δ * γ⁻¹) * γ by group,
    valueAtInfty_slash_mul_left F ((Gamma_normal N).conj_mem δ hδ γ)]

private lemma slash_T_zpow_apply (f : ℍ → ℂ) (n : ℤ) (τ : ℍ) :
    (f ∣[k] (ModularGroup.T ^ n)) τ = f ((n : ℝ) +ᵥ τ) := by
  rw [SL_slash_apply, modular_T_zpow_smul, ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
  simp

private lemma valueAtInfty_slash_mul_T_zpow [NeZero N] (F : ModularForm Γ(N) k)
    (γ : SL(2, ℤ)) (n : ℤ) :
    valueAtInfty (⇑F ∣[k] (γ * ModularGroup.T ^ n)) = valueAtInfty (⇑F ∣[k] γ) := by
  have hv : Tendsto (fun τ : ℍ ↦ (n : ℝ) +ᵥ τ) atImInfty atImInfty := by
    unfold atImInfty
    rw [tendsto_comap_iff]
    have h : (UpperHalfPlane.im ∘ fun τ : ℍ ↦ (n : ℝ) +ᵥ τ) = UpperHalfPlane.im := by
      funext τ
      simp [UpperHalfPlane.vadd_im]
    rw [h]
    exact tendsto_comap
  refine Tendsto.limUnder_eq (((tendsto_slash_atImInfty F γ).comp hv).congr fun τ ↦ ?_)
  rw [Function.comp_apply, SlashAction.slash_mul, slash_T_zpow_apply]

/-- **The value at a cusp depends only on the first column modulo `N`.** For `N ≥ 1`, a modular
form `F` of weight `k` for `Γ(N)` and `γ, γ' ∈ SL₂(ℤ)` whose first columns are congruent modulo `N`
(`γ 0 0 ≡ γ' 0 0` and `γ 1 0 ≡ γ' 1 0`), `valueAtInfty (F ∣[k] γ) = valueAtInfty (F ∣[k] γ')`. -/
theorem valueAtInfty_slash_eq_of_col [NeZero N] (F : ModularForm Γ(N) k) {γ γ' : SL(2, ℤ)}
    (h0 : ((γ 0 0 : ℤ) : ZMod N) = ((γ' 0 0 : ℤ) : ZMod N))
    (h1 : ((γ 1 0 : ℤ) : ZMod N) = ((γ' 1 0 : ℤ) : ZMod N)) :
    valueAtInfty (⇑F ∣[k] γ) = valueAtInfty (⇑F ∣[k] γ') := by
  set u := γ⁻¹ * γ' with hu
  set b : ℤ := u 0 1 with hb
  set δ := u * ModularGroup.T ^ (-b) with hδ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hudet : u 0 0 * u 1 1 - u 0 1 * u 1 0 = 1 := by
    have := u.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hu00 : u 0 0 = γ 1 1 * γ' 0 0 - γ 0 1 * γ' 1 0 := by
    rw [hu, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hu10 : u 1 0 = -γ 1 0 * γ' 0 0 + γ 0 0 * γ' 1 0 := by
    rw [hu, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hu00' : ((u 0 0 : ℤ) : ZMod N) = 1 := by
    rw [hu00]
    push_cast
    rw [← h0, ← h1]
    have := congrArg (fun z : ℤ ↦ (z : ZMod N)) hdet
    push_cast at this
    linear_combination this
  have hu10' : ((u 1 0 : ℤ) : ZMod N) = 0 := by
    rw [hu10]
    push_cast
    rw [← h0, ← h1]
    ring
  have hu11' : ((u 1 1 : ℤ) : ZMod N) = 1 := by
    have := congrArg (fun z : ℤ ↦ (z : ZMod N)) hudet
    push_cast at this
    rw [hu00', hu10'] at this
    linear_combination this
  have hδmem : δ ∈ Γ(N) := by
    rw [Gamma_mem]
    have hT : ((ModularGroup.T ^ (-b) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -b; 0, 1] :=
      ModularGroup.coe_T_zpow (-b)
    simp only [hδ, Matrix.SpecialLinearGroup.coe_mul, hT, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, mul_one,
      cons_val_one, mul_zero, add_zero, mul_neg, Int.cast_add, Int.cast_neg, Int.cast_mul]
    rw [hu00', hu10', hu11', ← hb]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hγ' : γ' = γ * δ * ModularGroup.T ^ b := by
    rw [hδ, hu]
    group
  rw [hγ', valueAtInfty_slash_mul_T_zpow, valueAtInfty_slash_mul_right F γ hδmem]

/-- In even weight `k`, for any function `f` on the upper half-plane and `γ ∈ SL₂(ℤ)`,
`valueAtInfty (f ∣[k] (-γ)) = valueAtInfty (f ∣[k] γ)`: the slash by `-γ` is the slash by `γ`. -/
theorem valueAtInfty_slash_neg (f : ℍ → ℂ) (hk : Even k) (γ : SL(2, ℤ)) :
    valueAtInfty (f ∣[k] (-γ)) = valueAtInfty (f ∣[k] γ) := by
  congr 1
  funext τ
  rw [SL_slash_apply, SL_slash_apply, ModularGroup.SL_neg_smul, ModularGroup.denom_apply,
    ModularGroup.denom_apply, Matrix.SpecialLinearGroup.coe_neg]
  have h : ((((-(γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℤ) : ℂ) * (τ : ℂ) +
      (((-(γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℤ) : ℂ)) =
      -((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℂ) * (τ : ℂ) +
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℂ)) := by
    simp only [Matrix.neg_apply, Int.cast_neg]
    ring
  rw [h, hk.neg.neg_zpow]

/-- **A criterion for cusp forms on `Γ(N)`.** For `N ≥ 1`, a modular form `F` of weight `k` for
`Γ(N)` is a cusp form if and only if `valueAtInfty (F ∣[k] γ) = 0` for every `γ ∈ SL₂(ℤ)`. -/
theorem isCuspForm_iff_forall_valueAtInfty_slash_eq_zero [NeZero N] (F : ModularForm Γ(N) k) :
    F.IsCuspForm ↔ ∀ γ : SL(2, ℤ), valueAtInfty (⇑F ∣[k] γ) = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ γ
    let g' : CuspForm Γ(N) k := CuspForm.restrict (conjAct_smul_gammaN γ).ge
      (CuspForm.translate g (SpecialLinearGroup.mapGL ℝ γ))
    have hg' : ⇑g' = ⇑(CuspForm.toModularFormₗ g) ∣[k] γ := by
      rw [CuspForm.coe_restrict, CuspForm.coe_translate, SL_slash]
      rfl
    rw [← hg']
    exact (CuspFormClass.zero_at_infty g').valueAtInfty_eq_zero
  · intro h
    refine (isCuspForm_iff F).mpr fun {c} hc ↦ ?_
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    have hz := isZeroAtImInfty_of_valueAtInfty_eq_zero (slashGammaN F γ)
      (by rw [coe_slashGammaN]; exact h γ)
    rwa [coe_slashGammaN] at hz

section trace

attribute [local instance] Fintype.ofFinite

/-- **The weight-two relation for `Γ(N)`.** For `N ≥ 1`, a modular form `F` of weight two for
`Γ(N)` and `c : ℂ`, if `valueAtInfty (F ∣[2] γ) = c` for every `γ ∈ SL₂(ℤ)`, then `c = 0`. -/
theorem eq_zero_of_forall_valueAtInfty_slash_eq [NeZero N] (F : ModularForm Γ(N) 2) (c : ℂ)
    (hc : ∀ γ : SL(2, ℤ), valueAtInfty (⇑F ∣[(2 : ℤ)] γ) = c) : c = 0 := by
  classical
  set ℋ : Subgroup (GL (Fin 2) ℝ) := (SpecialLinearGroup.mapGL (R := ℤ) ℝ).range with hℋ
  have hT : ModularForm.trace ℋ F = 0 :=
    (rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero) _
  have hlim : Tendsto (⇑(ModularForm.trace ℋ F)) atImInfty
      (𝓝 (∑ _q : ↥ℋ ⧸ (Γ(N) : Subgroup (GL (Fin 2) ℝ)).subgroupOf ℋ, c)) := by
    rw [ModularForm.coe_trace, Finset.sum_fn]
    refine tendsto_finsetSum _ fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨γ, hγ⟩ := g.2
      have hq : SlashInvariantForm.quotientFunc F (QuotientGroup.mk g : ↥ℋ ⧸ _) =
          ⇑F ∣[(2 : ℤ)] γ⁻¹ := by
        refine (SlashInvariantForm.quotientFunc_mk F g).trans ?_
        rw [← hγ, ← map_inv, SL_slash]
        rfl
      rw [hq, ← hc γ⁻¹]
      exact tendsto_slash_atImInfty F γ⁻¹
  rw [hT] at hlim
  have h0 : Tendsto (⇑(0 : ModularForm ℋ 2)) atImInfty (𝓝 0) := by
    rw [FunLike.coe_zero]
    exact tendsto_const_nhds
  have hsum := tendsto_nhds_unique hlim h0
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (Finset.univ : Finset (↥ℋ ⧸ (Γ(N) : Subgroup (GL (Fin 2) ℝ)).subgroupOf ℋ)).card
      ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨QuotientGroup.mk 1, Finset.mem_univ _⟩
  exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hcard)

end trace

end ModularForm
