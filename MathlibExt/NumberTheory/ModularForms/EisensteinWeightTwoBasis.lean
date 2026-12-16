/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ZInQKernel/Contrib/EisensteinWt2/Weights.lean`,
`ZInQKernel/Contrib/EisensteinWt2/Projection.lean`,
`ZInQKernel/Contrib/EisensteinWt2/CoeffAlg.lean`,
`ZInQKernel/Contrib/EisensteinWt2/Strata.lean`,
`ZInQKernel/Contrib/EisensteinWt2/PrimRed.lean`,
`ZInQKernel/Contrib/EisensteinWt2/ChangeBasis.lean`,
`ZInQKernel/Contrib/EisensteinWt2/TrivSpan.lean`,
`ZInQKernel/Contrib/EisensteinWt2/CharSpan.lean` and
`ZInQKernel/Contrib/EisensteinWt2/Basis.lean`
(https://github.com/Deicyde/diophantine-z-q, commit
`a521d8c0c2240de0e9e3195419075dd27c15a534`):
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jack McCarthy

Changes:
* The source's `eisensteinBasis_wt2` states the basis theorem for the sequences of coefficients of
  positive index (`posCoeff`, and the span `eisSpan` of the sequences indexed by `EisKeyW`). Here
  its spanning clause is the decomposition `EisensteinSeries.typeSubmodule_two_eq_sup` of Atlas's
  `ModularForm.typeSubmodule` into its cusp forms and the spans of the forms
  `EisensteinSeries.eisensteinTwoCharacter` and `EisensteinSeries.eisensteinTwoTrivial`, and its
  independence clauses become `EisensteinSeries.linearIndependent_mkQ_eisensteinTwo`, the
  independence of the images of these forms modulo `ModularForm.cuspFormSubmodule`.
* The source's index `EisIdx` carries the parity of the pair of characters. Here the forms are
  indexed by `EisensteinSeries.CharacterTriple` with `(u, v) ≠ (1, 1)`, the decomposition is stated
  for every `χ`, the independence assumes `χ (-1) = 1`, and odd `χ` is covered by
  `ModularForm.typeSubmodule_eq_bot_of_ne`, which is new.
* The forms `℘_w` are the merged `WLight.weierstrassTorsionMF`, the spanning step is the merged
  `WLight.exists_isCuspForm_sub_sum_smul_weierstrassTorsionMF`, and the averaged difference is shown
  to be a cusp form with `ModularForm.isCuspForm_iff_forall_valueAtInfty_slash_eq_zero`.
* The coefficients of the Eisenstein forms are those of
  `EisensteinSeries.qCoeff_eisensteinTwoCharacter` and
  `EisensteinSeries.qCoeff_eisensteinTwoTrivial`, and a form with nebentypus whose coefficients of
  positive index vanish is shown to be zero directly, with the matrix `[[1, 0], [N, 1]]`.
* Independence uses the merged `EisensteinSeries.linearIndependent_expand_sigmaChar` and
  `EisensteinSeries.eq_zero_of_qExpansion_mem_span` instead of the source's own independence
  argument, which is not adapted.
* The divisor sums are restated with `ArithmeticFunction.sigma` and
  `EisensteinSeries.sigmaChar 1`, helper declarations are private and renamed after Mathlib's
  conventions, and the proofs are updated to Lean 4.36 and the pinned Mathlib.
-/

module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import MathlibExt.NumberTheory.ModularForms.EisensteinWeightTwoCharacters
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.WeierstrassPTorsionSpanning
import MathlibExt.NumberTheory.ModularForms.HeckeTypeStable
import MathlibExt.NumberTheory.ModularForms.QCoeffExt

/-!
# The weight-two Eisenstein basis

Let `N ≥ 1` and let `χ` be a Dirichlet character modulo `N`. This file proves the weight-two case
of Diamond–Shurman, Theorem 4.6.2. The space `ModularForm.typeSubmodule N 2 χ` of modular forms of
weight two for `Γ₁(N)` with nebentypus `χ` is the sum of its cusp forms, of the span of the forms
`EisensteinSeries.eisensteinTwoCharacter T` over the triples `T = (ψ, φ, t)` of
`EisensteinSeries.CharacterTriple N χ` with `(u, v) ≠ (1, 1)`, and, when `χ = 1`, of the span of
the forms `EisensteinSeries.eisensteinTwoTrivial N ht` over the `t ∣ N` with `1 < t`. For even `χ`
these forms are linearly independent modulo the cusp forms. For odd `χ` the space is zero.

## Main results

* `ModularForm.typeSubmodule_eq_bot_of_ne`: `typeSubmodule N k ε = ⊥` when `ε (-1) ≠ (-1) ^ k`.
* `EisensteinSeries.typeSubmodule_two_eq_sup`: the decomposition, for every `χ`.
* `EisensteinSeries.linearIndependent_mkQ_eisensteinTwo`: the independence of the Eisenstein forms
  modulo the cusp forms, for `χ (-1) = 1`.

## Proof

Let `F` be in `typeSubmodule N 2 χ`. Restricted to `Γ(N)`, `F` is a cusp form plus a combination
`∑_{w ≠ 0} W₀(w) ℘_w` of the forms `℘_w = WLight.weierstrassTorsionMF`
(`WLight.exists_isCuspForm_sub_sum_smul_weierstrassTorsionMF`). Averaging `W₀` against `χ⁻¹` over
the upper triangular matrices `b` of `SL(2, ℤ / N ℤ)`, lifted to `Γ₀(N)`, gives a weight `W` with
`W 0 = 0` and `W(w b⁻¹) = χ(d) W(w)`, where `d` is the lower right entry of `b`. The combination
with weight `W` is a modular form for `Γ₁(N)` with nebentypus `χ`, and `F` minus it is again a
cusp form, as its values at the cusps show.

For even `χ` the coefficient of `qⁿ`, `n ≥ 1`, of that combination is
`2 (∑_{d k = N n} k Ŵ(d, k) - (∑_w W(w)) σ₁(n))`, where `Ŵ` is the finite Fourier transform of `W`
in the second variable. Splitting `Ŵ` along the strata `gcd(x, N) = D`, `gcd(y, N) = K`, expanding
each stratum in Dirichlet characters modulo `N / D` and `N / K`, and passing from imprimitive to
primitive characters by Möbius inversion writes this sequence as a combination of the sequences
`n ↦ σ₁^{ψ,φ}(n / t)` (read as `0` unless `t ∣ n`) and, for `χ = 1`, `n ↦ σ₁(n) - t σ₁(n / t)`.
These are the coefficients of the Eisenstein forms (`EisensteinSeries.qCoeff_eisensteinTwoCharacter`
and `EisensteinSeries.qCoeff_eisensteinTwoTrivial`). So the combination minus the matching
combination of Eisenstein forms has nebentypus `χ` and a constant `q`-expansion, and it is zero:
the matrix `[[1, 0], [N, 1]]` of `Γ₀(N)` multiplies a nonzero constant by `(N i + 1)² ≠ 1` at `i`.

The independence follows from the `q`-expansions of the Eisenstein forms, from
`EisensteinSeries.eq_zero_of_qExpansion_mem_span` and from
`EisensteinSeries.linearIndependent_expand_sigmaChar`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §4.5–4.6, Theorem 4.6.2.
-/

public section

noncomputable section

open Complex CongruenceSubgroup Matrix ModularForm Filter
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Topology Real

namespace EisensteinSeries

open WLight

/-! ### Combinations of the forms `℘_w` -/

section Combination

variable {N : ℕ} [NeZero N]

/-- The combination `∑_{w ≠ 0} W(w) ℘_w` as a modular form for `Γ(N)`, linear in `W`. -/
private def comb (N : ℕ) [NeZero N] : ((Fin 2 → ZMod N) → ℂ) →ₗ[ℂ] ModularForm Γ(N) 2 :=
  Fintype.linearCombination ℂ (fun v : {v : Fin 2 → ZMod N // v ≠ 0} ↦ weierstrassTorsionMF N v.2)
    ∘ₗ LinearMap.funLeft ℂ ℂ Subtype.val

private lemma comb_apply (W : (Fin 2 → ZMod N) → ℂ) :
    comb N W = ∑ v : {v : Fin 2 → ZMod N // v ≠ 0}, W v • weierstrassTorsionMF N v.2 := by
  simp [comb, Fintype.linearCombination_apply]

private lemma coe_comb (W : (Fin 2 → ZMod N) → ℂ) :
    ⇑(comb N W) = ∑ v : {v : Fin 2 → ZMod N // v ≠ 0}, W v • weierstrassTorsion N v := by
  rw [comb_apply, FunLike.coe_sum]
  simp [FunLike.coe_smul]

omit [NeZero N] in
private lemma slash_mapGL (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    f ∣[(2 : ℤ)] (SpecialLinearGroup.mapGL ℝ γ) = f ∣[(2 : ℤ)] γ :=
  rfl

/-- The permutation `v ↦ v γ` of the nonzero labels. -/
private def labelPerm (γ : SL(2, ℤ)) :
    {v : Fin 2 → ZMod N // v ≠ 0} ≃ {v : Fin 2 → ZMod N // v ≠ 0} where
  toFun v := ⟨labelVecMul N v γ, labelVecMul_ne_zero v.2 γ⟩
  invFun v := ⟨labelVecMul N v γ⁻¹, labelVecMul_ne_zero v.2 γ⁻¹⟩
  left_inv v := Subtype.ext (by simp [← labelVecMul_mul])
  right_inv v := Subtype.ext (by simp [← labelVecMul_mul])

/-- For `γ ∈ SL(2, ℤ)`, the slash of `∑_w W(w) ℘_w` by `γ` is `∑_w W(w γ⁻¹) ℘_w`. -/
private lemma comb_slash (W : (Fin 2 → ZMod N) → ℂ) (γ : SL(2, ℤ)) :
    ⇑(comb N W) ∣[(2 : ℤ)] γ = ⇑(comb N fun w ↦ W (labelVecMul N w γ⁻¹)) := by
  rw [coe_comb, coe_comb, SlashAction.sum_slash]
  refine Fintype.sum_equiv (labelPerm γ) _ _ fun v ↦ ?_
  rw [SL_smul_slash, weierstrassTorsion_slash]
  simp [labelPerm, ← labelVecMul_mul]

/-- A weight on `(ℤ / N ℤ)²` that changes by `χ` under the upper triangular matrices modulo `N`:
`W(w b⁻¹) = χ(b₁₁) W(w)` for `b ∈ SL(2, ℤ / N ℤ)` with `b₁₀ = 0`. -/
private def IsCharWeight (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ) : Prop :=
  ∀ b : SL(2, ZMod N), b 1 0 = 0 → ∀ w,
    W (w ᵥ* ((b⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) = χ (b 1 1) * W w

omit [NeZero N] in
private lemma labelVecMul_inv_eq (w : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    labelVecMul N w γ⁻¹ = w ᵥ* (((SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ)⁻¹ :
      SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
  rw [← map_inv, SpecialLinearGroup.map_apply_coe]
  rfl

omit [NeZero N] in
/-- For `γ ∈ Γ₀(N)` with lower right entry `d`, a weight `W` changing by `χ` satisfies
`W(w γ⁻¹) = χ(d) W(w)`. -/
private lemma IsCharWeight.comp_labelVecMul {χ : DirichletCharacter ℂ N}
    {W : (Fin 2 → ZMod N) → ℂ} (hW : IsCharWeight χ W) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (fun w ↦ W (labelVecMul N w γ⁻¹)) = χ ((γ 1 1 : ℤ) : ZMod N) • W := by
  have h10 : (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) 1 0 = 0 := by
    simpa [SpecialLinearGroup.map_apply_coe] using Gamma0_mem.mp hγ
  funext w
  rw [labelVecMul_inv_eq, hW _ h10 w]
  simp

/-- For a weight `W` changing by `χ`, the combination `∑_{w ≠ 0} W(w) ℘_w` as a modular form
for `Γ₁(N)`. -/
private def combGamma1 (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ)
    (hW : IsCharWeight χ W) : ModularForm (Gamma1 N) 2 :=
  ModularForm.ofSlashInvariant (comb N W) fun γ hγ ↦ by
    obtain ⟨-, h11, -⟩ := (Gamma1_mem N γ).mp hγ
    rw [comb_slash, hW.comp_labelVecMul (Gamma1_in_Gamma0 N hγ), h11, map_one, one_smul]

private lemma coe_combGamma1 (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ)
    (hW : IsCharWeight χ W) : ⇑(combGamma1 χ W hW) = ⇑(comb N W) :=
  coe_ofSlashInvariant _ _

private lemma hasNebentypus_combGamma1 (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ)
    (hW : IsCharWeight χ W) : HasNebentypus χ (combGamma1 χ W hW) := by
  rw [hasNebentypus_iff_slash]
  intro γ hγ
  rw [coe_combGamma1, slash_mapGL, comb_slash, hW.comp_labelVecMul hγ, map_smul,
    FunLike.coe_smul]

end Combination

/-! ### Averaging over the upper triangular matrices modulo `N` -/

section Projection

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `Γ(N) ≤ Γ₁(N)`. -/
private lemma gamma_le_gamma1 : CongruenceSubgroup.Gamma N ≤ Gamma1 N := fun γ hγ ↦ by
  obtain ⟨h00, -, h10, h11⟩ := Gamma_mem.mp hγ
  exact (Gamma1_mem N γ).mpr ⟨h00, h11, h10⟩

/-- For `N ≥ 1`, every `b ∈ SL(2, ℤ / N ℤ)` with `b₁₀ = 0` is the reduction of a matrix of
`Γ₀(N)`. -/
private lemma exists_mem_gamma0_map_eq (b : SL(2, ZMod N)) (hb : b 1 0 = 0) :
    ∃ β ∈ Gamma0 N, SpecialLinearGroup.map (Int.castRingHom (ZMod N)) β = b := by
  have hdet : b 0 0 * b 1 1 = 1 := by
    have := b.2
    rwa [Matrix.det_fin_two, hb, mul_zero, sub_zero] at this
  have hcop : Nat.Coprime (b 0 0).val N := (ZMod.isUnit_iff_coprime _ _).mp (by
    rw [ZMod.natCast_zmod_val]
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  set a : ℤ := ((b 0 0).val : ℤ) with ha
  set m : ℤ := (((b 0 1 + (v : ZMod N)) * b 1 1).val : ℤ) with hm
  have hdetβ : Matrix.det !![a, a * m - v; (N : ℤ), N * m + u] = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination huv
  have hac : ((a : ℤ) : ZMod N) = b 0 0 := by simp [ha]
  have hmc : ((m : ℤ) : ZMod N) = (b 0 1 + (v : ZMod N)) * b 1 1 := by simp [hm]
  have hu : ((u : ℤ) : ZMod N) = b 1 1 := by
    have h1 := congrArg (Int.cast : ℤ → ZMod N) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero, Int.cast_one, hac] at h1
    linear_combination (b 1 1) * h1 - (u : ZMod N) * hdet
  let β : SL(2, ℤ) := ⟨!![a, a * m - v; (N : ℤ), N * m + u], hdetβ⟩
  have h00 : (β : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a := rfl
  have h01 : (β : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = a * m - v := rfl
  have h10 : (β : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = N := rfl
  have h11 : (β : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = N * m + u := rfl
  refine ⟨β, by simp [Gamma0_mem, h10], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [h00] using hac
  · simp only [Fin.zero_eta, Fin.mk_one, SpecialLinearGroup.map_apply_coe, Matrix.map_apply, h01,
      map_sub, map_mul, eq_intCast, hac, hmc]
    linear_combination (b 0 1 + (v : ZMod N)) * hdet
  · simp [h10, hb]
  · simp only [Fin.mk_one, SpecialLinearGroup.map_apply_coe, Matrix.map_apply, h11, map_add,
      map_mul, eq_intCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]
    exact hu

/-- The upper triangular matrices modulo `N`. -/
private abbrev BSub (N : ℕ) : Type := {b : SL(2, ZMod N) // b 1 0 = 0}

private lemma isUnit_lower_right (b : BSub N) : IsUnit (b.1 1 1) := by
  have := b.1.2
  rw [Matrix.det_fin_two, b.2, mul_zero, sub_zero] at this
  exact isUnit_iff_exists_inv'.mpr ⟨_, this⟩

omit [NeZero N] in
private lemma mul_apply_one_zero {b b₀ : SL(2, ZMod N)} (hb : b 1 0 = 0) (hb₀ : b₀ 1 0 = 0) :
    (b * b₀) 1 0 = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hb, hb₀]
  ring

omit [NeZero N] in
private lemma mul_apply_one_one {b : SL(2, ZMod N)} (hb : b 1 0 = 0) (b₀ : SL(2, ZMod N)) :
    (b * b₀) 1 1 = b 1 1 * b₀ 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hb]
  ring

omit [NeZero N] in
private lemma inv_apply_one_zero {b : SL(2, ZMod N)} (hb : b 1 0 = 0) : b⁻¹ 1 0 = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [hb]

/-- Right multiplication by an upper triangular matrix, as a permutation of `BSub N`. -/
private def mulRightB (b₀ : BSub N) : BSub N ≃ BSub N where
  toFun b := ⟨b.1 * b₀.1, mul_apply_one_zero b.2 b₀.2⟩
  invFun b := ⟨b.1 * b₀.1⁻¹, mul_apply_one_zero b.2 (inv_apply_one_zero b₀.2)⟩
  left_inv b := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)

/-- The coefficient `|B|⁻¹ χ(b₁₁)⁻¹` of the average over `B = BSub N`. -/
private def avgCoef (χ : DirichletCharacter ℂ N) (b : BSub N) : ℂ :=
  (Fintype.card (BSub N) : ℂ)⁻¹ * (χ (b.1 1 1))⁻¹

private lemma sum_avgCoef_mul (χ : DirichletCharacter ℂ N) :
    ∑ b : BSub N, avgCoef χ b * χ (b.1 1 1) = 1 := by
  have : Nonempty (BSub N) := ⟨⟨1, by simp⟩⟩
  have hcard : (Fintype.card (BSub N) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ b : BSub N, avgCoef χ b * χ (b.1 1 1) = (Fintype.card (BSub N) : ℂ)⁻¹ := fun b ↦ by
    rw [avgCoef, mul_assoc, inv_mul_cancel₀ ((isUnit_lower_right b).map χ).ne_zero, mul_one]
  rw [Finset.sum_congr rfl fun b _ ↦ h1 b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hcard]

/-- The weight `W` averaged against `χ⁻¹` over the upper triangular matrices modulo `N`. -/
private def avgW (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ) :
    (Fin 2 → ZMod N) → ℂ :=
  ∑ b : BSub N, avgCoef χ b •
    fun w ↦ W (w ᵥ* ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))

private lemma avgW_apply (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ)
    (w : Fin 2 → ZMod N) : avgW χ W w = ∑ b : BSub N, avgCoef χ b *
      W (w ᵥ* ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) := by
  simp [avgW, Finset.sum_apply]

/-- For any weight `W`, the average `avgW χ W` changes by `χ`. -/
private lemma isCharWeight_avgW (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ) :
    IsCharWeight χ (avgW χ W) := by
  intro b₀ hb₀ w
  rw [avgW_apply, avgW_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (mulRightB ⟨b₀, hb₀⟩) _ _ fun b ↦ ?_
  have hb : χ (b.1 1 1) ≠ 0 := ((isUnit_lower_right b).map χ).ne_zero
  have hb₀' : χ (b₀ 1 1) ≠ 0 := ((isUnit_lower_right ⟨b₀, hb₀⟩).map χ).ne_zero
  change avgCoef χ b * W ((w ᵥ* ((b₀⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) ᵥ*
      ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) =
    χ (b₀ 1 1) * ((Fintype.card (BSub N) : ℂ)⁻¹ * (χ ((b.1 * b₀) 1 1))⁻¹ *
      W (w ᵥ* (((b.1 * b₀)⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))))
  rw [avgCoef, mul_apply_one_one b.2, map_mul,
    show ((b.1 * b₀)⁻¹ : SL(2, ZMod N)) = b₀⁻¹ * b.1⁻¹ from _root_.mul_inv_rev _ _,
    Matrix.SpecialLinearGroup.coe_mul, ← Matrix.vecMul_vecMul]
  field_simp

private lemma avgW_zero (χ : DirichletCharacter ℂ N) {W : (Fin 2 → ZMod N) → ℂ} (hW0 : W 0 = 0) :
    avgW χ W 0 = 0 := by
  simp [avgW_apply, hW0]

/-- A choice of a matrix of `Γ₀(N)` reducing to `b`. -/
private def liftB (b : BSub N) : SL(2, ℤ) := (exists_mem_gamma0_map_eq b.1 b.2).choose

private lemma liftB_mem (b : BSub N) : liftB b ∈ Gamma0 N :=
  (exists_mem_gamma0_map_eq b.1 b.2).choose_spec.1

private lemma map_liftB (b : BSub N) :
    SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (liftB b) = b.1 :=
  (exists_mem_gamma0_map_eq b.1 b.2).choose_spec.2

private lemma liftB_lower_right (b : BSub N) : (((liftB b) 1 1 : ℤ) : ZMod N) = b.1 1 1 := by
  rw [← map_liftB b, SpecialLinearGroup.map_apply_coe]
  rfl

/-- **The projection to the character part.** For `N ≥ 1`, a Dirichlet character `χ` modulo `N`
and a modular form `F` of weight two for `Γ₁(N)` with nebentypus `χ`, there is a weight `W` with
`W 0 = 0` changing by `χ` such that `F - ∑_{w ≠ 0} W(w) ℘_w` is a cusp form. -/
private lemma exists_isCuspForm_sub_combGamma1 (χ : DirichletCharacter ℂ N)
    (F : ModularForm (Gamma1 N) 2) (hF : HasNebentypus χ F) :
    ∃ W : (Fin 2 → ZMod N) → ℂ, W 0 = 0 ∧ ∃ hW : IsCharWeight χ W,
      (F - combGamma1 χ W hW).IsCuspForm := by
  have hle : (Γ(N) : Subgroup (GL (Fin 2) ℝ)) ≤
      ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) :=
    Subgroup.map_mono (gamma_le_gamma1 (N := N))
  obtain ⟨W₁, hW₁⟩ := exists_isCuspForm_sub_sum_smul_weierstrassTorsionMF (restrict hle F)
  let W₀ : (Fin 2 → ZMod N) → ℂ := fun w ↦ if h : w = 0 then 0 else W₁ ⟨w, h⟩
  have hW₀ : comb N W₀ = ∑ v, W₁ v • weierstrassTorsionMF N v.2 := by
    rw [comb_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [W₀, v.2]
  have hG : (restrict hle F - comb N W₀).IsCuspForm := by
    rw [hW₀]
    exact hW₁
  rw [isCuspForm_iff_forall_valueAtInfty_slash_eq_zero] at hG
  refine ⟨avgW χ W₀, avgW_zero χ (by simp [W₀]), isCharWeight_avgW χ W₀, ?_⟩
  have hFslash : ∀ b : BSub N, ⇑F ∣[(2 : ℤ)] liftB b = χ (b.1 1 1) • ⇑F := fun b ↦ by
    rw [← slash_mapGL, hasNebentypus_iff_slash.mp hF _ (liftB_mem b), liftB_lower_right]
  have hcomb : ∀ b : BSub N, ⇑(comb N W₀) ∣[(2 : ℤ)] liftB b = ⇑(comb N fun w ↦
      W₀ (w ᵥ* ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := fun b ↦ by
    rw [comb_slash]
    simp only [labelVecMul_inv_eq, map_liftB]
  have hfun : ⇑(restrict hle F - comb N (avgW χ W₀)) =
      ∑ b : BSub N, avgCoef χ b • (⇑(restrict hle F - comb N W₀) ∣[(2 : ℤ)] liftB b) := by
    simp only [FunLike.coe_sub, coe_restrict, SlashAction.sub_slash, hFslash, hcomb, smul_sub,
      Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, sum_avgCoef_mul, one_smul]
    rw [avgW, map_sum, FunLike.coe_sum]
    simp only [map_smul, FunLike.coe_smul]
  have key : (restrict hle F - comb N (avgW χ W₀)).IsCuspForm := by
    rw [isCuspForm_iff_forall_valueAtInfty_slash_eq_zero]
    intro γ
    rw [hfun, SlashAction.sum_slash]
    simp_rw [SL_smul_slash, ← SlashAction.slash_mul]
    have ht := tendsto_finsetSum (Finset.univ : Finset (BSub N)) fun b _ ↦
      (tendsto_slash_atImInfty (restrict hle F - comb N W₀) (liftB b * γ)).const_smul
        (avgCoef χ b)
    simp only [hG, smul_zero, Finset.sum_const_zero] at ht
    have hfun' : (∑ b : BSub N, avgCoef χ b •
        (⇑(restrict hle F - comb N W₀) ∣[(2 : ℤ)] (liftB b * γ))) = fun τ ↦ ∑ b : BSub N,
          avgCoef χ b • (⇑(restrict hle F - comb N W₀) ∣[(2 : ℤ)] (liftB b * γ)) τ := by
      funext τ
      simp [Finset.sum_apply]
    rw [hfun']
    exact ht.limUnder_eq
  rw [isCuspForm_iff] at key ⊢
  intro x hx
  have hx' : IsCusp x (Γ(N) : Subgroup (GL (Fin 2) ℝ)) := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hx ⊢
    exact hx
  have hcoe : ⇑(F - combGamma1 χ (avgW χ W₀) (isCharWeight_avgW χ W₀)) =
      ⇑(restrict hle F - comb N (avgW χ W₀)) := by
    rw [FunLike.coe_sub, FunLike.coe_sub, coe_combGamma1, coe_restrict]
  rw [hcoe]
  exact key hx'

end Projection

/-! ### The coefficients of a character combination -/

section Coefficients

variable {N : ℕ} [NeZero N]

/-- `Ŵ(x, y) = ∑_b W(x, b) e(b y / N)`, with `e(z / N)` written `ZMod.stdAddChar z`. -/
private def wHat (W : (Fin 2 → ZMod N) → ℂ) (x y : ZMod N) : ℂ :=
  ∑ b : ZMod N, W ![x, b] * ZMod.stdAddChar (b * y)

/-- `∑_{d k = N n} k G(d, k)`, the sum running over the divisors `d` of `N n`. -/
private def phiSeq (N : ℕ) (G : ZMod N → ZMod N → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ (N * n).divisors, (((N * n) / d : ℕ) : ℂ) * G d (((N * n) / d : ℕ) : ZMod N)

private lemma sum_fin_two_apply (f : (Fin 2 → ZMod N) → ℂ) :
    ∑ w, f w = ∑ x : ZMod N, ∑ b : ZMod N, f ![x, b] := by
  rw [← (finTwoArrowEquiv (ZMod N)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

private lemma stdAddChar_mul_natCast (b : ZMod N) (k : ℕ) :
    (ZMod.stdAddChar (b * (k : ZMod N)) : ℂ) = cexp (2 * π * I / N) ^ (b.val * k) := by
  rw [show b * (k : ZMod N) = ((b.val * k : ℕ) : ZMod N) by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val], ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma sum_mul_ite_eq (W : (Fin 2 → ZMod N) → ℂ) (s : ZMod N) (k : ℕ) :
    ∑ w, W w * (if s = w 0 then cexp (2 * π * I / N) ^ ((w 1).val * k) else 0) =
      wHat W s k := by
  rw [sum_fin_two_apply, Finset.sum_comm, wHat]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [stdAddChar_mul_natCast]

private lemma sum_mul_ite_eq_neg (W : (Fin 2 → ZMod N) → ℂ) (s : ZMod N) (k : ℕ) :
    ∑ w, W w * (if s = -w 0 then (cexp (2 * π * I / N))⁻¹ ^ ((w 1).val * k) else 0) =
      wHat W (-s) (-(k : ZMod N)) := by
  rw [sum_fin_two_apply, Finset.sum_comm, wHat]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h : ∀ x : ZMod N, (s = -x) ↔ (-s = x) := fun x ↦ neg_eq_iff_eq_neg.symm
  simp [h, mul_neg, AddChar.map_neg_eq_inv, stdAddChar_mul_natCast, inv_pow]

/-- For `r ≥ 1`, the `r`-th `q_N`-coefficient of `∑_w W(w) ℘_w` in terms of `Ŵ`. -/
private lemma sum_mul_coeff (W : (Fin 2 → ZMod N) → ℂ) {r : ℕ} (hr : r ≠ 0) :
    ∑ w, W w * weierstrassTorsionCoeff N w r = ∑ d ∈ r.divisors, ((r / d : ℕ) : ℂ) *
      (wHat W d ((r / d : ℕ) : ZMod N) + wHat W (-(d : ZMod N)) (-((r / d : ℕ) : ZMod N)) -
        (if (d : ZMod N) = 0 then 2 else 0) * ∑ w, W w) := by
  simp only [weierstrassTorsionCoeff, hr, ↓reduceIte, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← sum_mul_ite_eq W (d : ZMod N) (r / d), ← sum_mul_ite_eq_neg W (d : ZMod N) (r / d),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- For a weight `W` changing by `χ` and a unit `δ` of `ℤ / N ℤ`, `Ŵ(δ x, δ y) = χ(δ) Ŵ(x, y)`. -/
private lemma wHat_mul_unit {χ : DirichletCharacter ℂ N} {W : (Fin 2 → ZMod N) → ℂ}
    (hW : IsCharWeight χ W) (δ : (ZMod N)ˣ) (x y : ZMod N) :
    wHat W (δ * x) (δ * y) = χ δ * wHat W x y := by
  set b₁ : SL(2, ZMod N) := ⟨!![((δ⁻¹ : (ZMod N)ˣ) : ZMod N), 0; 0, (δ : ZMod N)], by
    rw [Matrix.det_fin_two_of]
    simp⟩ with hb₁
  have h10 : b₁ 1 0 = 0 := rfl
  have h11 : b₁ 1 1 = δ := rfl
  have hinv : ((b₁⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      !![(δ : ZMod N), 0; 0, ((δ⁻¹ : (ZMod N)ˣ) : ZMod N)] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb₁]
  have hlaw : ∀ a c : ZMod N,
      W ![a * δ, c * ((δ⁻¹ : (ZMod N)ˣ) : ZMod N)] = χ δ * W ![a, c] := by
    intro a c
    have := hW b₁ h10 ![a, c]
    rw [hinv, h11] at this
    convert this using 2
    funext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  unfold wHat
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Units.mulRight δ) _ _ fun b ↦ ?_
  simp only [Units.mulRight_apply]
  have h1 := hlaw x (b * δ)
  rw [mul_assoc, Units.mul_inv, mul_one] at h1
  rw [mul_comm (δ : ZMod N) x, h1]
  ring_nf

/-- For a weight `W` changing by `χ`, `Ŵ(x, y) = 0` unless `x y = 0` in `ℤ / N ℤ`. -/
private lemma wHat_eq_zero_of_mul_ne_zero {χ : DirichletCharacter ℂ N}
    {W : (Fin 2 → ZMod N) → ℂ} (hW : IsCharWeight χ W) {x y : ZMod N} (hxy : x * y ≠ 0) :
    wHat W x y = 0 := by
  set b₂ : SL(2, ZMod N) := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; simp⟩ with hb₂
  have h10 : b₂ 1 0 = 0 := rfl
  have h11 : b₂ 1 1 = 1 := rfl
  have hinv : ((b₂⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![1, -1; 0, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb₂]
  have hlaw : ∀ a c : ZMod N, W ![a, c - a] = W ![a, c] := by
    intro a c
    have := hW b₂ h10 ![a, c]
    rw [hinv, h11, map_one, one_mul] at this
    convert this using 2
    funext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  have hne : (ZMod.stdAddChar (x * y) : ℂ) ≠ 0 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.coe_ne_zero _
  have hshift : wHat W x y = ZMod.stdAddChar (x * y) * wHat W x y := by
    unfold wHat
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun b ↦ ?_
    simp only [Equiv.subRight_apply]
    rw [hlaw, show (b - x) * y = b * y + -(x * y) by ring, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_inv]
    field_simp
  have hne1 : (ZMod.stdAddChar (x * y) : ℂ) ≠ 1 := fun h ↦
    hxy (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
  have h0 : (1 - ZMod.stdAddChar (x * y)) * wHat W x y = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hne1))

private lemma sum_divisors_mul_ite (m : ℕ) :
    ∑ d ∈ (N * m).divisors, (((N * m) / d : ℕ) : ℂ) * (if (d : ZMod N) = 0 then 1 else 0) =
      ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsub : m.divisors.image (N * ·) ⊆ (N * m).divisors := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    rw [Nat.mem_divisors] at hd' ⊢
    exact ⟨Nat.mul_dvd_mul_left N hd'.1, Nat.mul_ne_zero (NeZero.ne N) hd'.2⟩
  rw [← Finset.sum_subset hsub, Finset.sum_image fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_left hN h]
  · have h1 : ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) = ∑ d ∈ m.divisors, ((m / d : ℕ) : ℂ) := by
      rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
      exact (Nat.sum_div_divisors m _).symm
    rw [h1]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [Nat.mul_div_mul_left _ _ hN]
  · intro d hd hnot
    have h : ¬ ((d : ZMod N) = 0) := by
      rw [ZMod.natCast_eq_zero_iff]
      rintro ⟨d', rfl⟩
      refine hnot (Finset.mem_image.mpr ⟨d', Nat.mem_divisors.mpr ⟨?_, fun h0 ↦ ?_⟩, rfl⟩)
      · exact Nat.dvd_of_mul_dvd_mul_left hN (Nat.dvd_of_mem_divisors hd)
      · exact (Nat.mem_divisors.mp hd).2 (by simp [h0])
    simp [h]

/-- An expansion in `q_N = exp(2πiτ / N)` supported on the multiples of `N` is an expansion in
`q = exp(2πiτ)`. -/
private lemma hasSum_qParam_one {a : ℕ → ℂ} {S : ℂ} (τ : ℍ) (ha : ∀ r, ¬ N ∣ r → a r = 0)
    (h : HasSum (fun r ↦ a r * cexp (2 * π * I * τ / N) ^ r) S) :
    HasSum (fun n ↦ a (N * n) • Function.Periodic.qParam 1 (τ : ℂ) ^ n) S := by
  have hinj : Function.Injective (fun n : ℕ ↦ N * n) :=
    fun x y hxy ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne N)) hxy
  have hzero : ∀ r ∉ Set.range (fun n : ℕ ↦ N * n),
      a r * cexp (2 * π * I * τ / N) ^ r = 0 := by
    intro r hr
    rw [ha r fun ⟨n, hn⟩ ↦ hr ⟨n, hn.symm⟩, zero_mul]
  have hQ : cexp (2 * π * I * τ / N) ^ N = Function.Periodic.qParam 1 (τ : ℂ) := by
    rw [← Complex.exp_nat_mul, Function.Periodic.qParam, Complex.ofReal_one, div_one]
    congr 1
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
  refine ((hinj.hasSum_iff hzero).mpr h).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, pow_mul, hQ]

/-- **The `q`-coefficients of a character combination.** For `N ≥ 1`, an even Dirichlet character
`χ` modulo `N` (`χ (-1) = 1`), a weight `W` with `W 0 = 0` changing by `χ` and `m ≥ 1`, the
`m`-th `q`-coefficient of `∑_{w ≠ 0} W(w) ℘_w` is `2 (∑_{d k = N m} k Ŵ(d, k) - (∑_w W(w)) σ₁(m))`,
with `σ₁ = ArithmeticFunction.sigma 1`. -/
private lemma qCoeff_combGamma1 {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = 1)
    {W : (Fin 2 → ZMod N) → ℂ} (hW0 : W 0 = 0) (hW : IsCharWeight χ W) {m : ℕ} (hm : m ≠ 0) :
    ModularFormClass.qCoeff (combGamma1 χ W hW) m =
      2 * (phiSeq N (wHat W) m - (∑ w, W w) * (ArithmeticFunction.sigma 1 m : ℂ)) := by
  set a : ℕ → ℂ := fun r ↦ ∑ w, W w * weierstrassTorsionCoeff N w r with ha
  have hsub : ∀ r, ∑ v : {v : Fin 2 → ZMod N // v ≠ 0}, W v * weierstrassTorsionCoeff N v r =
      a r := fun r ↦ by
    rw [ha, ← Finset.sum_subtype (Finset.univ.filter (· ≠ 0)) (by simp)
      (fun w ↦ W w * weierstrassTorsionCoeff N w r)]
    exact Finset.sum_filter_of_ne fun w _ hw h0 ↦ hw (by rw [h0, hW0, zero_mul])
  have hsupp : ∀ r, ¬ N ∣ r → a r = 0 := by
    intro r hr
    have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero N)
    change ∑ w, W w * weierstrassTorsionCoeff N w r = 0
    rw [sum_mul_coeff W hr0]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
    have hprod : (d : ZMod N) * ((r / d : ℕ) : ZMod N) ≠ 0 := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdr, ne_eq, ZMod.natCast_eq_zero_iff]
      exact hr
    have hd0 : (d : ZMod N) ≠ 0 := fun h ↦ hprod (by rw [h, zero_mul])
    rw [wHat_eq_zero_of_mul_ne_zero hW hprod,
      wHat_eq_zero_of_mul_ne_zero hW (by rwa [neg_mul_neg]), ite_eq_right hd0]
    ring
  have hΓ : (1 : ℝ) ∈ ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    by rw [strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1
  have hq : ModularFormClass.qCoeff (combGamma1 χ W hW) m = a (N * m) := by
    rw [ModularFormClass.qCoeff_eq]
    refine (ModularFormClass.qExpansion_coeff_unique (c := fun n ↦ a (N * n)) one_pos hΓ
      (fun τ ↦ ?_) m).symm
    refine hasSum_qParam_one τ hsupp ?_
    have h := hasSum_sum (s := Finset.univ) fun (v : {v : Fin 2 → ZMod N // v ≠ 0}) _ ↦
      (hasSum_weierstrassTorsion_qExpansion N v.2 τ).mul_left (W v)
    rw [coe_combGamma1, coe_comb]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    convert h using 1
    funext r
    rw [← hsub r, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hneg : ∀ x y : ZMod N, wHat W (-x) (-y) = wHat W x y := fun x y ↦ by
    have h := wHat_mul_unit hW (-1) x y
    simp only [Units.val_neg, Units.val_one, neg_one_mul] at h
    rw [h, hχ, one_mul]
  have hNm : N * m ≠ 0 := Nat.mul_ne_zero (NeZero.ne N) hm
  rw [hq]
  change ∑ w, W w * weierstrassTorsionCoeff N w (N * m) = _
  rw [sum_mul_coeff W hNm, ← sum_divisors_mul_ite (N := N) m, phiSeq]
  simp only [hneg]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

end Coefficients

/-! ### Change of basis to the Eisenstein family -/

section ChangeBasis

/-- `degen s t n = s (n / t)` if `t ∣ n`, and `0` otherwise. -/
private def degen (s : ℕ → ℂ) (t n : ℕ) : ℂ := if t ∣ n then s (n / t) else 0

/-- The divisor sum `σ₁ = ArithmeticFunction.sigma 1`, as a sequence of complex numbers. -/
private abbrev sigmaOne (n : ℕ) : ℂ := (ArithmeticFunction.sigma 1 n : ℕ)

private lemma degen_one (s : ℕ → ℂ) : degen s 1 = s := by
  funext n
  simp [degen]

/-- For `a, b > 0`, `degen (degen s a) b = degen s (a b)`. -/
private lemma degen_degen (s : ℕ → ℂ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    degen (degen s a) b n = degen s (a * b) n := by
  by_cases hbn : b ∣ n
  · obtain ⟨k, rfl⟩ := hbn
    have hk : b * k / b = k := Nat.mul_div_cancel_left k hb
    by_cases hak : a ∣ k
    · obtain ⟨j, rfl⟩ := hak
      have h1 : a * b ∣ b * (a * j) := ⟨j, by ring⟩
      have h2 : b * (a * j) / (a * b) = j := by
        rw [show b * (a * j) = a * b * j by ring]
        exact Nat.mul_div_cancel_left j (Nat.mul_pos ha hb)
      simp only [degen, hk, h1, h2, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left j ha]
    · have h1 : ¬ a * b ∣ b * k := by
        rintro ⟨c, hc⟩
        exact hak ⟨c, Nat.eq_of_mul_eq_mul_left hb (by rw [hc]; ring)⟩
      simp only [degen, hk, hak, h1, dvd_mul_right, ↓reduceIte]
  · have h1 : ¬ a * b ∣ n := fun h ↦ hbn (dvd_trans (dvd_mul_left b a) h)
    simp only [degen, hbn, h1, ↓reduceIte]

private lemma degen_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (t n : ℕ) :
    degen (fun m ↦ ∑ i ∈ s, f i m) t n = ∑ i ∈ s, degen (f i) t n := by
  unfold degen
  split_ifs <;> simp

private lemma degen_const_mul (c : ℂ) (f : ℕ → ℂ) (t n : ℕ) :
    degen (fun m ↦ c * f m) t n = c * degen f t n := by
  unfold degen
  split_ifs <;> simp

variable {N : ℕ} {χ : DirichletCharacter ℂ N}

/-- The span of the coefficient sequences of the Eisenstein family: `degen σ₁^{ψ,φ} t` for the
triples with `(u, v) ≠ (1, 1)` and, when `χ = 1`, `σ₁ - t degen σ₁ t` for `1 < t ∣ N`. -/
private def eisSpan (N : ℕ) (χ : DirichletCharacter ℂ N) : Submodule ℂ (ℕ → ℂ) :=
  Submodule.span ℂ (Set.range fun T : {T : CharacterTriple N χ // ¬ (T.u = 1 ∧ T.v = 1)} ↦
      degen (sigmaChar 1 T.1.ψ T.1.φ) T.1.t) ⊔
    Submodule.span ℂ (Set.range fun t : {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1} ↦
      fun n ↦ sigmaOne n - (t.1 : ℂ) * degen sigmaOne t.1 n)

/-- For `χ = 1` and `0 < t ∣ N`, the sequence `degen σ₁ t - t⁻¹ σ₁` lies in the span. -/
private lemma degen_sigmaOne_sub_mem (hχ : χ = 1) {t : ℕ} (ht : 0 < t) (htN : t ∣ N) :
    (fun n ↦ degen sigmaOne t n - (t : ℂ)⁻¹ * sigmaOne n) ∈ eisSpan N χ := by
  rcases Nat.lt_or_ge 1 t with h1 | h1
  · have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hkey : (fun n ↦ degen sigmaOne t n - (t : ℂ)⁻¹ * sigmaOne n) =
        (-(t : ℂ)⁻¹) • fun n ↦ sigmaOne n - (t : ℂ) * degen sigmaOne t n := by
      funext n
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hkey]
    exact Submodule.smul_mem _ _
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨t, h1, htN, hχ⟩, rfl⟩))
  · obtain rfl : t = 1 := by omega
    have h0 : (fun n ↦ degen sigmaOne 1 n - ((1 : ℕ) : ℂ)⁻¹ * sigmaOne n) = 0 := by
      funext n
      simp [degen_one]
    rw [h0]
    exact Submodule.zero_mem _

/-- For `χ = 1` and a finite family `(a_i, t_i)` with `0 < t_i ∣ N`, the sequence
`∑ a_i degen σ₁ t_i - (∑ a_i / t_i) σ₁` lies in the span. -/
private lemma sum_degen_sigmaOne_sub_mem (hχ : χ = 1) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (t : ι → ℕ) (ht : ∀ i ∈ s, 0 < t i ∧ t i ∣ N) :
    (fun n ↦ ∑ i ∈ s, a i * degen sigmaOne (t i) n - (∑ i ∈ s, a i / t i) * sigmaOne n) ∈
      eisSpan N χ := by
  have h : (fun n ↦ ∑ i ∈ s, a i * degen sigmaOne (t i) n -
      (∑ i ∈ s, a i / t i) * sigmaOne n) =
      ∑ i ∈ s, a i • fun n ↦ degen sigmaOne (t i) n - (t i : ℂ)⁻¹ * sigmaOne n := by
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (degen_sigmaOne_sub_mem hχ (ht i hi).1 (ht i hi).2)

/-- `∑_{d ∣ n} μ(d) = [n = 1]`. -/
private lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  split_ifs <;> simp

/-- For `n ≥ 1`, `n ∑_{d ∣ n} μ(d) / d = φ(n)`. -/
private lemma mul_sum_moebius_div {n : ℕ} (hn : 0 < n) :
    (n : ℂ) * ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) / d = n.totient := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
    (f := fun k : ℕ ↦ (k.totient : ℤ)) (g := fun k ↦ (k : ℤ))).mp (fun m _ ↦ by
      exact_mod_cast Nat.sum_totient m) n hn
  simp only [smul_eq_mul] at key
  rw [Nat.sum_divisorsAntidiagonal (fun a b ↦ (ArithmeticFunction.moebius a : ℤ) * (b : ℤ))] at key
  have h2 : ∑ i ∈ n.divisors, ((ArithmeticFunction.moebius i : ℤ) : ℂ) * ((n / i : ℕ) : ℂ) =
      (n.totient : ℂ) := by
    have := congrArg (fun z : ℤ ↦ (z : ℂ)) key
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
  rw [← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
  field_simp

/-! #### Strata -/

/-- The function on `ℤ / N ℤ` with value `ψ(x / D)` if `D ∣ x`, and `0` otherwise. -/
private def strat (N D : ℕ) (ψ : DirichletCharacter ℂ (N / D)) (x : ZMod N) : ℂ :=
  if D ∣ x.val then ψ ((x.val / D : ℕ) : ZMod (N / D)) else 0

/-- The coefficient of `strat N D ψ ⊗ strat N K φ` in a function `g` on `(ℤ / N ℤ)²`. -/
private def stratCoef (N D K : ℕ) [NeZero N] (g : ZMod N → ZMod N → ℂ)
    (ψ : DirichletCharacter ℂ (N / D)) (φ : DirichletCharacter ℂ (N / K)) : ℂ :=
  (((N / D).totient * (N / K).totient : ℕ) : ℂ)⁻¹ *
    ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y

section Lemmas

variable {D : ℕ}

private lemma strat_natCast (hD : D ∣ N) (ψ : DirichletCharacter ℂ (N / D)) (a : ℕ) :
    strat N D ψ (a : ZMod N) = if D ∣ a then ψ ((a / D : ℕ) : ZMod (N / D)) else 0 := by
  have key : a % N / D = a / D % (N / D) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hD]
    exact Nat.mod_mul_right_div_self a D (N / D)
  simp only [strat, ZMod.val_natCast, Nat.dvd_mod_iff hD, key, ZMod.natCast_mod]

private lemma gcd_eq_of_isUnit (hD : D ∣ N) {a : ℕ} (ha : D ∣ a)
    (hu : IsUnit ((a / D : ℕ) : ZMod (N / D))) : Nat.gcd a N = D := by
  rw [ZMod.isUnit_iff_coprime] at hu
  calc Nat.gcd a N = Nat.gcd (D * (a / D)) (D * (N / D)) := by
        rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hD]
    _ = D * Nat.gcd (a / D) (N / D) := Nat.gcd_mul_left _ _ _
    _ = D := by rw [Nat.Coprime.gcd_eq_one hu, mul_one]

private lemma isUnit_of_gcd_eq (hN : N ≠ 0) {a : ℕ} (h : Nat.gcd a N = D) :
    D ∣ a ∧ IsUnit ((a / D : ℕ) : ZMod (N / D)) := by
  refine ⟨by rw [← h]; exact Nat.gcd_dvd_left a N, ?_⟩
  rw [ZMod.isUnit_iff_coprime]
  have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hN))
  rwa [h] at this

private lemma gcd_eq_of_strat_ne_zero (hD : D ∣ N) {ψ : DirichletCharacter ℂ (N / D)}
    {x : ZMod N} (h : strat N D ψ x ≠ 0) : Nat.gcd x.val N = D := by
  unfold strat at h
  by_cases hx : D ∣ x.val
  · rw [ite_eq_left hx] at h
    exact gcd_eq_of_isUnit hD hx (by_contra fun hu ↦ h (ψ.map_nonunit hu))
  · exact absurd (ite_eq_right hx) h

private lemma sum_inv_mul_eq {n : ℕ} [NeZero n] (a' a : ZMod n) :
    ∑ ψ : DirichletCharacter ℂ n, ψ⁻¹ a' * ψ a =
      if IsUnit a' ∧ a' = a then (n.totient : ℂ) else 0 := by
  by_cases hu : IsUnit a'
  · obtain ⟨u, rfl⟩ := hu
    have e : ∀ ψ : DirichletCharacter ℂ n, ψ⁻¹ (u : ZMod n) = ψ (u : ZMod n)⁻¹ := fun ψ ↦ by
      rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    simp only [e, Units.isUnit, true_and]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit a
  · simp only [MulChar.map_nonunit _ hu, zero_mul, Finset.sum_const_zero, hu, false_and,
      ↓reduceIte]

variable [NeZero N]

private lemma strat_units_mul (hD : D ∣ N) (ψ : DirichletCharacter ℂ (N / D)) (δ : (ZMod N)ˣ)
    (x : ZMod N) :
    strat N D ψ ((δ : ZMod N) * x) =
      DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ δ * strat N D ψ x := by
  have hδ : Nat.Coprime D (δ : ZMod N).val :=
    ((ZMod.val_coe_unit_coprime δ).coprime_dvd_right hD).symm
  have e : (δ : ZMod N) * x = (((δ : ZMod N).val * x.val : ℕ) : ZMod N) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [e, strat_natCast hD, DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.cast_eq_val, strat]
  by_cases hx : D ∣ x.val
  · simp only [hδ.dvd_mul_left, hx, ↓reduceIte, Nat.mul_div_assoc _ hx, Nat.cast_mul, map_mul]
  · simp only [hδ.dvd_mul_left, hx, ↓reduceIte, mul_zero]

private lemma sum_strat_inv_mul_strat (hD : D ∣ N) [NeZero (N / D)] (x' x : ZMod N) :
    ∑ ψ : DirichletCharacter ℂ (N / D), strat N D ψ⁻¹ x' * strat N D ψ x =
      if x' = x ∧ Nat.gcd x.val N = D then ((N / D).totient : ℂ) else 0 := by
  have hN : N ≠ 0 := NeZero.ne N
  by_cases hx' : D ∣ x'.val
  · by_cases hx : D ∣ x.val
    · simp only [strat, hx', hx, ↓reduceIte]
      rw [sum_inv_mul_eq]
      have hiff : (IsUnit ((x'.val / D : ℕ) : ZMod (N / D)) ∧
          ((x'.val / D : ℕ) : ZMod (N / D)) = ((x.val / D : ℕ) : ZMod (N / D))) ↔
          (x' = x ∧ Nat.gcd x.val N = D) := by
        constructor
        · rintro ⟨hu, he⟩
          have hlt : ∀ z : ZMod N, z.val / D < N / D := fun z ↦
            Nat.div_lt_div_of_lt_of_dvd hD (ZMod.val_lt z)
          have hq : x'.val / D = x.val / D := by
            have := congrArg ZMod.val he
            rwa [ZMod.val_cast_of_lt (hlt x'), ZMod.val_cast_of_lt (hlt x)] at this
          obtain rfl : x' = x := ZMod.val_injective N ((Nat.div_left_inj hx' hx).mp hq)
          exact ⟨rfl, gcd_eq_of_isUnit hD hx hu⟩
        · rintro ⟨rfl, hg⟩
          exact ⟨(isUnit_of_gcd_eq hN hg).2, rfl⟩
      simp only [hiff]
    · have hc : ¬ (x' = x ∧ Nat.gcd x.val N = D) := fun hc ↦
        hx (by rw [← hc.2]; exact Nat.gcd_dvd_left _ _)
      simp only [strat, hx, hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · have hc : ¬ (x' = x ∧ Nat.gcd x.val N = D) := fun hc ↦
      hx' (by rw [hc.1, ← hc.2]; exact Nat.gcd_dvd_left _ _)
    simp only [strat, hx', hc, ↓reduceIte, zero_mul, Finset.sum_const_zero]

private lemma sum_strat_mul_coef (hD : D ∣ N) [NeZero (N / D)] (h : ZMod N → ℂ) (x : ZMod N) :
    ∑ ψ : DirichletCharacter ℂ (N / D),
        ((N / D).totient : ℂ)⁻¹ * (∑ x' : ZMod N, strat N D ψ⁻¹ x' * h x') * strat N D ψ x =
      if Nat.gcd x.val N = D then h x else 0 := by
  have hT : ((N / D).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
  calc ∑ ψ : DirichletCharacter ℂ (N / D),
        ((N / D).totient : ℂ)⁻¹ * (∑ x' : ZMod N, strat N D ψ⁻¹ x' * h x') * strat N D ψ x
      = ((N / D).totient : ℂ)⁻¹ * ∑ x' : ZMod N, h x' *
          ∑ ψ : DirichletCharacter ℂ (N / D), strat N D ψ⁻¹ x' * strat N D ψ x := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
        ring
    _ = if Nat.gcd x.val N = D then h x else 0 := by
        simp only [sum_strat_inv_mul_strat hD]
        by_cases hx : Nat.gcd x.val N = D
        · simp only [hx, and_true, mul_ite, mul_zero, Fintype.sum_ite_eq', ↓reduceIte]
          field_simp
        · simp only [hx, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]

end Lemmas

private lemma sigmaChar_eq_sum_div {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (n : ℕ) :
    sigmaChar 1 ψ φ n =
      ∑ d ∈ n.divisors, ψ (d : ZMod u) * φ ((n / d : ℕ) : ZMod v) * ((n / d : ℕ) : ℂ) := by
  rw [sigmaChar, ← Nat.sum_div_divisors n
    (fun m ↦ ψ ((n / m : ℕ) : ZMod u) * φ (m : ZMod v) * (m : ℂ) ^ 1)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd' := Nat.mem_divisors.mp hd
  rw [Nat.div_div_self hd'.1 hd'.2, pow_one]

/-- Reindexing a divisor sum along `d' ↦ D d'` when the summand vanishes off the image. -/
private lemma sum_divisors_eq_of_vanish {a b D : ℕ} (F : ℕ → ℂ) (hD : 0 < D)
    (hsub : ∀ d' ∈ b.divisors, D * d' ∈ a.divisors)
    (hvan : ∀ d ∈ a.divisors, F d ≠ 0 → ∃ d' ∈ b.divisors, d = D * d') :
    ∑ d ∈ a.divisors, F d = ∑ d' ∈ b.divisors, F (D * d') := by
  rw [← Finset.sum_image (f := F) (g := (D * ·))
    fun x _ y _ hxy ↦ Nat.eq_of_mul_eq_mul_left hD hxy]
  symm
  refine Finset.sum_subset (fun d hd ↦ ?_) (fun d hd hnot ↦ ?_)
  · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    exact hsub d' hd'
  · by_contra hF
    obtain ⟨d', hd', rfl⟩ := hvan d hd hF
    exact hnot (Finset.mem_image.mpr ⟨d', hd', rfl⟩)

/-- For `D, K ∣ N` with `N ∣ D K`, the divisor sum `phiSeq` of `strat N D ψ ⊗ strat N K φ` is
`K degen σ₁^{ψ,φ} (D K / N)`. -/
private lemma phiSeq_strat [NeZero N] {D K : ℕ} (hD : D ∣ N) (hK : K ∣ N) (hDK : N ∣ D * K)
    (ψ : DirichletCharacter ℂ (N / D)) (φ : DirichletCharacter ℂ (N / K)) (n : ℕ) :
    phiSeq N (fun x y ↦ strat N D ψ x * strat N K φ y) n =
      (K : ℂ) * degen (sigmaChar 1 ψ φ) (D * K / N) n := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD hN
  have hK0 : 0 < K := Nat.pos_of_dvd_of_pos hK hN
  obtain ⟨m, hm⟩ := hDK
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hm
    exact (Nat.mul_pos hD0 hK0).ne' hm
  have key : ∀ d, d ∣ N * n → D ∣ d → K ∣ N * n / d → m * (d / D * (N * n / d / K)) = n := by
    intro d hd hDd hKd
    apply Nat.eq_of_mul_eq_mul_left hN
    calc N * (m * (d / D * (N * n / d / K))) = (N * m) * (d / D * (N * n / d / K)) := by ring
      _ = (D * (d / D)) * (K * (N * n / d / K)) := by rw [← hm]; ring
      _ = N * n := by
        rw [Nat.mul_div_cancel' hDd, Nat.mul_div_cancel' hKd, Nat.mul_div_cancel' hd]
  rw [hm, Nat.mul_div_cancel_left m hN]
  simp only [phiSeq, degen, strat_natCast hD, strat_natCast hK]
  by_cases hmn : m ∣ n
  · obtain ⟨n', rfl⟩ := hmn
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n' hm0]
    have hNn : N * (m * n') = D * (K * n') := by rw [← mul_assoc, ← hm, mul_assoc]
    refine (sum_divisors_eq_of_vanish (b := n') _ hD0 ?_ ?_).trans ?_
    · intro d' hd'
      rw [Nat.mem_divisors] at hd' ⊢
      refine ⟨?_, mul_ne_zero hN.ne' (mul_ne_zero hm0.ne' hd'.2)⟩
      rw [hNn]
      exact Nat.mul_dvd_mul_left D (Dvd.dvd.mul_left hd'.1 K)
    · intro d hd hF
      rw [Nat.mem_divisors] at hd
      have hDd : D ∣ d := by
        by_contra hc
        exact hF (by simp only [hc, ↓reduceIte, zero_mul, mul_zero])
      have hKd : K ∣ N * (m * n') / d := by
        by_contra hc
        exact hF (by simp only [hc, ↓reduceIte, mul_zero])
      have h2 : d / D * (N * (m * n') / d / K) = n' :=
        Nat.eq_of_mul_eq_mul_left hm0 (key d hd.1 hDd hKd)
      refine ⟨d / D, Nat.mem_divisors.mpr ⟨Dvd.intro _ h2, ?_⟩, (Nat.mul_div_cancel' hDd).symm⟩
      rintro rfl
      exact hd.2 (by rw [mul_zero, mul_zero])
    · rw [sigmaChar_eq_sum_div ψ φ n', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d' hd' ↦ ?_
      have hd'n : d' ∣ n' := Nat.dvd_of_mem_divisors hd'
      have e1 : N * (m * n') / (D * d') = K * (n' / d') := by
        rw [hNn, Nat.mul_div_mul_left _ _ hD0, Nat.mul_div_assoc _ hd'n]
      simp only [e1, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hD0,
        Nat.mul_div_cancel_left _ hK0]
      rw [Nat.cast_mul]
      ring
  · simp only [hmn, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [Nat.mem_divisors] at hd
    by_cases hDd : D ∣ d
    · by_cases hKd : K ∣ N * n / d
      · exact absurd (Dvd.intro _ (key d hd.1 hDd hKd)) hmn
      · simp only [hKd, ↓reduceIte, mul_zero]
    · simp only [hDd, ↓reduceIte, zero_mul, mul_zero]

private lemma eq_sum_stratCoef [NeZero N] {D K : ℕ} (hD : D ∣ N) (hK : K ∣ N) [NeZero (N / D)]
    [NeZero (N / K)] (g : ZMod N → ZMod N → ℂ) (x y : ZMod N) :
    (if Nat.gcd x.val N = D ∧ Nat.gcd y.val N = K then g x y else 0) =
      ∑ ψ : DirichletCharacter ℂ (N / D), ∑ φ : DirichletCharacter ℂ (N / K),
        stratCoef N D K g ψ φ * (strat N D ψ x * strat N K φ y) := by
  have step : ∀ ψ : DirichletCharacter ℂ (N / D),
      ∑ φ : DirichletCharacter ℂ (N / K),
        stratCoef N D K g ψ φ * (strat N D ψ x * strat N K φ y) =
        ((N / D).totient : ℂ)⁻¹ * (∑ x' : ZMod N, strat N D ψ⁻¹ x' *
          ∑ φ : DirichletCharacter ℂ (N / K), ((N / K).totient : ℂ)⁻¹ *
            (∑ y' : ZMod N, strat N K φ⁻¹ y' * g x' y') * strat N K φ y) * strat N D ψ x := by
    intro ψ
    simp only [stratCoef, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun φ _ ↦
      Finset.sum_congr rfl fun y' _ ↦ ?_
    push_cast
    ring
  simp only [step, sum_strat_mul_coef hD, sum_strat_mul_coef hK]
  by_cases hx : Nat.gcd x.val N = D <;> by_cases hy : Nat.gcd y.val N = K <;> simp [hx, hy]

/-- For `g` transforming by `χ` under the units, `stratCoef` changes by the twist of the pair. -/
private lemma stratSum_units [NeZero N] {D K : ℕ} (hD : D ∣ N) (hK : K ∣ N)
    (χ : DirichletCharacter ℂ N) (g : ZMod N → ZMod N → ℂ)
    (hg : ∀ δ : (ZMod N)ˣ, ∀ x y, g (δ * x) (δ * y) = χ δ * g x y)
    (ψ : DirichletCharacter ℂ (N / D)) (φ : DirichletCharacter ℂ (N / K)) (δ : (ZMod N)ˣ) :
    ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y =
      (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ)⁻¹ δ *
        (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ)⁻¹ δ * χ δ *
          ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y := by
  have e : ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ (δ * x) * strat N K φ⁻¹ (δ * y) *
        g (δ * x) (δ * y) =
      ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y := by
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (Equiv.sum_comp (Units.mulLeft δ)
      (fun x ↦ ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y))
    exact Equiv.sum_comp (Units.mulLeft δ)
      (fun y ↦ strat N D ψ⁻¹ (δ * x) * strat N K φ⁻¹ y * g (δ * x) y)
  conv_lhs => rw [← e]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [strat_units_mul hD, strat_units_mul hK, hg, map_inv, map_inv]
  ring

private lemma stratCoef_eq_zero_of_twist [NeZero N] {D K : ℕ} (hD : D ∣ N) (hK : K ∣ N)
    [NeZero (N / D)] [NeZero (N / K)] (χ : DirichletCharacter ℂ N) (g : ZMod N → ZMod N → ℂ)
    (hg : ∀ δ : (ZMod N)ˣ, ∀ x y, g (δ * x) (δ * y) = χ δ * g x y)
    (ψ : DirichletCharacter ℂ (N / D)) (φ : DirichletCharacter ℂ (N / K))
    (h : DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ *
      DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ ≠ χ) :
    stratCoef N D K g ψ φ = 0 := by
  have hmi : ∀ (n : ℕ) (ε : DirichletCharacter ℂ n) (δ : (ZMod n)ˣ), ε δ * ε⁻¹ δ = 1 :=
    fun n ε δ ↦ by rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe]
  have hS : ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y = 0 := by
    by_contra hne
    refine h (MulChar.ext fun δ ↦ mul_right_cancel₀ hne ?_)
    have e := stratSum_units hD hK χ g hg ψ φ δ
    calc (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ *
          DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ) δ *
          ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y
        = (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ δ *
            (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ)⁻¹ δ) *
          (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ δ *
            (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ)⁻¹ δ) * χ δ *
          ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y := by
          conv_lhs => rw [e]
          rw [MulChar.mul_apply]
          ring
      _ = χ δ * ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y := by
          rw [hmi, hmi, one_mul, one_mul]
  simp only [stratCoef, hS, mul_zero]

private lemma stratCoef_eq_zero_of_support [NeZero N] {D K : ℕ} (hD : D ∣ N) (hK : K ∣ N)
    (g : ZMod N → ZMod N → ℂ) (hg : ∀ x y, g x y ≠ 0 → N ∣ x.val * y.val)
    (ψ : DirichletCharacter ℂ (N / D)) (φ : DirichletCharacter ℂ (N / K)) (h : ¬ N ∣ D * K) :
    stratCoef N D K g ψ φ = 0 := by
  have hS : ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_contra hne
    obtain ⟨h12, h3⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h12
    have := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (hg x y h3)
    rw [Nat.gcd_comm N x.val, Nat.gcd_comm N y.val, gcd_eq_of_strat_ne_zero hD h1,
      gcd_eq_of_strat_ne_zero hK h2] at this
    exact h this
  simp only [stratCoef, hS, mul_zero]

/-! #### Divisor sums of lifted characters -/

private lemma sigmaChar_eq_sum_divisorsAntidiagonal {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (n : ℕ) :
    sigmaChar 1 ψ φ n =
      ∑ p ∈ n.divisorsAntidiagonal, ψ (p.1 : ZMod u) * φ (p.2 : ZMod v) * (p.2 : ℂ) := by
  rw [sigmaChar, Nat.sum_divisorsAntidiagonal' (fun a m ↦ ψ (a : ZMod u) * φ (m : ZMod v) *
    (m : ℂ))]
  simp only [pow_one]

/-- For `u ∣ A`, `(ψ↑A)(a) = ∑_{e ∣ A, e ∣ a} μ(e) ψ(a)`. -/
private lemma changeLevel_natCast_eq_sum_moebius {u A : ℕ} [NeZero A] (hu : u ∣ A)
    (ψ : DirichletCharacter ℂ u) (a : ℕ) :
    DirichletCharacter.changeLevel hu ψ (a : ZMod A) =
      ∑ e ∈ A.divisors,
        if e ∣ a then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ψ (a : ZMod u) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  have hfilter : A.divisors.filter (· ∣ a) = (Nat.gcd a A).divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
    have := NeZero.ne A
    tauto
  rw [hfilter, sum_moebius_divisors]
  by_cases hcop : Nat.gcd a A = 1
  · obtain ⟨w, hw⟩ := (ZMod.isUnit_iff_coprime a A).mpr hcop
    rw [← hw, DirichletCharacter.changeLevel_eq_cast_of_dvd, hw, ZMod.cast_natCast hu]
    simp [hcop]
  · rw [MulChar.map_nonunit _ fun h ↦ hcop ((ZMod.isUnit_iff_coprime a A).mp h)]
    simp [hcop]

/-- The part of `σ₁^{ψ,φ}(n)` from the pairs `(a, m)`, `a m = n`, with `e ∣ a` and `f ∣ m`. -/
private lemma sum_divisorsAntidiagonal_dvd_dvd {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) {e f : ℕ} (he : 0 < e) (hf : 0 < f) (n : ℕ) :
    ∑ p ∈ n.divisorsAntidiagonal,
        (if e ∣ p.1 ∧ f ∣ p.2 then ψ (p.1 : ZMod u) * φ (p.2 : ZMod v) * (p.2 : ℂ) else 0) =
      ψ (e : ZMod u) * φ (f : ZMod v) * (f : ℂ) * degen (sigmaChar 1 ψ φ) (e * f) n := by
  by_cases hn : e * f ∣ n
  · obtain ⟨M, rfl⟩ := hn
    have hef : 0 < e * f := Nat.mul_pos he hf
    have hset : (e * f * M).divisorsAntidiagonal.filter (fun p ↦ e ∣ p.1 ∧ f ∣ p.2) =
        M.divisorsAntidiagonal.image (fun p ↦ (e * p.1, f * p.2)) := by
      ext ⟨a, m⟩
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_image,
        Prod.mk.injEq, Prod.exists]
      constructor
      · rintro ⟨⟨ham, hne⟩, ⟨a', rfl⟩, ⟨m', rfl⟩⟩
        refine ⟨a', m', ⟨?_, ?_⟩, rfl, rfl⟩
        · apply Nat.eq_of_mul_eq_mul_left hef
          rw [← ham]
          ring
        · rintro rfl
          simp at hne
      · rintro ⟨a', m', ⟨ham, hne⟩, rfl, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_right e a', dvd_mul_right f m'⟩
        · rw [← ham]
          ring
        · exact mul_ne_zero hef.ne' hne
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (e * p.1, f * p.2))
        (M.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
      intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left he hpq.1) (Nat.eq_of_mul_eq_mul_left hf hpq.2)
    have hdeg : degen (sigmaChar 1 ψ φ) (e * f) (e * f * M) = sigmaChar 1 ψ φ M := by
      simp only [degen, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left M hef]
    rw [← Finset.sum_filter, hset, Finset.sum_image hinj, hdeg,
      sigmaChar_eq_sum_divisorsAntidiagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Nat.cast_mul, map_mul]
    ring
  · have hdeg : degen (sigmaChar 1 ψ φ) (e * f) n = 0 := by
      simp only [degen, hn, ↓reduceIte]
    rw [hdeg, mul_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hnot : ¬ (e ∣ p.1 ∧ f ∣ p.2) := fun ⟨h1, h2⟩ ↦
      hn ((Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ mul_dvd_mul h1 h2)
    simp only [hnot, ↓reduceIte]

/-- **Divisor sums of lifted characters.** For `u ∣ A` and `v ∣ B`,
`σ₁^{ψ↑A, φ↑B}(n) = ∑_{e ∣ A} ∑_{f ∣ B} μ(e) μ(f) ψ(e) φ(f) f σ₁^{ψ,φ}(n / (e f))`, the term of
`(e, f)` being `0` unless `e f ∣ n`. -/
private lemma sigmaChar_changeLevel {u A v B : ℕ} [NeZero A] [NeZero B] (hu : u ∣ A) (hv : v ∣ B)
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (n : ℕ) :
    sigmaChar 1 (DirichletCharacter.changeLevel hu ψ) (DirichletCharacter.changeLevel hv φ) n =
      ∑ e ∈ A.divisors, ∑ f ∈ B.divisors,
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ) *
          ψ (e : ZMod u) * φ (f : ZMod v) * (f : ℂ) * degen (sigmaChar 1 ψ φ) (e * f) n := by
  have hexp : ∀ p : ℕ × ℕ,
      DirichletCharacter.changeLevel hu ψ (p.1 : ZMod A) *
          DirichletCharacter.changeLevel hv φ (p.2 : ZMod B) * (p.2 : ℂ) =
        ∑ e ∈ A.divisors, ∑ f ∈ B.divisors,
          ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ) *
            (if e ∣ p.1 ∧ f ∣ p.2 then ψ (p.1 : ZMod u) * φ (p.2 : ZMod v) * (p.2 : ℂ)
              else 0) := by
    intro p
    rw [changeLevel_natCast_eq_sum_moebius hu, changeLevel_natCast_eq_sum_moebius hv,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases h1 : e ∣ p.1
    · by_cases h2 : f ∣ p.2
      · simp only [h1, h2, and_self, ↓reduceIte]
        ring
      · simp [h1, h2]
    · simp [h1]
  rw [sigmaChar_eq_sum_divisorsAntidiagonal, Finset.sum_congr rfl fun p _ ↦ hexp p,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [← Finset.mul_sum, sum_divisorsAntidiagonal_dvd_dvd ψ φ (Nat.pos_of_mem_divisors he)
    (Nat.pos_of_mem_divisors hf)]
  ring

/-! #### Splitting `Ŵ` along the strata -/

private lemma phiSeq_finsetSum {ι : Type*} (s : Finset ι) (G : ι → ZMod N → ZMod N → ℂ)
    (n : ℕ) : phiSeq N (fun x y ↦ ∑ i ∈ s, G i x y) n = ∑ i ∈ s, phiSeq N (G i) n := by
  unfold phiSeq
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private lemma phiSeq_const_mul (c : ℂ) (G : ZMod N → ZMod N → ℂ) (n : ℕ) :
    phiSeq N (fun x y ↦ c * G x y) n = c * phiSeq N G n := by
  unfold phiSeq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

private lemma phiSeq_congr {G G' : ZMod N → ZMod N → ℂ} (h : ∀ x y, G x y = G' x y) (n : ℕ) :
    phiSeq N G n = phiSeq N G' n := by
  simp only [phiSeq, h]

variable [NeZero N]

private lemma gcd_val_mem_divisors (x : ZMod N) : Nat.gcd x.val N ∈ N.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne N⟩

private lemma sum_strata (f : ℂ) (x y : ZMod N) :
    ∑ D ∈ N.divisors, ∑ K ∈ N.divisors,
      (if Nat.gcd x.val N = D ∧ Nat.gcd y.val N = K then f else 0) = f := by
  rw [Finset.sum_eq_single (Nat.gcd x.val N)]
  · rw [Finset.sum_eq_single (Nat.gcd y.val N)]
    · simp
    · intro K _ hK
      simp [Ne.symm hK]
    · exact fun h ↦ absurd (gcd_val_mem_divisors y) h
  · intro D _ hD
    exact Finset.sum_eq_zero fun K _ ↦ by simp [Ne.symm hD]
  · exact fun h ↦ absurd (gcd_val_mem_divisors x) h

omit [NeZero N] in
private lemma gcd_val_unit_mul (δ : (ZMod N)ˣ) (x : ZMod N) :
    Nat.gcd ((δ : ZMod N) * x).val N = Nat.gcd x.val N := by
  rw [ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm]
  exact Nat.Coprime.gcd_mul_left_cancel _ (ZMod.val_coe_unit_coprime δ)

/-- The restriction of `Ŵ` to the stratum `gcd(x, N) = D`, `gcd(y, N) = K`. -/
private def wStr (W : (Fin 2 → ZMod N) → ℂ) (D K : ℕ) (x y : ZMod N) : ℂ :=
  if Nat.gcd x.val N = D ∧ Nat.gcd y.val N = K then wHat W x y else 0

private lemma wStr_twist {W : (Fin 2 → ZMod N) → ℂ} (hW : IsCharWeight χ W) (D K : ℕ)
    (δ : (ZMod N)ˣ) (x y : ZMod N) : wStr W D K (δ * x) (δ * y) = χ δ * wStr W D K x y := by
  simp only [wStr, gcd_val_unit_mul]
  split_ifs
  · exact wHat_mul_unit hW δ x y
  · rw [mul_zero]

private lemma wStr_support {W : (Fin 2 → ZMod N) → ℂ} (hW : IsCharWeight χ W) (D K : ℕ)
    (x y : ZMod N) (h : wStr W D K x y ≠ 0) : N ∣ x.val * y.val := by
  unfold wStr at h
  split_ifs at h with hc
  · by_contra hN
    refine h (wHat_eq_zero_of_mul_ne_zero hW fun hxy ↦ hN ?_)
    have := congrArg ZMod.val hxy
    rw [ZMod.val_mul, ZMod.val_zero] at this
    exact Nat.dvd_of_mod_eq_zero this
  · exact absurd rfl h

private lemma strat_one_apply {D : ℕ} (hD : D ∣ N) (x : ZMod N) :
    strat N D (1 : DirichletCharacter ℂ (N / D)) x = if Nat.gcd x.val N = D then 1 else 0 := by
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold strat
  by_cases hDx : D ∣ x.val
  · rw [ite_eq_left hDx]
    obtain ⟨a, ha⟩ := hDx
    obtain ⟨b, hb⟩ := hD
    have hb0 : N / D = b := by rw [hb, Nat.mul_div_cancel_left _ hD0]
    have hgcd : Nat.gcd x.val N = D * Nat.gcd a b := by rw [ha, hb, Nat.gcd_mul_left]
    have hxa : x.val / D = a := by rw [ha, Nat.mul_div_cancel_left _ hD0]
    rw [hxa, hgcd]
    by_cases hab : Nat.gcd a b = 1
    · rw [MulChar.one_apply (by rw [ZMod.isUnit_iff_coprime, hb0]; exact hab), hab, mul_one]
      simp
    · rw [MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime, hb0]; exact hab)]
      have : D * Nat.gcd a b ≠ D := fun h ↦
        hab (Nat.eq_of_mul_eq_mul_left hD0 (h.trans (mul_one D).symm))
      simp [this]
  · have : Nat.gcd x.val N ≠ D := fun h ↦ hDx (h ▸ Nat.gcd_dvd_left _ _)
    simp [hDx, this]

private lemma strat_self_one_apply (y : ZMod N) :
    strat N N (1 : DirichletCharacter ℂ (N / N)) y = if y = 0 then 1 else 0 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsub : Subsingleton (ZMod (N / N)) := ZMod.subsingleton_iff.mpr (Nat.div_self hN)
  unfold strat
  by_cases hy : y = 0
  · subst hy
    have hu : IsUnit (((ZMod.val (0 : ZMod N)) / N : ℕ) : ZMod (N / N)) := by
      rw [Subsingleton.elim (((ZMod.val (0 : ZMod N)) / N : ℕ) : ZMod (N / N)) 1]
      exact isUnit_one
    rw [ite_eq_left (by simp), ite_eq_left rfl]
    exact MulChar.one_apply hu
  · have : ¬ N ∣ y.val := fun h ↦
      hy ((ZMod.val_eq_zero y).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt y)))
    simp [hy, this]

/-- **The total weight**: `∑_w W(w) = ∑_{D ∣ N} c_{D,N}(1, 1) φ(N / D)`. -/
private lemma sum_eq_sum_stratCoef (W : (Fin 2 → ZMod N) → ℂ) :
    ∑ w, W w = ∑ D ∈ N.divisors,
      stratCoef N D N (wStr W D N) 1 1 * ((N / D).totient : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hterm : ∀ D ∈ N.divisors, stratCoef N D N (wStr W D N) 1 1 * ((N / D).totient : ℂ) =
      ∑ x : ZMod N, if Nat.gcd x.val N = D then wHat W x 0 else 0 := by
    intro D hD
    have hDN : D ∣ N := Nat.dvd_of_mem_divisors hD
    have hφ : ((N / D).totient : ℂ) ≠ 0 := by
      have : 0 < N / D := Nat.div_pos (Nat.le_of_dvd hN hDN) (Nat.pos_of_dvd_of_pos hDN hN)
      exact_mod_cast (Nat.totient_pos.mpr this).ne'
    unfold stratCoef
    have htot : (N / N).totient = 1 := by rw [Nat.div_self hN, Nat.totient_one]
    rw [inv_one, inv_one, htot, mul_one]
    simp only [strat_one_apply hDN, strat_self_one_apply]
    have hin : ∀ x : ZMod N, ∑ y : ZMod N, (if Nat.gcd x.val N = D then (1 : ℂ) else 0) *
        (if y = 0 then 1 else 0) * wStr W D N x y =
        if Nat.gcd x.val N = D then wHat W x 0 else 0 := by
      intro x
      simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod N)]
      simp only [Finset.mem_univ, ↓reduceIte, wStr, ZMod.val_zero, Nat.gcd_zero_left, and_true]
      split_ifs <;> rfl
    simp only [hin]
    field_simp
  have hsum : ∑ w, W w = ∑ x : ZMod N, wHat W x 0 := by
    rw [sum_fin_two_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [wHat]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, hsum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Finset.sum_ite_eq, gcd_val_mem_divisors x, ↓reduceIte]

/-! #### Reduction to primitive characters -/

private lemma div_mul_div_eq_of_dvd {D K : ℕ} (hD : D ∣ N) (hK : K ∣ N) (hDK : N ∣ D * K) :
    D * K / N * (N / D) * (N / K) = N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hD0 := Nat.pos_of_dvd_of_pos hD hN
  have hK0 := Nat.pos_of_dvd_of_pos hK hN
  obtain ⟨a, ha⟩ := hD
  obtain ⟨b, hb⟩ := hK
  obtain ⟨m, hm⟩ := hDK
  have h1 : D * K / N = m := by rw [hm, Nat.mul_div_cancel_left _ hN]
  have h2 : N / D = a := by rw [ha, Nat.mul_div_cancel_left _ hD0]
  have h3 : N / K = b := by rw [hb, Nat.mul_div_cancel_left _ hK0]
  rw [h1, h2, h3]
  refine Nat.eq_of_mul_eq_mul_left hN ?_
  calc N * (m * a * b) = (N * m) * a * b := by ring
    _ = (D * K) * a * b := by rw [← hm]
    _ = (D * a) * (K * b) := by ring
    _ = N * N := by rw [← ha, ← hb]

/-- The coefficient `μ(e) μ(f) ψ₀(e) φ₀(f) f` of the Möbius reduction. -/
private def redCoef {u v : ℕ} (ψ₀ : DirichletCharacter ℂ u) (φ₀ : DirichletCharacter ℂ v)
    (e f : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ) *
    ψ₀ (e : ZMod u) * φ₀ (f : ZMod v) * (f : ℂ)

omit [NeZero N] in
private lemma degen_sigmaChar_changeLevel {u A v B : ℕ} [NeZero A] [NeZero B] (hu : u ∣ A)
    (hv : v ∣ B) (ψ₀ : DirichletCharacter ℂ u) (φ₀ : DirichletCharacter ℂ v) {m : ℕ}
    (hm : 0 < m) (n : ℕ) :
    degen (sigmaChar 1 (DirichletCharacter.changeLevel hu ψ₀)
      (DirichletCharacter.changeLevel hv φ₀)) m n =
      ∑ e ∈ A.divisors, ∑ f ∈ B.divisors,
        redCoef ψ₀ φ₀ e f * degen (sigmaChar 1 ψ₀ φ₀) (e * f * m) n := by
  have h1 : sigmaChar 1 (DirichletCharacter.changeLevel hu ψ₀)
      (DirichletCharacter.changeLevel hv φ₀) = fun k ↦ ∑ e ∈ A.divisors, ∑ f ∈ B.divisors,
        redCoef ψ₀ φ₀ e f * degen (sigmaChar 1 ψ₀ φ₀) (e * f) k := by
    funext k
    rw [sigmaChar_changeLevel hu hv ψ₀ φ₀ k]
    rfl
  rw [h1, degen_finsetSum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [degen_finsetSum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [degen_const_mul, degen_degen _
    (Nat.mul_pos (Nat.pos_of_mem_divisors he) (Nat.pos_of_mem_divisors hf)) hm]

/-- **A nontrivial pair of characters** gives sequences of the Eisenstein family: for `D, K ∣ N`
with `N ∣ D K`, `ψ` modulo `N / D` and `φ` modulo `N / K` inducing `χ` and not both trivial,
`degen σ₁^{ψ,φ} (D K / N)` lies in the span. -/
private lemma degen_mem_of_nontrivial {D K : ℕ} (hD : D ∣ N) (hK : K ∣ N) (hDK : N ∣ D * K)
    [NeZero (N / D)] [NeZero (N / K)] (ψ : DirichletCharacter ℂ (N / D))
    (φ : DirichletCharacter ℂ (N / K))
    (hψφ : DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ *
      DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ = χ)
    (hnt : ¬ (ψ = 1 ∧ φ = 1)) :
    (fun n ↦ degen (sigmaChar 1 ψ φ) (D * K / N) n) ∈ eisSpan N χ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hm0 : 0 < D * K / N := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos
    (Nat.pos_of_dvd_of_pos hD hN) (Nat.pos_of_dvd_of_pos hK hN)) hDK) hN
  have hmN := div_mul_div_eq_of_dvd hD hK hDK
  have hu : ψ.conductor ∣ N / D := ψ.conductor_dvd_level
  have hv : φ.conductor ∣ N / K := φ.conductor_dvd_level
  have hψ := DirichletCharacter.changeLevel_primitiveCharacter ψ
  have hφ := DirichletCharacter.changeLevel_primitiveCharacter φ
  have hfun : (fun n ↦ degen (sigmaChar 1 ψ φ) (D * K / N) n) =
      ∑ e ∈ (N / D).divisors, ∑ f ∈ (N / K).divisors,
        redCoef ψ.primitiveCharacter φ.primitiveCharacter e f •
          fun n ↦ degen (sigmaChar 1 ψ.primitiveCharacter φ.primitiveCharacter)
            (e * f * (D * K / N)) n := by
    funext n
    have h := degen_sigmaChar_changeLevel hu hv ψ.primitiveCharacter φ.primitiveCharacter hm0 n
    rw [hψ, hφ] at h
    rw [h]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  refine Submodule.sum_mem _ fun e he ↦ Submodule.sum_mem _ fun f hf ↦ ?_
  by_cases hc : redCoef ψ.primitiveCharacter φ.primitiveCharacter e f = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have hcop_e : Nat.Coprime e ψ.conductor := (ZMod.isUnit_iff_coprime e _).mp
    (by_contra fun h ↦ hc (by simp [redCoef, MulChar.map_nonunit _ h]))
  have hcop_f : Nat.Coprime f φ.conductor := (ZMod.isUnit_iff_coprime f _).mp
    (by_contra fun h ↦ hc (by simp [redCoef, MulChar.map_nonunit _ h]))
  have heu : e * ψ.conductor ∣ N / D :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_e (Nat.dvd_of_mem_divisors he) hu
  have hfv : f * φ.conductor ∣ N / K :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_f (Nat.dvd_of_mem_divisors hf) hv
  have hdiv : e * f * (D * K / N) * ψ.conductor * φ.conductor ∣ N := by
    rw [show e * f * (D * K / N) * ψ.conductor * φ.conductor =
      D * K / N * (e * ψ.conductor) * (f * φ.conductor) by ring]
    calc D * K / N * (e * ψ.conductor) * (f * φ.conductor) ∣ D * K / N * (N / D) * (N / K) :=
          Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ heu) hfv
      _ = N := hmN
  have hu' : ψ.conductor ∣ N := dvd_trans hu (Nat.div_dvd_of_dvd hD)
  have hv' : φ.conductor ∣ N := dvd_trans hv (Nat.div_dvd_of_dvd hK)
  have hchar : DirichletCharacter.changeLevel hu' ψ.primitiveCharacter *
      DirichletCharacter.changeLevel hv' φ.primitiveCharacter = χ := by
    rw [DirichletCharacter.changeLevel_trans ψ.primitiveCharacter hu (Nat.div_dvd_of_dvd hD),
      DirichletCharacter.changeLevel_trans φ.primitiveCharacter hv (Nat.div_dvd_of_dvd hK), hψ,
      hφ]
    exact hψφ
  have hnt' : ¬ (ψ.conductor = 1 ∧ φ.conductor = 1) := fun ⟨hu1, hv1⟩ ↦
    hnt ⟨DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hu1,
      DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hv1⟩
  have ht : e * f * (D * K / N) ≠ 0 := (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_mem_divisors he)
    (Nat.pos_of_mem_divisors hf)) hm0).ne'
  exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨⟨ψ.conductor, φ.conductor,
    ψ.primitiveCharacter, φ.primitiveCharacter, e * f * (D * K / N),
    ψ.primitiveCharacter_isPrimitive, φ.primitiveCharacter_isPrimitive, hu', hv', ht, hdiv,
    hchar⟩, hnt'⟩, rfl⟩)

/-- **The principal pair**: for `χ = 1`, `D, K ∣ N` with `N ∣ D K`, the sequence
`K degen σ₁^{1,1} (D K / N) - [K = N] φ(N / D) σ₁` lies in the span. -/
private lemma trivial_mem (hχ1 : χ = 1) {D K : ℕ} (hD : D ∣ N) (hK : K ∣ N) (hDK : N ∣ D * K)
    [NeZero (N / D)] [NeZero (N / K)] :
    (fun n ↦ (K : ℂ) * degen (sigmaChar 1 (1 : DirichletCharacter ℂ (N / D))
      (1 : DirichletCharacter ℂ (N / K))) (D * K / N) n -
        (if K = N then ((N / D).totient : ℂ) else 0) * sigmaOne n) ∈ eisSpan N χ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD hN
  have hK0 : 0 < K := Nat.pos_of_dvd_of_pos hK hN
  have hm0 : 0 < D * K / N := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hD0 hK0) hDK) hN
  have hmN := div_mul_div_eq_of_dvd hD hK hDK
  set s := (N / D).divisors ×ˢ (N / K).divisors with hs
  set a : ℕ × ℕ → ℂ := fun p ↦ (K : ℂ) * ((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) *
    ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * (p.2 : ℂ) with ha
  set t : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2 * (D * K / N) with ht
  have hone : sigmaChar 1 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) = sigmaOne :=
    funext fun n ↦ sigmaChar_one_one 1 n
  have h1 : ∀ e : ℕ, (1 : DirichletCharacter ℂ 1) (e : ZMod 1) = 1 := fun e ↦ by
    rw [Subsingleton.elim (e : ZMod 1) 1, map_one]
  have hexp : ∀ n, (K : ℂ) * degen (sigmaChar 1 (1 : DirichletCharacter ℂ (N / D))
      (1 : DirichletCharacter ℂ (N / K))) (D * K / N) n =
      ∑ p ∈ s, a p * degen sigmaOne (t p) n := by
    intro n
    have h := degen_sigmaChar_changeLevel (one_dvd (N / D)) (one_dvd (N / K))
      (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) hm0 n
    rw [DirichletCharacter.changeLevel_one, DirichletCharacter.changeLevel_one, hone] at h
    rw [h, Finset.mul_sum, hs, Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [redCoef, h1, ha, ht]
    ring
  have hts : ∀ p ∈ s, 0 < t p ∧ t p ∣ N := by
    intro p hp
    rw [hs, Finset.mem_product] at hp
    refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.pos_of_mem_divisors hp.1)
      (Nat.pos_of_mem_divisors hp.2)) hm0, ?_⟩
    rw [show t p = D * K / N * p.1 * p.2 by simp only [ht]; ring]
    calc D * K / N * p.1 * p.2 ∣ D * K / N * (N / D) * (N / K) :=
          Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hp.1))
            (Nat.dvd_of_mem_divisors hp.2)
      _ = N := hmN
  have hcoef : ∑ p ∈ s, a p / (t p : ℂ) = if K = N then ((N / D).totient : ℂ) else 0 := by
    have hm0' : ((D * K / N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hsplit : ∑ p ∈ s, a p / (t p : ℂ) = ((K : ℂ) / ((D * K / N : ℕ) : ℂ)) *
        (∑ e ∈ (N / D).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) / e) *
          (∑ f ∈ (N / K).divisors, ((ArithmeticFunction.moebius f : ℤ) : ℂ)) := by
      rw [hs, Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
      have hf0 : (f : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hf).ne'
      simp only [ha, ht]
      push_cast
      field_simp
    rw [hsplit, sum_moebius_divisors]
    by_cases hKN : K = N
    · subst hKN
      simp only [Nat.div_self hN, ↓reduceIte, mul_one]
      rw [Nat.mul_div_cancel _ hN, ← mul_sum_moebius_div (Nat.div_pos (Nat.le_of_dvd hN hD) hD0),
        Nat.cast_div hD (by exact_mod_cast hD0.ne')]
    · have h1 : N / K ≠ 1 := fun h ↦ hKN (by
        have := Nat.div_mul_cancel hK
        rwa [h, one_mul] at this)
      simp [h1, hKN]
  have hmain := sum_degen_sigmaOne_sub_mem hχ1 s a t hts
  rw [hcoef] at hmain
  convert hmain using 2 with n
  rw [hexp n]

/-- **One stratum**: for `W` changing by `χ` and `D, K ∣ N`, the sequence
`phiSeq (wStr W D K) - [K = N] c_{D,N}(1, 1) φ(N / D) σ₁` lies in the span. -/
private lemma stratum_mem {W : (Fin 2 → ZMod N) → ℂ} (hW : IsCharWeight χ W) {D K : ℕ}
    (hD : D ∈ N.divisors) (hK : K ∈ N.divisors) :
    (fun n ↦ phiSeq N (wStr W D K) n -
      (if K = N then stratCoef N D N (wStr W D N) 1 1 * ((N / D).totient : ℂ) else 0) *
        sigmaOne n) ∈ eisSpan N χ := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hDN : D ∣ N := Nat.dvd_of_mem_divisors hD
  have hKN : K ∣ N := Nat.dvd_of_mem_divisors hK
  have : NeZero (N / D) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd hN hDN) (Nat.pos_of_mem_divisors hD)).ne'⟩
  have : NeZero (N / K) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd hN hKN) (Nat.pos_of_mem_divisors hK)).ne'⟩
  have hG : ∀ x y, wStr W D K x y = ∑ ψ : DirichletCharacter ℂ (N / D),
      ∑ φ : DirichletCharacter ℂ (N / K),
        stratCoef N D K (wStr W D K) ψ φ * (strat N D ψ x * strat N K φ y) := by
    intro x y
    rw [← eq_sum_stratCoef hDN hKN (wStr W D K) x y]
    unfold wStr
    split_ifs <;> simp_all
  have hphi : ∀ n, phiSeq N (wStr W D K) n = ∑ ψ : DirichletCharacter ℂ (N / D),
      ∑ φ : DirichletCharacter ℂ (N / K), stratCoef N D K (wStr W D K) ψ φ *
        phiSeq N (fun x y ↦ strat N D ψ x * strat N K φ y) n := by
    intro n
    rw [phiSeq_congr hG, phiSeq_finsetSum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [phiSeq_finsetSum]
    exact Finset.sum_congr rfl fun φ _ ↦ by rw [phiSeq_const_mul]
  by_cases hDK : N ∣ D * K
  · set c : DirichletCharacter ℂ (N / D) → DirichletCharacter ℂ (N / K) → ℂ :=
      fun ψ φ ↦ stratCoef N D K (wStr W D K) ψ φ with hc
    have hsplit : (fun n ↦ phiSeq N (wStr W D K) n -
        (if K = N then stratCoef N D N (wStr W D N) 1 1 * ((N / D).totient : ℂ) else 0) *
          sigmaOne n) =
        (∑ ψ : DirichletCharacter ℂ (N / D), ∑ φ : DirichletCharacter ℂ (N / K),
          (if ψ = 1 ∧ φ = 1 then 0 else c ψ φ * (K : ℂ)) •
            (fun n ↦ degen (sigmaChar 1 ψ φ) (D * K / N) n)) +
        c 1 1 • (fun n ↦ (K : ℂ) * degen (sigmaChar 1 (1 : DirichletCharacter ℂ (N / D))
          (1 : DirichletCharacter ℂ (N / K))) (D * K / N) n -
            (if K = N then ((N / D).totient : ℂ) else 0) * sigmaOne n) := by
      funext n
      rw [hphi n]
      simp only [phiSeq_strat hDN hKN hDK, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      have hsep : ∀ ψ : DirichletCharacter ℂ (N / D), ∀ φ : DirichletCharacter ℂ (N / K),
          c ψ φ * ((K : ℂ) * degen (sigmaChar 1 ψ φ) (D * K / N) n) =
            (if ψ = 1 ∧ φ = 1 then 0 else c ψ φ * (K : ℂ)) *
              degen (sigmaChar 1 ψ φ) (D * K / N) n +
            (if ψ = 1 ∧ φ = 1 then c 1 1 * ((K : ℂ) *
              degen (sigmaChar 1 (1 : DirichletCharacter ℂ (N / D))
                (1 : DirichletCharacter ℂ (N / K))) (D * K / N) n) else 0) := by
        intro ψ φ
        by_cases h : ψ = 1 ∧ φ = 1
        · obtain ⟨rfl, rfl⟩ := h
          simp
        · simp only [h, ↓reduceIte, add_zero]
          ring
      have hdouble : ∀ X : ℂ, ∑ ψ : DirichletCharacter ℂ (N / D),
          ∑ φ : DirichletCharacter ℂ (N / K), (if ψ = 1 ∧ φ = 1 then X else 0) = X := by
        intro X
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ (N / D))]
        · rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ (N / K))]
          · simp
          · exact fun φ _ hφ ↦ by simp [hφ]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · exact fun ψ _ hψ ↦ Finset.sum_eq_zero fun φ _ ↦ by simp [hψ]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun φ _ ↦ hsep ψ φ]
      simp only [Finset.sum_add_distrib]
      rw [hdouble]
      by_cases hKN' : K = N
      · subst hKN'
        simp only [↓reduceIte, hc]
        ring
      · simp only [hKN', ↓reduceIte]
        ring
    rw [hsplit]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun ψ _ ↦ Submodule.sum_mem _ fun φ _ ↦ ?_) ?_
    · by_cases h : ψ = 1 ∧ φ = 1
      · simp only [h, and_self, ↓reduceIte, zero_smul]
        exact Submodule.zero_mem _
      · simp only [h, ↓reduceIte]
        by_cases hχψφ : DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hDN) ψ *
            DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hKN) φ = χ
        · exact Submodule.smul_mem _ _ (degen_mem_of_nontrivial hDN hKN hDK ψ φ hχψφ h)
        · rw [show c ψ φ = 0 from stratCoef_eq_zero_of_twist hDN hKN χ _ (wStr_twist hW D K) ψ φ
            hχψφ, zero_mul, zero_smul]
          exact Submodule.zero_mem _
    · by_cases hχ1 : χ = 1
      · exact Submodule.smul_mem _ _ (trivial_mem hχ1 hDN hKN hDK)
      · have hz : c 1 1 = 0 := by
          refine stratCoef_eq_zero_of_twist hDN hKN χ _ (wStr_twist hW D K) 1 1 ?_
          rw [DirichletCharacter.changeLevel_one, DirichletCharacter.changeLevel_one, one_mul]
          exact Ne.symm hχ1
        rw [hz, zero_smul]
        exact Submodule.zero_mem _
  · have hK' : K ≠ N := fun h ↦ hDK (h ▸ dvd_mul_left N D)
    have hzero : ∀ ψ φ, stratCoef N D K (wStr W D K) ψ φ = 0 := fun ψ φ ↦
      stratCoef_eq_zero_of_support hDN hKN _ (wStr_support hW D K) ψ φ hDK
    have h0 : (fun n ↦ phiSeq N (wStr W D K) n -
        (if K = N then stratCoef N D N (wStr W D N) 1 1 * ((N / D).totient : ℂ) else 0) *
          sigmaOne n) = 0 := by
      funext n
      rw [hphi n]
      simp [hzero, hK']
    rw [h0]
    exact Submodule.zero_mem _

/-- **Change of basis**: for `N ≥ 1`, a Dirichlet character `χ` modulo `N` and a weight `W`
changing by `χ`, the sequence `n ↦ ∑_{d k = N n} k Ŵ(d, k) - (∑_w W(w)) σ₁(n)` lies in the span of
the coefficient sequences of the Eisenstein family. -/
private lemma phiSeq_sub_mem {W : (Fin 2 → ZMod N) → ℂ} (hW : IsCharWeight χ W) :
    (fun n ↦ phiSeq N (wHat W) n - (∑ w, W w) * sigmaOne n) ∈ eisSpan N χ := by
  have hseq : (fun n ↦ phiSeq N (wHat W) n - (∑ w, W w) * sigmaOne n) =
      ∑ D ∈ N.divisors, ∑ K ∈ N.divisors, (fun n ↦ phiSeq N (wStr W D K) n -
        (if K = N then stratCoef N D N (wStr W D N) 1 1 * ((N / D).totient : ℂ) else 0) *
          sigmaOne n) := by
    funext n
    rw [phiSeq_congr fun x y ↦ (sum_strata (wHat W x y) x y).symm, phiSeq_finsetSum,
      sum_eq_sum_stratCoef W]
    simp only [Finset.sum_apply, phiSeq_finsetSum, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' N.divisors N]
    simp only [Nat.mem_divisors_self N (NeZero.ne N), ↓reduceIte]
  rw [hseq]
  exact Submodule.sum_mem _ fun D hD ↦ Submodule.sum_mem _ fun K hK ↦ stratum_mem hW hD hK

end ChangeBasis

/-! ### The basis theorem -/

section Basis

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private lemma one_mem_strictPeriods_gamma1 :
    (1 : ℝ) ∈ ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma1]
  exact AddSubgroup.mem_zmultiples 1

/-- The `q`-expansion at `i∞`, as a linear map on modular forms of weight two for `Γ₁(N)`. -/
private def qExpansionₗ (N : ℕ) [NeZero N] : ModularForm (Gamma1 N) 2 →ₗ[ℂ] PowerSeries ℂ where
  toFun f := qExpansion 1 f
  map_add' f g := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_gamma1 f g]
  map_smul' c f := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_gamma1 c f,
      RingHom.id_apply]

/-- For `N ≥ 1`, a modular form `H` of weight two for `Γ₁(N)` with nebentypus `χ` whose
`q`-coefficients of positive index vanish is zero. -/
private lemma eq_zero_of_qCoeff_eq_zero {χ : DirichletCharacter ℂ N}
    {H : ModularForm (Gamma1 N) 2} (hH : HasNebentypus χ H)
    (h : ∀ n, n ≠ 0 → ModularFormClass.qCoeff H n = 0) : H = 0 := by
  have hΓ := one_mem_strictPeriods_gamma1 (N := N)
  have hconst : ∀ τ : ℍ, H τ = ModularFormClass.qCoeff H 0 := fun τ ↦ by
    have hs := UpperHalfPlane.hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex H hΓ) H.holo'
      (ModularFormClass.bdd_at_infty H) τ
    refine hs.unique ?_
    convert hasSum_single (f := fun m ↦ PowerSeries.coeff m (qExpansion 1 H) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) 0 (fun m hm ↦ ?_) using 1
    · simp [ModularFormClass.qCoeff_eq]
    · rw [← ModularFormClass.qCoeff_eq, h m hm, zero_smul]
  let γ : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩
  have hz : ((N : ℂ) * Complex.I + 1) ^ 2 ≠ 1 := fun h3 ↦ by
    have h4 : ((N : ℂ) * Complex.I) * ((N : ℂ) * Complex.I + 2) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) Complex.I_ne_zero h5
    · simpa using congrArg Complex.re h5
  have hc0 : ModularFormClass.qCoeff H 0 = 0 := by
    have h10 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = N := rfl
    have h11 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := rfl
    have h2 := hH γ (Gamma0_mem.mpr (by rw [h10]; simp)) UpperHalfPlane.I
    rw [hconst, hconst, h10, h11] at h2
    generalize ModularFormClass.qCoeff (⇑H) 0 = c at h2 ⊢
    simp only [Int.cast_one, map_one, one_mul, Int.cast_natCast, UpperHalfPlane.coe_I] at h2
    have h6 : (((N : ℂ) * Complex.I + 1) ^ 2 - 1) * c = 0 := by
      rw [zpow_two, ← sq] at h2
      linear_combination -h2
    exact (mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr hz)
  refine ModularFormClass.eq_of_forall_qCoeff_eq hΓ fun n ↦ ?_
  rw [show ModularFormClass.qCoeff ⇑(0 : ModularForm (Gamma1 N) 2) n = 0 by
    simp [ModularFormClass.qCoeff_eq, qExpansion_zero]]
  rcases eq_or_ne n 0 with rfl | hn
  · exact hc0
  · exact h n hn

/-- For `N ≥ 1`, an even `χ` and a weight `W` with `W 0 = 0` changing by `χ`, the form
`∑_{w ≠ 0} W(w) ℘_w` lies in the span of the Eisenstein family. -/
private lemma combGamma1_mem {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = 1)
    {W : (Fin 2 → ZMod N) → ℂ} (hW0 : W 0 = 0) (hW : IsCharWeight χ W) :
    combGamma1 χ W hW ∈
      Submodule.span ℂ (Set.range fun T : {T : CharacterTriple N χ // ¬ (T.u = 1 ∧ T.v = 1)} ↦
        eisensteinTwoCharacter T.1) ⊔
      Submodule.span ℂ (Set.range fun t : {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1} ↦
        eisensteinTwoTrivial N t.2.2.1) := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (phiSeq_sub_mem hW)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  have htriv : ∀ t : {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1},
      HasNebentypus χ (eisensteinTwoTrivial N t.2.2.1) := fun ⟨t, _, ht, hχ1⟩ ↦ by
    change HasNebentypus χ (eisensteinTwoTrivial N ht)
    rw [hχ1]
    exact hasNebentypus_eisensteinTwoTrivial N ht
  let G : ModularForm (Gamma1 N) 2 := (2 : ℂ) • ((∑ T ∈ c.support, c T •
    eisensteinTwoCharacter T.1) + ∑ t ∈ d.support, d t • eisensteinTwoTrivial N t.2.2.1)
  have hG : combGamma1 χ W hW - G = 0 := by
    refine eq_zero_of_qCoeff_eq_zero (χ := χ) (Submodule.sub_mem (typeSubmodule N 2 χ)
      (hasNebentypus_combGamma1 χ W hW) (Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _
          (hasNebentypus_eisensteinTwoCharacter T.1))
        (Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (htriv t))))) fun n hn ↦ ?_
    have hn' := congrFun hyz n
    simp only [Finsupp.sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      degen] at hn'
    have hq : ∀ f : ModularForm (Gamma1 N) 2,
        ModularFormClass.qCoeff f n = PowerSeries.coeff n (qExpansionₗ N f) :=
      fun f ↦ ModularFormClass.qCoeff_eq _ _
    rw [hq]
    simp only [G, map_sub, map_smul, map_add, map_sum, smul_eq_mul]
    simp only [← hq, qCoeff_combGamma1 hχ hW0 hW hn, fun T : {T : CharacterTriple N χ //
        ¬ (T.u = 1 ∧ T.v = 1)} ↦ qCoeff_eisensteinTwoCharacter T.1 hχ T.2 hn,
      fun t : {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1} ↦ qCoeff_eisensteinTwoTrivial N t.2.2.1 hn]
    rw [← hn']
    ring
  rw [sub_eq_zero.mp hG]
  exact Submodule.smul_mem _ _ (Submodule.add_mem_sup
    (Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩))
    (Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)))

/-- For `χ = 1` and `t ≠ 0` dividing `N`, the triple `(1, 1, t)` of trivial characters modulo
`1`. -/
private def trivTriple {χ : DirichletCharacter ℂ N} (hχ : χ = 1) {t : ℕ} (ht0 : t ≠ 0)
    (ht : t ∣ N) : CharacterTriple N χ where
  u := 1
  v := 1
  ψ := 1
  φ := 1
  t := t
  isPrimitive_ψ := DirichletCharacter.isPrimitive_one_level_one
  isPrimitive_φ := DirichletCharacter.isPrimitive_one_level_one
  u_dvd := one_dvd N
  v_dvd := one_dvd N
  t_ne_zero := ht0
  mul_mul_dvd := by rwa [mul_one, mul_one]
  changeLevel_mul_changeLevel := by simp only [hχ, map_one, mul_one]

end Basis

end EisensteinSeries

namespace ModularForm

/-- **No nonzero form for a character and a weight of different parities.** For a
Dirichlet character `ε` modulo `N` and a weight `k` with `ε (-1) ≠ (-1) ^ k`, the space
`typeSubmodule N k ε` of modular forms of weight `k` for `Γ₁(N)` with nebentypus `ε` is zero. In
weight two this is the case of every odd `ε` (`ε (-1) = -1`). -/
theorem typeSubmodule_eq_bot_of_ne {N : ℕ} {k : ℤ} {ε : DirichletCharacter ℂ N}
    (hε : ε (-1) ≠ (-1) ^ k) : typeSubmodule N k ε = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hf ↦ HasNebentypus.eq_zero_of_ne hf hε

end ModularForm

namespace EisensteinSeries

open ModularForm

/-- **The weight-two Eisenstein basis: spanning** (Diamond–Shurman, Theorem 4.6.2, in weight
two). Let `N ≥ 1` and let `χ` be a Dirichlet character modulo `N`. The space
`typeSubmodule N 2 χ` of modular forms of weight two for `Γ₁(N)` with nebentypus `χ` is the sum
of its cusp forms, of the span of the forms `eisensteinTwoCharacter T` over the triples `T` of
`CharacterTriple N χ` with `(u, v) ≠ (1, 1)`, and of the span of the forms
`eisensteinTwoTrivial N ht` over the `t ∣ N` with `1 < t`, the latter only when `χ = 1` (for
`χ ≠ 1` the index type `{t // 1 < t ∧ t ∣ N ∧ χ = 1}` is empty). For odd `χ` all these spaces are
zero (`ModularForm.typeSubmodule_eq_bot_of_ne`). -/
theorem typeSubmodule_two_eq_sup (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) :
    typeSubmodule N 2 χ =
      typeSubmodule N 2 χ ⊓ cuspFormSubmodule (Gamma1 N) 2 ⊔
        Submodule.span ℂ (Set.range fun T : {T : CharacterTriple N χ // ¬ (T.u = 1 ∧ T.v = 1)} ↦
          eisensteinTwoCharacter T.1) ⊔
        Submodule.span ℂ (Set.range fun t : {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1} ↦
          eisensteinTwoTrivial N t.2.2.1) := by
  refine le_antisymm (fun F hF ↦ ?_) (sup_le (sup_le inf_le_left ?_) ?_)
  · by_cases hχ : χ (-1) = 1
    · obtain ⟨W, hW0, hW, hcusp⟩ := exists_isCuspForm_sub_combGamma1 χ F hF
      rw [sup_assoc]
      exact Submodule.mem_sup.mpr ⟨_, ⟨Submodule.sub_mem _ hF (hasNebentypus_combGamma1 χ W hW),
        hcusp⟩, _, combGamma1_mem hχ hW0 hW, sub_add_cancel F _⟩
    · rw [HasNebentypus.eq_zero_of_ne hF (by norm_num [hχ])]
      exact Submodule.zero_mem _
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun T ↦
      hasNebentypus_eisensteinTwoCharacter T.1)
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun ⟨t, _, ht, hχ1⟩ ↦ ?_)
    change HasNebentypus χ (eisensteinTwoTrivial N ht)
    rw [hχ1]
    exact hasNebentypus_eisensteinTwoTrivial N ht

/-- **The weight-two Eisenstein basis: independence** (Diamond–Shurman, Theorem 4.6.2, in weight
two). Let `N ≥ 1` and let `χ` be an even Dirichlet character modulo `N` (`χ (-1) = 1`). The forms
`eisensteinTwoCharacter T`, over the triples `T` of `CharacterTriple N χ` with `(u, v) ≠ (1, 1)`,
together with the forms `eisensteinTwoTrivial N ht` over the `t ∣ N` with `1 < t` (only when
`χ = 1`), are linearly independent modulo the cusp forms: their images in the quotient of the
modular forms of weight two for `Γ₁(N)` by `cuspFormSubmodule` are linearly independent. -/
theorem linearIndependent_mkQ_eisensteinTwo (N : ℕ) [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ (-1) = 1) :
    LinearIndependent ℂ fun i : {T : CharacterTriple N χ // ¬ (T.u = 1 ∧ T.v = 1)} ⊕
        {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1} ↦
      (cuspFormSubmodule (Gamma1 N) 2).mkQ (Sum.elim (fun T ↦ eisensteinTwoCharacter T.1)
        (fun t ↦ eisensteinTwoTrivial N t.2.2.1) i) := by
  classical
  set E := Sum.elim (fun T : {T : CharacterTriple N χ // ¬ (T.u = 1 ∧ T.v = 1)} ↦
    eisensteinTwoCharacter T.1) (fun t : {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1} ↦
      eisensteinTwoTrivial N t.2.2.1) with hE
  let ser : CharacterTriple N χ → PowerSeries ℂ := fun T ↦
    PowerSeries.expand T.t T.t_ne_zero (PowerSeries.mk (sigmaChar 1 T.ψ T.φ))
  let φ : {T : CharacterTriple N χ // ¬ (T.u = 1 ∧ T.v = 1)} ⊕
      {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1} → CharacterTriple N χ →₀ ℂ :=
    Sum.elim (fun T ↦ Finsupp.single T.1 1) fun t ↦
      Finsupp.single (trivTriple t.2.2.2 one_ne_zero (one_dvd N)) 1 -
        Finsupp.single (trivTriple t.2.2.2 (zero_lt_one.trans t.2.1).ne' t.2.2.1) (t.1 : ℂ)
  have hσ : sigmaChar 1 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) =
      fun n ↦ ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) := funext fun n ↦ sigmaChar_one_one 1 n
  have hser0 : ∀ T, PowerSeries.coeff 0 (ser T) = 0 := fun T ↦ by
    simp [ser, PowerSeries.coeff_expand]
  have hqE : ∀ i, ∀ n, n ≠ 0 → PowerSeries.coeff n (qExpansion 1 (E i)) =
      PowerSeries.coeff n (Finsupp.linearCombination ℂ ser (φ i)) := by
    rintro (T | t) n hn
    · rw [show E (Sum.inl T) = eisensteinTwoCharacter T.1 from rfl,
        qExpansion_eisensteinTwoCharacter T.1 hχ T.2, map_add, PowerSeries.coeff_C,
        ite_eq_right hn, zero_add]
      simp [φ, ser, Finsupp.linearCombination_single]
    · rw [show E (Sum.inr t) = eisensteinTwoTrivial N t.2.2.1 from rfl,
        qExpansion_eisensteinTwoTrivial N t.2.2.1, map_sub, map_add, PowerSeries.coeff_C,
        ite_eq_right hn, zero_add]
      simp [φ, ser, trivTriple, hσ, Finsupp.linearCombination_single, PowerSeries.coeff_expand]
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hX : (∑ j ∈ s, g j • E j) ∈ cuspFormSubmodule (Gamma1 N) 2 := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul] using hsum
  obtain ⟨h, hh⟩ := hX
  set F := ∑ j ∈ s, g j • φ j with hF
  have hqh : qExpansion 1 h = Finsupp.linearCombination ℂ ser F := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [CuspFormClass.qExpansion_coeff_zero h one_pos one_mem_strictPeriods_gamma1, hF,
        map_sum, map_sum]
      simp [hser0, Finsupp.linearCombination_apply, Finsupp.sum]
    · have hcoe : ⇑h = ⇑(∑ j ∈ s, g j • E j) := by
        rw [← hh]
        rfl
      rw [hcoe, show qExpansion 1 ⇑(∑ j ∈ s, g j • E j) =
        qExpansionₗ N (∑ j ∈ s, g j • E j) from rfl, map_sum, map_sum, hF, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, map_smul, map_smul]
      exact congrArg _ (hqE j n hn)
  have h0 : h = 0 := eq_zero_of_qExpansion_mem_span N χ h (hqh ▸
    Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨F, (Finsupp.linearCombination_apply _ _).symm⟩)
  have hF0 : F = 0 := linearIndependent_iff.mp (linearIndependent_expand_sigmaChar N χ) F
    (by rw [← hqh, h0, FunLike.coe_zero, qExpansion_zero])
  have hTne : ∀ (T : {T : CharacterTriple N χ // ¬ (T.u = 1 ∧ T.v = 1)}) (hχ1 : χ = 1) {t : ℕ}
      (ht0 : t ≠ 0) (ht : t ∣ N), trivTriple hχ1 ht0 ht ≠ T.1 := fun T _ _ _ _ hT ↦
    T.2 ⟨congrArg CharacterTriple.u hT.symm, congrArg CharacterTriple.v hT.symm⟩
  have hval : ∀ T', ∑ j ∈ s, g j * φ j T' = 0 := fun T' ↦ by
    have h := DFunLike.congr_fun hF0 T'
    simpa only [hF, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] using h
  rcases i with T₀ | t₀
  · have h := hval T₀.1
    rw [Finset.sum_eq_single (Sum.inl T₀)] at h
    · simpa [φ] using h
    · rintro (T | t) _ hne
      · rw [show φ (Sum.inl T) = Finsupp.single T.1 1 from rfl, Finsupp.single_eq_of_ne
          (fun h' ↦ hne (congrArg Sum.inl (Subtype.ext h'.symm))), mul_zero]
      · rw [show φ (Sum.inr t) = Finsupp.single (trivTriple t.2.2.2 one_ne_zero (one_dvd N)) 1 -
            Finsupp.single (trivTriple t.2.2.2 (zero_lt_one.trans t.2.1).ne' t.2.2.1)
              (t.1 : ℂ) from rfl, Finsupp.sub_apply,
          Finsupp.single_eq_of_ne (hTne T₀ t.2.2.2 one_ne_zero (one_dvd N)).symm,
          Finsupp.single_eq_of_ne (hTne T₀ t.2.2.2 (zero_lt_one.trans t.2.1).ne' t.2.2.1).symm,
          sub_zero, mul_zero]
    · exact fun h' ↦ absurd hi h'
  · have ht₀ : (t₀.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (zero_lt_one.trans t₀.2.1).ne'
    set B₀ := trivTriple t₀.2.2.2 (zero_lt_one.trans t₀.2.1).ne' t₀.2.2.1 with hB₀
    have hBt : ∀ (t : {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1}) {u : ℕ} (hu0 : u ≠ 0) (hu : u ∣ N),
        u ≠ t₀.1 → B₀ ≠ trivTriple t.2.2.2 hu0 hu := fun _ _ _ _ hne h' ↦
      hne (congrArg CharacterTriple.t h').symm
    have h := hval B₀
    rw [Finset.sum_eq_single (Sum.inr t₀)] at h
    · rw [show φ (Sum.inr t₀) = Finsupp.single (trivTriple t₀.2.2.2 one_ne_zero (one_dvd N)) 1 -
          Finsupp.single B₀ (t₀.1 : ℂ) from rfl, Finsupp.sub_apply,
        Finsupp.single_eq_of_ne (hBt t₀ one_ne_zero (one_dvd N) (ne_of_lt t₀.2.1)),
        Finsupp.single_eq_same, zero_sub, mul_neg, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_right ht₀
    · rintro (T | t) _ hne
      · rw [show φ (Sum.inl T) = Finsupp.single T.1 1 from rfl,
          Finsupp.single_eq_of_ne (hTne T t₀.2.2.2 (zero_lt_one.trans t₀.2.1).ne' t₀.2.2.1),
          mul_zero]
      · have htt : t.1 ≠ t₀.1 := fun h' ↦ hne (congrArg Sum.inr (Subtype.ext h'))
        rw [show φ (Sum.inr t) = Finsupp.single (trivTriple t.2.2.2 one_ne_zero (one_dvd N)) 1 -
            Finsupp.single (trivTriple t.2.2.2 (zero_lt_one.trans t.2.1).ne' t.2.2.1)
              (t.1 : ℂ) from rfl, Finsupp.sub_apply,
          Finsupp.single_eq_of_ne (hBt t one_ne_zero (one_dvd N) (ne_of_lt t₀.2.1)),
          Finsupp.single_eq_of_ne (hBt t (zero_lt_one.trans t.2.1).ne' t.2.2.1 htt), sub_zero,
          mul_zero]
    · exact fun h' ↦ absurd hi h'

end EisensteinSeries
