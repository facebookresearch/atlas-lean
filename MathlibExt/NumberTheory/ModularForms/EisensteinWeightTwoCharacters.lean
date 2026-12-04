/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ZInQKernel/Contrib/EisensteinWt2/Weights.lean`,
`ZInQKernel/Contrib/EisensteinWt2/Combination.lean`,
`ZInQKernel/Contrib/EisensteinWt2/WeightLaws.lean`,
`ZInQKernel/Contrib/EisensteinWt2/Coefficients.lean`,
`ZInQKernel/Contrib/EisensteinWt2/LevelRaise.lean` and
`ZInQKernel/Contrib/EisensteinWt2/Series.lean`
(https://github.com/Deicyde/diophantine-z-q, commit
`a521d8c0c2240de0e9e3195419075dd27c15a534`):
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jack McCarthy

Changes:
* The combinations are built from the merged forms `WLight.weierstrassTorsionMF` and run over the
  nonzero labels, and the coefficient identities are restated for `WLight.weierstrassTorsionCoeff`,
  which is `(2πi)⁻²` times the source's `wpCoeff`; the normalizing constants become `2 u² g(φ⁻¹)`
  and `-2 t` (the source has `-8 π² u² g(φ⁻¹)` and `8 π² t`).
* The transformation laws with a character (the source's `wpComb_smul_of_law` and `scaled_law`)
  are restated with Atlas's `ModularForm.HasNebentypus`, and the level-raising theorem
  `exists_levelRaise` is replaced by the linear map `ModularForm.rescaleGamma1`, built from
  Mathlib's `ModularForm.translate` and `ModularForm.restrict`, with
  `ModularForm.HasNebentypus.rescaleGamma1` and `ModularForm.qCoeff_rescaleGamma1` (the latter from
  `ModularFormClass.qCoeff_comp_heckeDiagMatrix_smul`).
* The existence statements `exists_eisensteinChar` and `exists_eisensteinTriv` become the
  definitions `EisensteinSeries.eisensteinTwoCharacter`, indexed by
  `EisensteinSeries.CharacterTriple`, and `EisensteinSeries.eisensteinTwoTrivial`, with no parity or
  nontriviality hypothesis; the nebentypus is proved for every index, the coefficient formulas
  assume `χ (-1) = 1` and `(u, v) ≠ (1, 1)`, and the trivial family includes `t = 1`.
* The `q`-expansions are also stated as identities of power series with `PowerSeries.expand` and
  `EisensteinSeries.sigmaChar 1`.
* The source's proof that `g(φ⁻¹) ≠ 0` and its primitivity lemma for `φ⁻¹` are replaced by
  Mathlib's `DirichletCharacter.norm_gaussSum_stdAddChar` and `DirichletCharacter.IsPrimitive.inv`.
* Declarations are renamed after Mathlib's conventions, helper lemmas are made private, and the
  proofs are updated to Lean 4.36 and the pinned Mathlib.
-/

module

public import Mathlib.RingTheory.PowerSeries.Expand
public import MathlibExt.NumberTheory.ModularForms.EisensteinWeightTwoIndependence
public import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.WeierstrassPTorsionModularForm
public import MathlibExt.NumberTheory.ModularForms.OldForms
public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.ModularForms.CuspFormRescale
import MathlibExt.NumberTheory.ModularForms.HeckeTypeStable

/-!
# Weight-two Eisenstein series with characters

Let `N ≥ 1` and let `χ` be a Dirichlet character modulo `N`. For a triple `T = (ψ, φ, t)` of
`EisensteinSeries.CharacterTriple N χ` (`ψ` primitive modulo `u`, `φ` primitive modulo `v`,
`t ≠ 0`, `t u v ∣ N`, and `ψ φ` inducing `χ`), this file defines the modular form
`EisensteinSeries.eisensteinTwoCharacter T` of weight two for `Γ₁(N)`, and proves that it has
nebentypus `χ`. When `χ` is even (`χ (-1) = 1`) and `(u, v) ≠ (1, 1)`, its coefficient of `qⁿ`,
`n ≥ 1`, is `σ₁^{ψ,φ}(n / t)` if `t ∣ n` and `0` otherwise, where
`σ₁^{ψ,φ}(m) = ∑_{d ∣ m} ψ(m / d) φ(d) d` is `EisensteinSeries.sigmaChar 1 ψ φ`. Up to a constant
factor, these are the coefficients of positive index of the Eisenstein series `E₂^{ψ,φ}(t τ)` of
Diamond–Shurman, §4.5–4.6.

The two excluded cases carry no information. For odd `χ` every modular form of weight two with
nebentypus `χ` is zero (`ModularForm.HasNebentypus.neg_one_eq`), and for `u = v = 1` the sum
defining the form is empty. For the trivial pair, Diamond–Shurman use `E₂(τ) - t E₂(t τ)`
instead; its analogue here is `EisensteinSeries.eisensteinTwoTrivial N ht` for `t ∣ N`, a modular
form of weight two for `Γ₁(N)` with trivial nebentypus whose coefficient of `qⁿ`, `n ≥ 1`, is
`σ₁(n) - t σ₁(n / t)`, the second term being read as `0` unless `t ∣ n`. Its identification with
Mathlib's `EisensteinSeries.E2` is not proved here, and the constant terms are not computed.

Both forms are finite combinations of the forms `℘_w = WLight.weierstrassTorsionMF` for `Γ(L)`,
`w ∈ (ℤ / L ℤ)²` nonzero, of
`MathlibExt.NumberTheory.ModularForms.FrickeFunctions.WeierstrassPTorsionModularForm`, with
`L = u v` and `L = t` respectively, rescaled by `τ ↦ t τ` in the first case.

## Main definitions

* `ModularForm.ofSlashInvariant`: a modular form for `Γ(N)` that is invariant under a subgroup
  `Γ'` of `SL(2, ℤ)`, as a modular form for `Γ'`.
* `ModularForm.rescaleGamma1`: for `d R ∣ M`, the linear map `f ↦ f ∣[k] diag(d, 1)` from modular
  forms for `Γ₁(R)` to modular forms for `Γ₁(M)`.
* `EisensteinSeries.eisensteinTwoCharacter T`: the form `E₂^{ψ,φ,t}`.
* `EisensteinSeries.eisensteinTwoTrivial N ht`: the form with trivial nebentypus built from the
  `t`-torsion forms `℘_{(0, b)}`.

## Main results

* `ModularForm.HasNebentypus.rescaleGamma1`, `ModularForm.qCoeff_rescaleGamma1`: rescaling raises
  the nebentypus to level `M` and moves the `q`-coefficients from `n / d` to `n`.
* `EisensteinSeries.hasNebentypus_eisensteinTwoCharacter`,
  `EisensteinSeries.qCoeff_eisensteinTwoCharacter`,
  `EisensteinSeries.qExpansion_eisensteinTwoCharacter`.
* `EisensteinSeries.hasNebentypus_eisensteinTwoTrivial`,
  `EisensteinSeries.qCoeff_eisensteinTwoTrivial`,
  `EisensteinSeries.qExpansion_eisensteinTwoTrivial`.

## Construction

The weight `W(w₀, w₁) = ψ(w₀ / v) φ⁻¹(w₁)`, supported on `v ∣ w₀`, satisfies
`W(w γ⁻¹) = (ψ φ)(d) W(w)` for `γ ∈ Γ₀(u v)` with lower right entry `d`, where `w γ⁻¹` is the
action of `γ⁻¹` on the labels (`WLight.labelVecMul`). So `∑_{w ≠ 0} W(w) ℘_w` is a modular form
for `Γ₁(u v)` with nebentypus `ψ φ` (`WLight.weierstrassTorsion_smul`). Its coefficients in
`q_{u v}` follow from `WLight.weierstrassTorsionCoeff`: the sums over `w₁` are Gauss sums `g(φ⁻¹)`
(`gaussSum_mulShift_of_isPrimitive`), the parity `ψ(-1) φ(-1) = 1` matches the terms with
`d ≡ w₀` and `d ≡ -w₀`, and for `(u, v) ≠ (1, 1)` the terms with `d ≡ 0` cancel. Dividing by
`2 u² g(φ⁻¹)`, which is nonzero (`DirichletCharacter.norm_gaussSum_stdAddChar`), and rescaling
gives the coefficients `σ₁^{ψ,φ}(n / t)`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §4.5–4.6, Theorem 4.6.2.
-/

public section

noncomputable section

open Complex CongruenceSubgroup Matrix ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Pointwise Real

namespace ModularForm

/-! ### Modular forms for `Γ(N)` invariant under a larger group -/

section OfSlashInvariant

variable {N : ℕ} [NeZero N] {k : ℤ} {Γ' : Subgroup SL(2, ℤ)}

/-- **A modular form for `Γ(N)` as a modular form for a larger group.** For `N ≥ 1`, a modular
form `f` of weight `k` for `Γ(N)` and a subgroup `Γ'` of `SL(2, ℤ)` such that `f ∣[k] γ = f` for
every `γ ∈ Γ'`: the function `f` as a modular form of weight `k` for `Γ'`. This is the analogue
for modular forms of `CuspForm.ofSlashInvariant`. -/
def ofSlashInvariant (f : ModularForm Γ(N) k) (hf : ∀ γ ∈ Γ', ⇑f ∣[k] γ = ⇑f) :
    ModularForm (Γ' : Subgroup (GL (Fin 2) ℝ)) k where
  toFun := f
  slash_action_eq' γ hγ := by
    obtain ⟨γ', hγ', rfl⟩ := Subgroup.mem_map.mp hγ
    simpa [SpecialLinearGroup.mapGL, ← SL_slash] using hf γ' hγ'
  holo' := f.holo'
  bdd_at_cusps' {c} hc := by
    have hSL : IsCusp c (SpecialLinearGroup.mapGL ℝ).range :=
      hc.mono (Subgroup.map_le_range _ _)
    exact f.bdd_at_cusps' ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
      (Γ(N) : Subgroup (GL (Fin 2) ℝ))).mpr hSL)

/-- The function underlying `ModularForm.ofSlashInvariant f hf` is `f`. -/
@[simp]
theorem coe_ofSlashInvariant (f : ModularForm Γ(N) k) (hf : ∀ γ ∈ Γ', ⇑f ∣[k] γ = ⇑f) :
    ⇑(ofSlashInvariant f hf) = ⇑f := by
  ext τ
  rfl

end OfSlashInvariant

/-! ### Rescaling modular forms for `Γ₁` -/

section Rescale

variable {R M d : ℕ}

/-- A matrix of `Γ₀(N)` has its lower right entry prime to `N`. -/
private lemma isCoprime_of_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    IsCoprime (γ 1 1) (N : ℤ) := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  exact ⟨γ 0 0, -(γ 0 1 * c), by linear_combination hdet + γ 0 1 * hc⟩

/-- For `d * R ∣ M` and `γ ∈ Γ₀(M)`, the matrix `δ ∈ Γ₀(R)` of `CuspForm.exists_cocycle_rescale`
has the diagonal of `γ`, and `diag(d, 1) γ = δ diag(d, 1)` in `GL(2, ℝ)`. -/
private lemma exists_mapGL_eq [NeZero M] (h : d * R ∣ M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) :
    ∃ δ ∈ Gamma0 R, δ 0 0 = γ 0 0 ∧ δ 1 1 = γ 1 1 ∧
      heckeDiagMatrix d * SpecialLinearGroup.mapGL ℝ γ =
        SpecialLinearGroup.mapGL ℝ δ * heckeDiagMatrix d := by
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne M) (dvd_of_mul_right_dvd h)
  obtain ⟨δ, hδ, hmat⟩ := CuspForm.exists_cocycle_rescale h hγ
  have e00 := congrFun (congrFun hmat 0) 0
  have e11 := congrFun (congrFun hmat 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e11
  refine ⟨δ, hδ, ?_, e11.symm, ?_⟩
  · have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd
    exact (mul_left_cancel₀ hd' (e00.trans (mul_comm _ _))).symm
  · refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
    have hR := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A.map (Int.castRingHom ℝ)) hmat
    simp only [Matrix.map_mul] at hR
    have hij := congrFun (congrFun hR i) j
    rw [Units.val_mul, Units.val_mul, val_heckeDiagMatrix hd, SpecialLinearGroup.mapGL_coe_matrix,
      SpecialLinearGroup.mapGL_coe_matrix]
    convert hij using 2 <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp

/-- For `d * R ∣ M`, conjugation by `diag(d, 1)` maps `Γ₁(M)` into `Γ₁(R)`. -/
private lemma Gamma1_le_conj [NeZero M] (h : d * R ∣ M) :
    ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (heckeDiagMatrix d)⁻¹ •
        ((Gamma1 R : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  obtain ⟨δ, hδ, h00, h11, hmul⟩ := exists_mapGL_eq h (Gamma1_in_Gamma0 M hγ)
  obtain ⟨g00, g11, -⟩ := (Gamma1_mem M γ).mp hγ
  have hRM : R ∣ M := dvd_of_mul_left_dvd h
  have cast_one : ∀ x : ℤ, (x : ZMod M) = 1 → (x : ZMod R) = 1 := fun x hx ↦ by
    have := congrArg (ZMod.castHom hRM (ZMod R)) hx
    rwa [map_intCast, map_one] at this
  refine ⟨δ, (Gamma1_mem R δ).mpr ⟨?_, ?_, Gamma0_mem.mp hδ⟩, ?_⟩
  · rw [h00]; exact cast_one _ g00
  · rw [h11]; exact cast_one _ g11
  · change SpecialLinearGroup.mapGL ℝ δ = _
    rw [hmul, mul_inv_cancel_right]

/-- **Rescaling a modular form for `Γ₁`.** For `M ≥ 1` and `d * R ∣ M`, the `ℂ`-linear map sending
a modular form `f` of weight `k` for `Γ₁(R)` to the modular form of weight `k` for `Γ₁(M)` whose
underlying function is `f ∣[k] heckeDiagMatrix d`, the slash of `f` by `diag(d, 1)`. On the upper
half-plane this is `τ ↦ d ^ (k - 1) f (d τ)` (`ModularForm.rescaleGamma1_apply`). This is the
analogue for modular forms for `Γ₁` of `CuspForm.rescaleLin`. -/
def rescaleGamma1 [NeZero M] (h : d * R ∣ M) (k : ℤ) :
    ModularForm (Gamma1 R) k →ₗ[ℂ] ModularForm (Gamma1 M) k where
  toFun f := restrict (Gamma1_le_conj h) (translate f (heckeDiagMatrix d))
  map_add' f g := DFunLike.coe_injective <| by
    simp only [FunLike.coe_add, coe_restrict, coe_translate, SlashAction.add_slash]
  map_smul' c f := DFunLike.coe_injective <| by
    simp only [FunLike.coe_smul, coe_restrict, coe_translate, RingHom.id_apply]
    rw [ModularForm.smul_slash, σ_heckeDiagMatrix]
    simp

/-- The function underlying `ModularForm.rescaleGamma1 h k f` is `f ∣[k] heckeDiagMatrix d`. -/
@[simp]
theorem coe_rescaleGamma1_apply [NeZero M] (h : d * R ∣ M) (k : ℤ)
    (f : ModularForm (Gamma1 R) k) :
    ⇑(rescaleGamma1 h k f) = ⇑f ∣[k] heckeDiagMatrix d := by
  ext τ
  rfl

/-- For `M ≥ 1` and `d * R ∣ M`, the value of `ModularForm.rescaleGamma1 h k f` at `τ` is
`d ^ (k - 1) * f (d τ)`, with `d τ` written `heckeDiagMatrix d • τ`. -/
theorem rescaleGamma1_apply [NeZero M] (h : d * R ∣ M) (k : ℤ) (f : ModularForm (Gamma1 R) k)
    (τ : ℍ) :
    rescaleGamma1 h k f τ = (d : ℂ) ^ (k - 1) * f (heckeDiagMatrix d • τ) := by
  rw [coe_rescaleGamma1_apply]
  exact slash_heckeDiagMatrix_apply k (ne_zero_of_dvd_ne_zero (NeZero.ne M)
    (dvd_of_mul_right_dvd h)) f τ

/-- **Rescaling preserves the nebentypus.** For `M ≥ 1`, `d * R ∣ M`, a Dirichlet character `χ`
modulo `R` and a modular form `f` of weight `k` for `Γ₁(R)` with nebentypus `χ`, the modular form
`ModularForm.rescaleGamma1 h k f` for `Γ₁(M)` has nebentypus `χ` raised to level `M`. -/
theorem HasNebentypus.rescaleGamma1 [NeZero M] (h : d * R ∣ M) {k : ℤ}
    {χ : DirichletCharacter ℂ R} {f : ModularForm (Gamma1 R) k} (hf : HasNebentypus χ f) :
    HasNebentypus (DirichletCharacter.changeLevel (dvd_of_mul_left_dvd h) χ)
      (ModularForm.rescaleGamma1 h k f) := by
  rw [hasNebentypus_iff_slash] at hf ⊢
  intro γ hγ
  obtain ⟨δ, hδ, -, h11, hmul⟩ := exists_mapGL_eq h hγ
  rw [coe_rescaleGamma1_apply, ← SlashAction.slash_mul, hmul, SlashAction.slash_mul, hf δ hδ,
    ModularForm.smul_slash, σ_heckeDiagMatrix, h11, ContinuousAlgEquiv.refl_apply,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' χ _ (isCoprime_of_mem_Gamma0 hγ)]

/-- Scalars come out of the `q`-coefficients of a modular form for `Γ₁(R)`. -/
private lemma qCoeff_smul {k : ℤ} (c : ℂ) (f : ModularForm (Gamma1 R) k) (n : ℕ) :
    ModularFormClass.qCoeff ⇑(c • f) n = c * ModularFormClass.qCoeff ⇑f n := by
  have hΓ : (1 : ℝ) ∈ ((Gamma1 R : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    by rw [strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1
  have han := ModularFormClass.analyticAt_cuspFunction_zero f one_pos hΓ
  rw [ModularFormClass.qCoeff_eq, ModularFormClass.qCoeff_eq, FunLike.coe_smul,
    UpperHalfPlane.qExpansion_smul han c]
  simp [smul_eq_mul]

/-- **The `q`-coefficients of a rescaled form.** For `M ≥ 1`, `d * R ∣ M` and a modular form `f`
of weight `k` for `Γ₁(R)`, the `n`-th `q`-coefficient of `ModularForm.rescaleGamma1 h k f` is
`d ^ (k - 1)` times the `(n / d)`-th `q`-coefficient of `f` if `d ∣ n`, and `0` otherwise. -/
theorem qCoeff_rescaleGamma1 [NeZero M] (h : d * R ∣ M) (k : ℤ) (f : ModularForm (Gamma1 R) k)
    (n : ℕ) :
    ModularFormClass.qCoeff (rescaleGamma1 h k f) n =
      if d ∣ n then (d : ℂ) ^ (k - 1) * ModularFormClass.qCoeff f (n / d) else 0 := by
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne M) (dvd_of_mul_right_dvd h)
  have hΓ : (1 : ℝ) ∈ ((Gamma1 R : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    by rw [strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1
  have hfun : ⇑(rescaleGamma1 h k f) =
      fun τ ↦ (⇑(((d : ℂ) ^ (k - 1)) • f)) (heckeDiagMatrix d • τ) := by
    funext τ
    rw [rescaleGamma1_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hfun, ModularFormClass.qCoeff_comp_heckeDiagMatrix_smul (((d : ℂ) ^ (k - 1)) • f) hΓ hd n]
  split_ifs
  · rw [qCoeff_smul]
  · rfl

end Rescale

end ModularForm

/-! ### The weights and their transformation laws -/

namespace EisensteinSeries

open WLight

section Weights

/-- For `x : ZMod (u * v)`, the class modulo `u` of `x.val / v`. -/
private def divV (u v : ℕ) (x : ZMod (u * v)) : ZMod u := ((x.val / v : ℕ) : ZMod u)

/-- The reduction `ZMod (u * v) → ZMod v`. -/
private abbrev redV (u v : ℕ) : ZMod (u * v) →+* ZMod v :=
  ZMod.castHom (dvd_mul_left v u) (ZMod v)

/-- The weight of the character combination: `w ↦ ψ(w₀ / v) φ⁻¹(w₁)` if `v ∣ w₀`, and `0`
otherwise. -/
private def charWeight {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (w : Fin 2 → ZMod (u * v)) : ℂ :=
  if redV u v (w 0) = 0 then ψ (divV u v (w 0)) * φ⁻¹ (redV u v (w 1)) else 0

/-- The weight of the trivial combination: the indicator of `{w₀ = 0, w₁ ≠ 0}`. -/
private def trivWeight (t : ℕ) (w : Fin 2 → ZMod t) : ℂ := if w 0 = 0 ∧ w 1 ≠ 0 then 1 else 0

private lemma labelVecMul_inv_zero (N : ℕ) (w : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    labelVecMul N w γ⁻¹ 0 = w 0 * ((γ 1 1 : ℤ) : ZMod N) - w 1 * ((γ 1 0 : ℤ) : ZMod N) := by
  rw [labelVecMul_apply]
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, sub_eq_add_neg]

private lemma labelVecMul_inv_one (N : ℕ) (w : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    labelVecMul N w γ⁻¹ 1 = -(w 0 * ((γ 0 1 : ℤ) : ZMod N)) + w 1 * ((γ 0 0 : ℤ) : ZMod N) := by
  rw [labelVecMul_apply]
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- For `γ ∈ Γ₀(N)`, `a d ≡ 1 (mod N)`. -/
private lemma mul_cast_eq_one_of_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ((γ 0 0 : ℤ) : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) = 1 := by
  have h := congrArg (Int.cast : ℤ → ZMod N) γ.det_coe
  rw [Matrix.det_fin_two] at h
  push_cast at h
  rwa [Gamma0_mem.mp hγ, mul_zero, sub_zero] at h

private lemma redV_eq_zero_iff {u v : ℕ} [NeZero u] [NeZero v] (x : ZMod (u * v)) :
    redV u v x = 0 ↔ v ∣ x.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

private lemma divV_mul {u v : ℕ} [NeZero u] [NeZero v] (x y : ZMod (u * v))
    (hx : redV u v x = 0) :
    divV u v (x * y) = divV u v x * ZMod.castHom (dvd_mul_right u v) (ZMod u) y := by
  obtain ⟨a, ha⟩ := (redV_eq_zero_iff x).mp hx
  have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  have hxy : (x * y).val = v * ((a * y.val) % u) := by
    rw [ZMod.val_mul, ha, mul_assoc]
    generalize y.val = Y
    rw [mul_comm u v, Nat.mul_mod_mul_left]
  rw [divV, divV, hxy, ha, Nat.mul_div_cancel_left _ hv, Nat.mul_div_cancel_left _ hv,
    ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_mod]
  push_cast
  ring

/-- **The character weight changes by `ψ φ` under `Γ₀(u v)`.** -/
private lemma charWeight_law {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (u * v))
    (w : Fin 2 → ZMod (u * v)) :
    charWeight ψ φ (labelVecMul (u * v) w γ⁻¹) =
      (DirichletCharacter.changeLevel (dvd_mul_right u v) ψ *
        DirichletCharacter.changeLevel (dvd_mul_left v u) φ) ((γ 1 1 : ℤ) : ZMod (u * v)) *
        charWeight ψ φ w := by
  have hc : ((γ 1 0 : ℤ) : ZMod (u * v)) = 0 := Gamma0_mem.mp hγ
  have had := mul_cast_eq_one_of_mem_Gamma0 hγ
  have hadV : redV u v ((γ 0 0 : ℤ) : ZMod (u * v)) * redV u v ((γ 1 1 : ℤ) : ZMod (u * v)) =
      1 := by
    rw [← map_mul, had, map_one]
  have hdV : IsUnit (redV u v ((γ 1 1 : ℤ) : ZMod (u * v))) :=
    isUnit_iff_exists_inv'.mpr ⟨_, hadV⟩
  have hcop := ModularForm.isCoprime_of_mem_Gamma0 hγ
  rw [charWeight, charWeight, labelVecMul_inv_zero, labelVecMul_inv_one, hc, mul_zero, sub_zero,
    MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ (by exact_mod_cast hcop),
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ (by exact_mod_cast hcop)]
  have hiff : redV u v (w 0 * ((γ 1 1 : ℤ) : ZMod (u * v))) = 0 ↔ redV u v (w 0) = 0 := by
    rw [map_mul]
    exact hdV.mul_left_eq_zero
  split_ifs with h1 h2 h2
  · rw [divV_mul _ _ h2]
    have hred1 : redV u v (-(w 0 * ((γ 0 1 : ℤ) : ZMod (u * v))) +
        w 1 * ((γ 0 0 : ℤ) : ZMod (u * v))) =
        redV u v (w 1) * redV u v ((γ 0 0 : ℤ) : ZMod (u * v)) := by
      rw [map_add, map_neg, map_mul, map_mul, h2, zero_mul, neg_zero, zero_add]
    have hφ : φ⁻¹ (redV u v ((γ 0 0 : ℤ) : ZMod (u * v))) =
        φ (redV u v ((γ 1 1 : ℤ) : ZMod (u * v))) := by
      rw [MulChar.inv_apply_eq_inv', inv_eq_of_mul_eq_one_right (by rw [← map_mul, hadV,
        map_one])]
    rw [hred1, map_mul, map_mul, hφ, map_intCast (ZMod.castHom (dvd_mul_right u v) (ZMod u)),
      map_intCast (redV u v)]
    ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rw [mul_zero]

/-- **The trivial weight is invariant under `Γ₀(t)`.** -/
private lemma trivWeight_law {t : ℕ} [NeZero t] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 t)
    (w : Fin 2 → ZMod t) :
    trivWeight t (labelVecMul t w γ⁻¹) =
      (1 : DirichletCharacter ℂ t) ((γ 1 1 : ℤ) : ZMod t) * trivWeight t w := by
  have hc : ((γ 1 0 : ℤ) : ZMod t) = 0 := Gamma0_mem.mp hγ
  have had := mul_cast_eq_one_of_mem_Gamma0 hγ
  have haU : IsUnit ((γ 0 0 : ℤ) : ZMod t) := isUnit_iff_exists_inv.mpr ⟨_, had⟩
  have hdU : IsUnit ((γ 1 1 : ℤ) : ZMod t) := isUnit_iff_exists_inv'.mpr ⟨_, had⟩
  rw [MulChar.one_apply hdU, one_mul, trivWeight, trivWeight, labelVecMul_inv_zero,
    labelVecMul_inv_one, hc, mul_zero, sub_zero]
  by_cases h0 : w 0 = 0
  · rw [h0, zero_mul, zero_mul, neg_zero, zero_add]
    have hiff : (w 1 * ((γ 0 0 : ℤ) : ZMod t) ≠ 0) ↔ (w 1 ≠ 0) :=
      ⟨fun h h1 ↦ h (by rw [h1, zero_mul]), fun h h1 ↦ h (haU.mul_left_eq_zero.mp h1)⟩
    simp only [true_and, hiff]
  · have h0' : w 0 * ((γ 1 1 : ℤ) : ZMod t) ≠ 0 := fun h ↦ h0 (hdU.mul_left_eq_zero.mp h)
    simp only [h0, h0', false_and]

end Weights

/-! ### Combinations of the forms `℘_w` -/

section Combination

variable {N : ℕ} [NeZero N]

/-- The combination `∑_{w ≠ 0} W(w) ℘_w` as a modular form for `Γ(N)`. -/
private def combMF (N : ℕ) [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) : ModularForm Γ(N) 2 :=
  ∑ w : {w : Fin 2 → ZMod N // w ≠ 0}, W w • weierstrassTorsionMF N w.2

private lemma combMF_apply (W : (Fin 2 → ZMod N) → ℂ) (τ : ℍ) :
    combMF N W τ = ∑ w : {w : Fin 2 → ZMod N // w ≠ 0}, W w * weierstrassTorsion N w τ := by
  let ev : ModularForm Γ(N) 2 →+ ℂ :=
    { toFun := fun f ↦ f τ
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change ev (combMF N W) = _
  rw [combMF, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  change (W w • weierstrassTorsionMF N w.2) τ = _
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coe_weierstrassTorsionMF]

/-- **The transformation of a combination under `SL(2, ℤ)`.** -/
private lemma combMF_smul (W : (Fin 2 → ZMod N) → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    combMF N W (γ • τ) = (((γ 1 0 : ℤ) : ℂ) * τ + ((γ 1 1 : ℤ) : ℂ)) ^ 2 *
      combMF N (fun w ↦ W (labelVecMul N w γ⁻¹)) τ := by
  rw [combMF_apply, combMF_apply, Finset.mul_sum]
  simp_rw [weierstrassTorsion_smul]
  refine Fintype.sum_bijective (fun w ↦ ⟨labelVecMul N w γ, labelVecMul_ne_zero w.2 γ⟩)
    ((Function.bijective_iff_has_inverse).mpr
      ⟨fun w ↦ ⟨labelVecMul N w γ⁻¹, labelVecMul_ne_zero w.2 γ⁻¹⟩,
        fun w ↦ Subtype.ext (by simp [← labelVecMul_mul]),
        fun w ↦ Subtype.ext (by simp [← labelVecMul_mul])⟩) _ _ fun w ↦ ?_
  simp only [← labelVecMul_mul, mul_inv_cancel, labelVecMul_one]
  ring

/-- A weight that changes by `χ₀` under `Γ₀(N)` gives the nebentypus law of `χ₀`. -/
private lemma combMF_smul_of_law (W : (Fin 2 → ZMod N) → ℂ) (χ₀ : DirichletCharacter ℂ N)
    (hW : ∀ γ ∈ Gamma0 N, ∀ w, W (labelVecMul N w γ⁻¹) = χ₀ ((γ 1 1 : ℤ) : ZMod N) * W w)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    combMF N W (γ • τ) = χ₀ ((γ 1 1 : ℤ) : ZMod N) *
      ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (2 : ℤ) * combMF N W τ) := by
  rw [combMF_smul, combMF_apply, combMF_apply, zpow_two, ← sq]
  simp only [hW γ hγ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- A weight that changes by `χ₀` under `Γ₀(N)` gives a modular form for `Γ₁(N)`. -/
private def combGamma1 (W : (Fin 2 → ZMod N) → ℂ) (χ₀ : DirichletCharacter ℂ N)
    (hW : ∀ γ ∈ Gamma0 N, ∀ w, W (labelVecMul N w γ⁻¹) = χ₀ ((γ 1 1 : ℤ) : ZMod N) * W w) :
    ModularForm (Gamma1 N) 2 :=
  ModularForm.ofSlashInvariant (combMF N W) fun γ hγ ↦ by
    funext τ
    obtain ⟨-, h11, -⟩ := (Gamma1_mem N γ).mp hγ
    have hD := UpperHalfPlane.denom_ne_zero
      (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ
    rw [ModularGroup.denom_apply] at hD
    rw [SL_slash_apply, combMF_smul_of_law W χ₀ hW (Gamma1_in_Gamma0 N hγ), h11, map_one,
      one_mul, ModularGroup.denom_apply, _root_.zpow_neg, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ hD), one_mul]

private lemma coe_combGamma1 (W : (Fin 2 → ZMod N) → ℂ) (χ₀ : DirichletCharacter ℂ N)
    (hW : ∀ γ ∈ Gamma0 N, ∀ w, W (labelVecMul N w γ⁻¹) = χ₀ ((γ 1 1 : ℤ) : ZMod N) * W w) :
    ⇑(combGamma1 W χ₀ hW) = ⇑(combMF N W) :=
  ModularForm.coe_ofSlashInvariant _ _

private lemma hasNebentypus_combGamma1 (W : (Fin 2 → ZMod N) → ℂ) (χ₀ : DirichletCharacter ℂ N)
    (hW : ∀ γ ∈ Gamma0 N, ∀ w, W (labelVecMul N w γ⁻¹) = χ₀ ((γ 1 1 : ℤ) : ZMod N) * W w) :
    ModularForm.HasNebentypus χ₀ (combGamma1 W χ₀ hW) := by
  intro γ hγ τ
  rw [coe_combGamma1]
  exact combMF_smul_of_law W χ₀ hW hγ τ

end Combination

/-! ### Weighted sums of the coefficients -/

section Coefficients

/-- `exp(2πi x j / N)`. -/
private def expVal (N x : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * (j : ℂ)) / (N : ℂ))

/-- The bijection `ZMod v × ZMod u → ZMod (u * v)`, `(x, c) ↦ x.val + v * c.val`. -/
private def splitMap (u v : ℕ) (p : ZMod v × ZMod u) : ZMod (u * v) :=
  ((p.1.val + v * p.2.val : ℕ) : ZMod (u * v))

private lemma splitMap_lt {u v : ℕ} [NeZero u] [NeZero v] (p : ZMod v × ZMod u) :
    p.1.val + v * p.2.val < u * v := by
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  calc p.1.val + v * p.2.val < v + v * p.2.val := by omega
    _ = v * (p.2.val + 1) := by ring
    _ ≤ v * u := Nat.mul_le_mul_left _ h2
    _ = u * v := mul_comm _ _

private lemma val_splitMap {u v : ℕ} [NeZero u] [NeZero v] (p : ZMod v × ZMod u) :
    (splitMap u v p).val = p.1.val + v * p.2.val := by
  rw [splitMap, ZMod.val_natCast, Nat.mod_eq_of_lt (splitMap_lt p)]

private lemma splitMap_bijective (u v : ℕ) [NeZero u] [NeZero v] :
    Function.Bijective (splitMap u v) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q hpq ↦ ?_, ?_⟩
  · have h := congrArg ZMod.val hpq
    rw [val_splitMap, val_splitMap] at h
    have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
    have h1 : p.1.val = q.1.val := by
      have := congrArg (· % v) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
    have h2 : p.2.val = q.2.val := by
      rw [h1] at h
      exact Nat.eq_of_mul_eq_mul_left hv (Nat.add_left_cancel h)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · simp [ZMod.card, mul_comm]

private lemma sum_splitMap {u v : ℕ} [NeZero u] [NeZero v] (f : ZMod (u * v) → ℂ) :
    ∑ b, f b = ∑ x : ZMod v, ∑ c : ZMod u, f (splitMap u v (x, c)) := by
  rw [← (splitMap_bijective u v).sum_comp, Fintype.sum_prod_type]

private lemma redV_splitMap {u v : ℕ} [NeZero u] [NeZero v] (x : ZMod v) (c : ZMod u) :
    redV u v (splitMap u v (x, c)) = x := by
  rw [splitMap, redV, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, ZMod.natCast_zmod_val]

private lemma divV_splitMap_zero {u v : ℕ} [NeZero u] [NeZero v] (c : ZMod u) :
    divV u v (splitMap u v (0, c)) = c := by
  rw [divV, val_splitMap, ZMod.val_zero, zero_add,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne v)), ZMod.natCast_zmod_val]

private lemma divV_intCast_mul {u v : ℕ} [NeZero u] [NeZero v] (n : ℤ) :
    divV u v ((((v : ℤ) * n : ℤ)) : ZMod (u * v)) = (n : ZMod u) := by
  have hv : (0 : ℤ) < v := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v)
  have h1 : (((((v : ℤ) * n : ℤ) : ZMod (u * v)).val : ℕ) : ℤ) = v * (n % u) := by
    rw [ZMod.val_intCast, Nat.cast_mul, mul_comm (u : ℤ) (v : ℤ)]
    exact Int.mul_emod_mul_of_pos _ _ hv
  have h2 : ((((((v : ℤ) * n : ℤ) : ZMod (u * v)).val / v : ℕ)) : ℤ) = n % u := by
    rw [Int.natCast_div, h1]
    exact Int.mul_ediv_cancel_left _ hv.ne'
  unfold divV
  rw [← ZMod.intCast_mod n u, ← h2, Int.cast_natCast]

private lemma sum_expVal {M : ℕ} [NeZero M] (j : ℤ) :
    ∑ c : ZMod M, expVal M c.val j = if (M : ℤ) ∣ j then (M : ℂ) else 0 := by
  have h : ∀ c : ZMod M, expVal M c.val j = ZMod.stdAddChar (c * (j : ZMod M)) := by
    intro c
    rw [show c * (j : ZMod M) = (((c.val : ℤ) * j : ℤ) : ZMod M) by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val], ZMod.stdAddChar_coe, expVal]
    simp only [Int.cast_mul, Int.cast_natCast]
  simp_rw [h]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  by_cases hj : (M : ℤ) ∣ j
  · rw [ite_eq_left ((ZMod.intCast_zmod_eq_zero_iff_dvd j M).mpr hj), ite_eq_left hj]
  · rw [ite_eq_right (fun h ↦ hj ((ZMod.intCast_zmod_eq_zero_iff_dvd j M).mp h)), ite_eq_right hj,
      Nat.cast_zero]

private lemma sum_redV_mul_expVal {u v : ℕ} [NeZero u] [NeZero v] (φ : DirichletCharacter ℂ v)
    (hφ : φ.IsPrimitive) (j : ℤ) :
    ∑ b : ZMod (u * v), φ⁻¹ (redV u v b) * expVal (u * v) b.val j =
      if (u : ℤ) ∣ j then
        (u : ℂ) * φ ((j / u : ℤ) : ZMod v) * gaussSum φ⁻¹ (ZMod.stdAddChar (N := v))
      else 0 := by
  have hu : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne u)
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  rw [sum_splitMap]
  have hsplit : ∀ (x : ZMod v) (c : ZMod u),
      φ⁻¹ (redV u v (splitMap u v (x, c))) * expVal (u * v) (splitMap u v (x, c)).val j =
        (φ⁻¹ x * expVal (u * v) x.val j) * expVal u c.val j := by
    intro x c
    rw [redV_splitMap, val_splitMap]
    have : expVal (u * v) (x.val + v * c.val) j = expVal (u * v) x.val j * expVal u c.val j := by
      rw [expVal, expVal, expVal, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
    rw [this]
    ring
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, sum_expVal]
  split_ifs with hj
  · obtain ⟨l, rfl⟩ := hj
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne u : (u : ℤ) ≠ 0)]
    have hx : ∀ x : ZMod v, φ⁻¹ x * expVal (u * v) x.val ((u : ℤ) * l) =
        φ⁻¹ x * ((ZMod.stdAddChar (N := v)).mulShift (l : ZMod v)) x := by
      intro x
      rw [AddChar.mulShift_apply, show (l : ZMod v) * x = ((l * x.val : ℤ) : ZMod v) by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val], ZMod.stdAddChar_coe, expVal]
      congr 2
      push_cast
      field_simp
    simp_rw [hx]
    have hg : ∑ x : ZMod v, φ⁻¹ x * ((ZMod.stdAddChar (N := v)).mulShift (l : ZMod v)) x =
        gaussSum φ⁻¹ ((ZMod.stdAddChar (N := v)).mulShift (l : ZMod v)) := rfl
    rw [hg, gaussSum_mulShift_of_isPrimitive _ hφ.inv, inv_inv]
    ring
  · rw [mul_zero]

/-- The coefficient `weierstrassTorsionCoeff N w r`, `r ≠ 0`, in terms of `expVal`. -/
private lemma coeff_eq_expVal (N : ℕ) [NeZero N] (w : Fin 2 → ZMod N) {r : ℕ} (hr : r ≠ 0) :
    weierstrassTorsionCoeff N w r = ∑ d ∈ r.divisors, ((r / d : ℕ) : ℂ) *
      ((if ((d : ℤ) : ZMod N) = w 0 then expVal N (w 1).val ((r / d : ℕ) : ℤ) else 0) +
       (if ((-(d : ℤ) : ℤ) : ZMod N) = w 0 then expVal N (w 1).val (-((r / d : ℕ) : ℤ))
        else 0) -
       (if (N : ℤ) ∣ (d : ℤ) then 2 else 0)) := by
  rw [weierstrassTorsionCoeff, ite_eq_right hr]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have he1 : cexp (2 * π * I / N) ^ ((w 1).val * (r / d)) =
      expVal N (w 1).val ((r / d : ℕ) : ℤ) := by
    rw [expVal, ← Complex.exp_nat_mul]
    congr 1
    rw [Int.cast_natCast, Nat.cast_mul]
    ring
  have he2 : (cexp (2 * π * I / N))⁻¹ ^ ((w 1).val * (r / d)) =
      expVal N (w 1).val (-((r / d : ℕ) : ℤ)) := by
    rw [expVal, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
    ring
  have hc1 : ((d : ℤ) : ZMod N) = (d : ZMod N) := Int.cast_natCast d
  have hc2 : ((((-(d : ℤ)) : ℤ) : ZMod N) = w 0) ↔ ((d : ZMod N) = -w 0) := by
    rw [Int.cast_neg, Int.cast_natCast, neg_eq_iff_eq_neg]
  have hc3 : ((N : ℤ) ∣ (d : ℤ)) ↔ ((d : ZMod N) = 0) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast]
  simp only [he1, he2, hc1, hc2, hc3]

private lemma sum_fin_two_fun {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℂ) :
    ∑ w, f w = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply]

private lemma charWeight_vec {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (a b : ZMod (u * v)) :
    charWeight ψ φ ![a, b] = if redV u v a = 0 then ψ (divV u v a) * φ⁻¹ (redV u v b) else 0 :=
  rfl

private lemma sum_weight_pick {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (s : ZMod N)
    (j : ℤ) :
    ∑ w, W w * (if s = w 0 then expVal N (w 1).val j else 0) =
      ∑ b, W ![s, b] * expVal N b.val j := by
  rw [sum_fin_two_fun, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [Finset.sum_eq_single s]
  · change W ![s, b] * (if s = s then expVal N b.val j else 0) = W ![s, b] * expVal N b.val j
    rw [ite_eq_left rfl]
  · intro a _ ha
    change W ![a, b] * (if s = a then expVal N b.val j else 0) = 0
    rw [ite_eq_right (Ne.symm ha), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

private lemma sum_mul_coeff (N : ℕ) [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) {r : ℕ}
    (hr : r ≠ 0) :
    ∑ w, W w * weierstrassTorsionCoeff N w r =
      ∑ d ∈ r.divisors, ((r / d : ℕ) : ℂ) *
        ((∑ b, W ![((d : ℤ) : ZMod N), b] * expVal N b.val ((r / d : ℕ) : ℤ)) +
          (∑ b, W ![((-(d : ℤ) : ℤ) : ZMod N), b] * expVal N b.val (-((r / d : ℕ) : ℤ))) -
          (if (N : ℤ) ∣ (d : ℤ) then 2 else 0) * ∑ w, W w) := by
  simp_rw [coeff_eq_expVal N (hr := hr), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ ↦ ?_)
  rw [← sum_weight_pick W ((d : ℤ) : ZMod N), ← sum_weight_pick W ((-(d : ℤ) : ℤ) : ZMod N),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  ring

private lemma charWeight_slice {u v : ℕ} [NeZero u] [NeZero v]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (hφ : φ.IsPrimitive) (z j : ℤ) :
    ∑ b : ZMod (u * v), charWeight ψ φ ![(z : ZMod (u * v)), b] * expVal (u * v) b.val j =
      if (v : ℤ) ∣ z then ψ ((z / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ j then
          (u : ℂ) * φ ((j / u : ℤ) : ZMod v) * gaussSum φ⁻¹ (ZMod.stdAddChar (N := v))
        else 0)
      else 0 := by
  have hred : redV u v (z : ZMod (u * v)) = (z : ZMod v) := map_intCast _ _
  by_cases hz : (v : ℤ) ∣ z
  · have h0 : redV u v (z : ZMod (u * v)) = 0 := by
      rw [hred]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd z v).mpr hz
    rw [ite_eq_left hz, ← sum_redV_mul_expVal φ hφ j, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ ↦ ?_)
    obtain ⟨n, rfl⟩ := hz
    rw [charWeight_vec, ite_eq_left h0, divV_intCast_mul,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne v : (v : ℤ) ≠ 0)]
    ring
  · have h0 : redV u v (z : ZMod (u * v)) ≠ 0 := by
      rw [hred]; exact fun h ↦ hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z v).mp h)
    rw [ite_eq_right hz]
    refine Finset.sum_eq_zero (fun b _ ↦ ?_)
    rw [charWeight_vec, ite_eq_right h0, zero_mul]

private lemma charSlice_neg {u v : ℕ} [NeZero u] [NeZero v]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (hpar : ψ (-1) * φ (-1) = 1)
    (G : ℂ) (z j : ℤ) :
    (if (v : ℤ) ∣ -z then ψ ((-z / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ -j then (u : ℂ) * φ ((-j / u : ℤ) : ZMod v) * G else 0) else 0) =
      (if (v : ℤ) ∣ z then ψ ((z / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ j then (u : ℂ) * φ ((j / u : ℤ) : ZMod v) * G else 0) else 0) := by
  have hu : (u : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne u
  have hv : (v : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne v
  by_cases hz : (v : ℤ) ∣ z
  · rw [ite_eq_left (dvd_neg.mpr hz), ite_eq_left hz]
    by_cases hj : (u : ℤ) ∣ j
    · rw [ite_eq_left (dvd_neg.mpr hj), ite_eq_left hj]
      obtain ⟨m, rfl⟩ := hz
      obtain ⟨l, rfl⟩ := hj
      rw [show -((v : ℤ) * m) = (v : ℤ) * (-m) by ring,
        show -((u : ℤ) * l) = (u : ℤ) * (-l) by ring,
        Int.mul_ediv_cancel_left _ hv, Int.mul_ediv_cancel_left _ hu,
        Int.mul_ediv_cancel_left _ hv, Int.mul_ediv_cancel_left _ hu, Int.cast_neg, Int.cast_neg,
        neg_eq_neg_one_mul (m : ZMod u), neg_eq_neg_one_mul (l : ZMod v), map_mul, map_mul]
      linear_combination (ψ (m : ZMod u) * (u : ℂ) * φ (l : ZMod v) * G) * hpar
    · rw [ite_eq_right (fun h ↦ hj (dvd_neg.mp h)), ite_eq_right hj, mul_zero, mul_zero]
  · rw [ite_eq_right (fun h ↦ hz (dvd_neg.mp h)), ite_eq_right hz]

private lemma charSlice_natCast {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (G : ℂ) (d k : ℕ) :
    (k : ℂ) * ((if (v : ℤ) ∣ (d : ℤ) then ψ (((d : ℤ) / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ (k : ℤ) then (u : ℂ) * φ (((k : ℤ) / u : ℤ) : ZMod v) * G else 0) else 0) +
      (if (v : ℤ) ∣ (d : ℤ) then ψ (((d : ℤ) / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ (k : ℤ) then (u : ℂ) * φ (((k : ℤ) / u : ℤ) : ZMod v) * G else 0) else 0)) =
      2 * (if v ∣ d ∧ u ∣ k then
        ((u * (k / u) : ℕ) : ℂ) * ψ ((d / v : ℕ) : ZMod u) * (u : ℂ) * φ ((k / u : ℕ) : ZMod v) * G
      else 0) := by
  by_cases hd : v ∣ d
  · by_cases hk : u ∣ k
    · rw [ite_eq_left (Int.natCast_dvd_natCast.mpr hd),
        ite_eq_left (Int.natCast_dvd_natCast.mpr hk),
        ite_eq_left ⟨hd, hk⟩, ← Int.natCast_div, ← Int.natCast_div, Int.cast_natCast,
        Int.cast_natCast, Nat.mul_div_cancel' hk]
      ring
    · rw [ite_eq_right (fun h ↦ hk (Int.natCast_dvd_natCast.mp h)),
        ite_eq_left (Int.natCast_dvd_natCast.mpr hd), ite_eq_right (fun h ↦ hk h.2)]
      ring
  · rw [ite_eq_right (fun h ↦ hd (Int.natCast_dvd_natCast.mp h)), ite_eq_right (fun h ↦ hd h.1)]
    ring

private lemma sum_charWeight_eq_zero {u v : ℕ} [NeZero u] [NeZero v]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (hnt : ¬ (u = 1 ∧ v = 1)) :
    ∑ w : Fin 2 → ZMod (u * v), charWeight ψ φ w = 0 := by
  have hb : ∑ b : ZMod (u * v), φ⁻¹ (redV u v b) = (u : ℂ) * ∑ x : ZMod v, φ⁻¹ x := by
    rw [sum_splitMap, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    simp only [redV_splitMap, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have ha : ∑ a : ZMod (u * v), (if redV u v a = 0 then ψ (divV u v a) else 0) =
      ∑ c : ZMod u, ψ c := by
    rw [sum_splitMap, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    simp only [redV_splitMap]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), divV_splitMap_zero]
  have hsplit : ∑ w : Fin 2 → ZMod (u * v), charWeight ψ φ w =
      (∑ c : ZMod u, ψ c) * ((u : ℂ) * ∑ x : ZMod v, φ⁻¹ x) := by
    rw [sum_fin_two_fun, ← ha, ← hb, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    simp only [charWeight_vec]
    by_cases h : redV u v a = 0
    · simp only [ite_eq_left h, Finset.mul_sum]
    · simp only [ite_eq_right h, Finset.sum_const_zero, zero_mul]
  rw [hsplit]
  by_cases hφ1 : φ = 1
  · have hv1 : v = 1 := by
      have := DirichletCharacter.eq_one_iff_conductor_eq_one.mp hφ1
      rwa [(DirichletCharacter.isPrimitive_def φ).mp hφ] at this
    have hψ1 : ψ ≠ 1 := by
      intro h
      have := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h
      rw [(DirichletCharacter.isPrimitive_def ψ).mp hψ] at this
      exact hnt ⟨this, hv1⟩
    rw [MulChar.sum_eq_zero_of_ne_one hψ1, zero_mul]
  · have hinv : φ⁻¹ ≠ 1 := fun h ↦ hφ1 (inv_eq_one.mp h)
    rw [MulChar.sum_eq_zero_of_ne_one hinv, mul_zero, mul_zero]

private lemma trivWeight_slice {t : ℕ} [NeZero t] (z j : ℤ) :
    ∑ b : ZMod t, trivWeight t ![(z : ZMod t), b] * expVal t b.val j =
      if (t : ℤ) ∣ z then (if (t : ℤ) ∣ j then (t : ℂ) else 0) - 1 else 0 := by
  by_cases hz : (t : ℤ) ∣ z
  · have h0 : (z : ZMod t) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z t).mpr hz
    have hE0 : expVal t (0 : ZMod t).val j = 1 := by simp [expVal]
    rw [ite_eq_left hz]
    calc ∑ b : ZMod t, trivWeight t ![(z : ZMod t), b] * expVal t b.val j
        = ∑ b : ZMod t, (expVal t b.val j - if b = 0 then expVal t b.val j else 0) := by
          refine Finset.sum_congr rfl (fun b _ ↦ ?_)
          by_cases hb : b = 0
          · simp [trivWeight, hb, h0]
          · simp [trivWeight, hb, h0]
      _ = (if (t : ℤ) ∣ j then (t : ℂ) else 0) - 1 := by
          rw [Finset.sum_sub_distrib, sum_expVal, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), hE0]
  · have h0 : (z : ZMod t) ≠ 0 := fun h ↦ hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z t).mp h)
    rw [ite_eq_right hz]
    refine Finset.sum_eq_zero (fun b _ ↦ ?_)
    simp [trivWeight, h0]

private lemma sum_trivWeight {t : ℕ} [NeZero t] :
    ∑ w : Fin 2 → ZMod t, trivWeight t w = (t : ℂ) - 1 := by
  rw [sum_fin_two_fun, Finset.sum_eq_single (0 : ZMod t)]
  · have h : ∀ b : ZMod t, trivWeight t ![0, b] = 1 - if b = 0 then 1 else 0 := by
      intro b
      by_cases hb : b = 0 <;> simp [trivWeight, hb]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    simp [ZMod.card]
  · intro a _ ha
    refine Finset.sum_eq_zero (fun b _ ↦ ?_)
    simp [trivWeight, ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma trivSlice_natCast (t : ℕ) (d k : ℕ) :
    (k : ℂ) * (((if (t : ℤ) ∣ (d : ℤ) then (if (t : ℤ) ∣ (k : ℤ) then (t : ℂ) else 0) - 1
        else 0) +
        (if (t : ℤ) ∣ (d : ℤ) then (if (t : ℤ) ∣ (k : ℤ) then (t : ℂ) else 0) - 1 else 0)) -
        (if (t : ℤ) ∣ (d : ℤ) then 2 else 0) * ((t : ℂ) - 1)) =
      2 * (t : ℂ) * ((if t ∣ d ∧ t ∣ k then ((t * (k / t) : ℕ) : ℂ) else 0) -
        (if t ∣ d ∧ 1 ∣ k then ((k / 1 : ℕ) : ℂ) else 0)) := by
  by_cases hd : t ∣ d
  · have hd' : (t : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hd
    have h2 : t ∣ d ∧ 1 ∣ k := ⟨hd, one_dvd k⟩
    by_cases hk : t ∣ k
    · have hk' : (t : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hk
      have h1 : t ∣ d ∧ t ∣ k := ⟨hd, hk⟩
      simp only [ite_eq_left hd', ite_eq_left hk', ite_eq_left h1, ite_eq_left h2, Nat.div_one,
        Nat.mul_div_cancel' hk]
      ring
    · have hk' : ¬ (t : ℤ) ∣ (k : ℤ) := fun h ↦ hk (Int.natCast_dvd_natCast.mp h)
      have h1 : ¬ (t ∣ d ∧ t ∣ k) := fun h ↦ hk h.2
      simp only [ite_eq_left hd', ite_eq_right hk', ite_eq_right h1, ite_eq_left h2, Nat.div_one]
      ring
  · have hd' : ¬ (t : ℤ) ∣ (d : ℤ) := fun h ↦ hd (Int.natCast_dvd_natCast.mp h)
    have h1 : ¬ (t ∣ d ∧ t ∣ k) := fun h ↦ hd h.1
    have h2 : ¬ (t ∣ d ∧ 1 ∣ k) := fun h ↦ hd h.1
    simp only [ite_eq_right hd', ite_eq_right h1, ite_eq_right h2]
    ring

/-- Reindexing a divisor sum over the pairs `d = a m`, `r / d = b l`. -/
private lemma sum_divisors_ite_dvd (a b r : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (F : ℕ → ℕ → ℂ) :
    ∑ d ∈ r.divisors, (if a ∣ d ∧ b ∣ r / d then F (d / a) (r / d / b) else 0) =
      if b * a ∣ r then ∑ l ∈ (r / (b * a)).divisors, F (r / (b * a) / l) l else 0 := by
  have hapos : 0 < a := Nat.pos_of_ne_zero ha
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb
  by_cases hr : b * a ∣ r
  · rw [ite_eq_left hr]
    obtain ⟨n, rfl⟩ := hr
    rw [Nat.mul_div_cancel_left n (Nat.mul_pos hbpos hapos), ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij' (fun l ↦ a * (n / l)) (fun d ↦ b * a * n / d / b) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hln, hn⟩ := Nat.mem_divisors.mp hl
      obtain ⟨l', rfl⟩ := hln
      have hl0 : 0 < l := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)
      have hl'0 : 0 < l' := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
      simp only [Finset.mem_filter, Nat.mem_divisors]
      rw [Nat.mul_div_cancel_left l' hl0, show b * a * (l * l') = a * l' * (b * l) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hapos hl'0)]
      exact ⟨⟨dvd_mul_right _ _, mul_ne_zero (mul_ne_zero ha hl'0.ne')
        (mul_ne_zero hb hl0.ne')⟩, dvd_mul_right a l', dvd_mul_right b l⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdr, hr0⟩, ⟨m, rfl⟩, ⟨k, hk⟩⟩ := hd
      have hmk : b * a * n = a * m * (b * k) := by rw [← hk, Nat.mul_div_cancel' hdr]
      have hn : n = m * k := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hbpos hapos)
        rw [hmk]; ring
      rw [hk, Nat.mul_div_cancel_left k hbpos, Nat.mem_divisors]
      refine ⟨⟨m, by rw [hn]; ring⟩, fun h0 ↦ hr0 ?_⟩
      rw [h0, mul_zero]
    · intro l hl
      obtain ⟨hln, hn⟩ := Nat.mem_divisors.mp hl
      obtain ⟨l', rfl⟩ := hln
      have hl0 : 0 < l := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)
      have hl'0 : 0 < l' := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
      rw [Nat.mul_div_cancel_left l' hl0, show b * a * (l * l') = a * l' * (b * l) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hapos hl'0), Nat.mul_div_cancel_left l hbpos]
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdr, hr0⟩, ⟨m, rfl⟩, ⟨k, hk⟩⟩ := hd
      have hmk : b * a * n = a * m * (b * k) := by rw [← hk, Nat.mul_div_cancel' hdr]
      have hn : n = m * k := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hbpos hapos)
        rw [hmk]; ring
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · exact absurd (by rw [hmk, h]; ring) hr0
        · exact h
      rw [hk, Nat.mul_div_cancel_left k hbpos, hn, Nat.mul_div_cancel _ hk0]
    · intro l hl
      obtain ⟨hln, hn⟩ := Nat.mem_divisors.mp hl
      obtain ⟨l', rfl⟩ := hln
      have hl0 : 0 < l := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)
      have hl'0 : 0 < l' := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
      rw [Nat.mul_div_cancel_left l' hl0, Nat.mul_div_cancel_left l' hapos,
        show b * a * (l * l') = a * l' * (b * l) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hapos hl'0), Nat.mul_div_cancel_left l hbpos]
  · rw [ite_eq_right hr]
    refine Finset.sum_eq_zero (fun d hd ↦ ?_)
    refine ite_eq_right ?_
    rintro ⟨⟨m, rfl⟩, ⟨k, hk⟩⟩
    apply hr
    have hdr : a * m ∣ r := Nat.dvd_of_mem_divisors hd
    have : r = a * m * (b * k) := by rw [← hk, Nat.mul_div_cancel' hdr]
    exact ⟨m * k, by rw [this]; ring⟩

/-- **The character coefficient identity.** Let `ψ` and `φ` be primitive Dirichlet characters
modulo `u` and `v` with `ψ φ` even (`ψ(-1) φ(-1) = 1`) and `(u, v) ≠ (1, 1)`. For `r ≠ 0`,
`∑_w W(w) c_w(r) = 2 u² g(φ⁻¹) σ₁^{ψ,φ}(r / (u v))` if `u v ∣ r`, and `0` otherwise. -/
private lemma sum_charWeight_mul_coeff {u v : ℕ} [NeZero u] [NeZero v]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (hpar : ψ (-1) * φ (-1) = 1)
    (hnt : ¬ (u = 1 ∧ v = 1)) {r : ℕ} (hr : r ≠ 0) :
    ∑ w : Fin 2 → ZMod (u * v), charWeight ψ φ w * weierstrassTorsionCoeff (u * v) w r =
      2 * (u : ℂ) ^ 2 * gaussSum φ⁻¹ (ZMod.stdAddChar (N := v)) *
        (if u * v ∣ r then sigmaChar 1 ψ φ (r / (u * v)) else 0) := by
  rw [sum_mul_coeff _ _ hr, sum_charWeight_eq_zero ψ φ hψ hφ hnt]
  simp_rw [charWeight_slice ψ φ hφ, charSlice_neg ψ φ hpar, mul_zero, sub_zero,
    charSlice_natCast ψ φ]
  rw [← Finset.mul_sum, sum_divisors_ite_dvd v u r (NeZero.ne v) (NeZero.ne u)
    (fun m l ↦ ((u * l : ℕ) : ℂ) * ψ (m : ZMod u) * (u : ℂ) * φ (l : ZMod v) *
      gaussSum φ⁻¹ (ZMod.stdAddChar (N := v)))]
  split_ifs with hr'
  · rw [sigmaChar]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ ↦ ?_)
    push_cast
    ring
  · ring

/-- **The trivial coefficient identity.** For `r ≠ 0`,
`∑_w W(w) c_w(r) = 2 t (t σ₁(r / t²) − σ₁(r / t))`, each term read as `0` unless its divisibility
holds. -/
private lemma sum_trivWeight_mul_coeff {t : ℕ} [NeZero t] {r : ℕ} (hr : r ≠ 0) :
    ∑ w : Fin 2 → ZMod t, trivWeight t w * weierstrassTorsionCoeff t w r =
      2 * (t : ℂ) * ((t : ℂ) *
        (if t * t ∣ r then ((ArithmeticFunction.sigma 1 (r / (t * t)) : ℕ) : ℂ) else 0) -
          (if t ∣ r then ((ArithmeticFunction.sigma 1 (r / t) : ℕ) : ℂ) else 0)) := by
  have ht : t ≠ 0 := NeZero.ne t
  rw [sum_mul_coeff _ _ hr, sum_trivWeight]
  simp_rw [trivWeight_slice, dvd_neg, trivSlice_natCast]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_divisors_ite_dvd t t r ht ht (fun _ l ↦ ((t * l : ℕ) : ℂ)),
    sum_divisors_ite_dvd t 1 r ht one_ne_zero (fun _ l ↦ (l : ℂ)), one_mul]
  simp only [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Nat.cast_mul, ← Finset.mul_sum]
  split_ifs <;> ring

end Coefficients

/-! ### The forms -/

section Forms

/-- The expansion of a combination in `q_N = exp(2πiτ / N)`. -/
private lemma hasSum_combMF {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (τ : ℍ) :
    HasSum (fun r : ℕ ↦
      (∑ w : {w : Fin 2 → ZMod N // w ≠ 0}, W w * weierstrassTorsionCoeff N w r) *
        Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r) (combMF N W τ) := by
  rw [combMF_apply]
  have h := hasSum_sum (s := Finset.univ) fun (w : {w : Fin 2 → ZMod N // w ≠ 0}) _ ↦
    (hasSum_weierstrassTorsion_qExpansion N w.2 τ).mul_left (W w)
  simpa [Finset.sum_mul, mul_assoc] using h

/-- An expansion in `q_N` supported on multiples of `N` is an expansion in `q = exp(2πiτ)`. -/
private lemma hasSum_period_one {N : ℕ} [NeZero N] {a : ℕ → ℂ} {S : ℂ} (τ : ℍ)
    (ha : ∀ r, ¬ N ∣ r → a r = 0)
    (h : HasSum (fun r ↦ a r * Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r) S) :
    HasSum (fun n ↦ a (N * n) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) S := by
  have hinj : Function.Injective (fun n : ℕ ↦ N * n) :=
    fun x y hxy ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne N)) hxy
  have hzero : ∀ r ∉ Set.range (fun n : ℕ ↦ N * n),
      a r * Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r = 0 := by
    intro r hr
    have : ¬ N ∣ r := by
      rintro ⟨n, rfl⟩
      exact hr ⟨n, rfl⟩
    rw [ha r this, zero_mul]
  have h2 := (hinj.hasSum_iff hzero).mpr h
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hQ : Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ N =
      Complex.exp (2 * Real.pi * Complex.I * τ) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp
  refine h2.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [pow_mul, hQ]

/-- The `q`-coefficients of `combGamma1`, when the `q_N`-coefficients vanish off multiples
of `N`. -/
private lemma qCoeff_combGamma1 {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ)
    (χ₀ : DirichletCharacter ℂ N)
    (hW : ∀ γ ∈ Gamma0 N, ∀ w, W (labelVecMul N w γ⁻¹) = χ₀ ((γ 1 1 : ℤ) : ZMod N) * W w)
    (hsupp : ∀ r, ¬ N ∣ r →
      ∑ w : {w : Fin 2 → ZMod N // w ≠ 0}, W w * weierstrassTorsionCoeff N w r = 0)
    (m : ℕ) :
    ModularFormClass.qCoeff (combGamma1 W χ₀ hW) m =
      ∑ w : {w : Fin 2 → ZMod N // w ≠ 0}, W w * weierstrassTorsionCoeff N w (N * m) := by
  have hΓ : (1 : ℝ) ∈ ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    by rw [strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1
  rw [ModularFormClass.qCoeff_eq]
  refine (ModularFormClass.qExpansion_coeff_unique (c := fun m ↦
    ∑ w : {w : Fin 2 → ZMod N // w ≠ 0}, W w * weierstrassTorsionCoeff N w (N * m))
    one_pos hΓ (fun τ ↦ ?_) m).symm
  have h := hasSum_period_one τ hsupp (hasSum_combMF W τ)
  rw [coe_combGamma1]
  refine h.congr_fun fun n ↦ ?_
  simp [Function.Periodic.qParam, smul_eq_mul]

private lemma sum_ne_zero_eq_sum {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (hW0 : W 0 = 0)
    (r : ℕ) :
    ∑ w : {w : Fin 2 → ZMod N // w ≠ 0}, W w * weierstrassTorsionCoeff N w r =
      ∑ w, W w * weierstrassTorsionCoeff N w r := by
  rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ 0)) (by simp)
    (fun w ↦ W w * weierstrassTorsionCoeff N w r)]
  exact Finset.sum_filter_of_ne fun w _ hw h0 ↦ hw (by rw [h0, hW0, zero_mul])

/-- The normalizing constant `2 u² g(φ⁻¹)`. -/
private def charNorm (u : ℕ) {v : ℕ} [NeZero v] (φ : DirichletCharacter ℂ v) : ℂ :=
  2 * (u : ℂ) ^ 2 * gaussSum φ⁻¹ (ZMod.stdAddChar (N := v))

private lemma charNorm_ne_zero {u v : ℕ} [NeZero u] [NeZero v] {φ : DirichletCharacter ℂ v}
    (hφ : φ.IsPrimitive) : charNorm u φ ≠ 0 := by
  have hg : gaussSum φ⁻¹ (ZMod.stdAddChar (N := v)) ≠ 0 := by
    intro h
    have hn := DirichletCharacter.norm_gaussSum_stdAddChar hφ.inv
    rw [h, norm_zero] at hn
    exact (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne v)))) hn.symm
  exact mul_ne_zero (mul_ne_zero two_ne_zero
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne u)))) hg

private lemma charWeight_zero {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hnt : ¬ (u = 1 ∧ v = 1)) : charWeight ψ φ 0 = 0 := by
  rw [charWeight, ite_eq_left (by simp)]
  simp only [Pi.zero_apply, map_zero]
  by_cases hv : v = 1
  · have hu : u ≠ 1 := fun hu ↦ hnt ⟨hu, hv⟩
    have : Nontrivial (ZMod u) := ZMod.nontrivial_iff.mpr hu
    rw [show divV u v 0 = 0 by simp [divV], MulChar.map_zero, zero_mul]
  · have : Nontrivial (ZMod v) := ZMod.nontrivial_iff.mpr hv
    rw [MulChar.map_zero, mul_zero]

/-- The character form `∑_{w ≠ 0} W(w) ℘_w` for `Γ₁(u v)`. -/
private def charForm {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) : ModularForm (Gamma1 (u * v)) 2 :=
  combGamma1 (charWeight ψ φ) (DirichletCharacter.changeLevel (dvd_mul_right u v) ψ *
    DirichletCharacter.changeLevel (dvd_mul_left v u) φ) fun _ hγ w ↦ charWeight_law ψ φ hγ w

private lemma qCoeff_charForm {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive)
    (hpar : ψ (-1) * φ (-1) = 1) (hnt : ¬ (u = 1 ∧ v = 1)) {m : ℕ} (hm : m ≠ 0) :
    ModularFormClass.qCoeff (charForm ψ φ) m = charNorm u φ * sigmaChar 1 ψ φ m := by
  have huv : u * v ≠ 0 := mul_ne_zero (NeZero.ne u) (NeZero.ne v)
  have hsum : ∀ r, r ≠ 0 → ∑ w : {w : Fin 2 → ZMod (u * v) // w ≠ 0},
      charWeight ψ φ w * weierstrassTorsionCoeff (u * v) w r =
        charNorm u φ * (if u * v ∣ r then sigmaChar 1 ψ φ (r / (u * v)) else 0) :=
    fun r hr ↦ by
      rw [sum_ne_zero_eq_sum _ (charWeight_zero ψ φ hnt),
        sum_charWeight_mul_coeff ψ φ hψ hφ hpar hnt hr, charNorm]
  have hsupp : ∀ r, ¬ u * v ∣ r → ∑ w : {w : Fin 2 → ZMod (u * v) // w ≠ 0},
      charWeight ψ φ w * weierstrassTorsionCoeff (u * v) w r = 0 := fun r hr ↦ by
    rw [hsum r (fun h ↦ hr (by rw [h]; exact dvd_zero _)), ite_eq_right hr, mul_zero]
  rw [charForm, qCoeff_combGamma1 _ _ _ hsupp, hsum _ (mul_ne_zero huv hm),
    ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero huv)]

/-- The trivial form `∑_{w ≠ 0} W(w) ℘_w` for `Γ₁(t)`. -/
private def trivForm (t : ℕ) [NeZero t] : ModularForm (Gamma1 t) 2 :=
  combGamma1 (trivWeight t) 1 fun _ hγ w ↦ trivWeight_law hγ w

private lemma qCoeff_trivForm {t : ℕ} [NeZero t] {m : ℕ} (hm : m ≠ 0) :
    ModularFormClass.qCoeff (trivForm t) m =
      -2 * (t : ℂ) * (((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) -
        (t : ℂ) * (if t ∣ m then ((ArithmeticFunction.sigma 1 (m / t) : ℕ) : ℂ) else 0)) := by
  have ht : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hW0 : trivWeight t 0 = 0 := by simp [trivWeight]
  have hsupp : ∀ r, ¬ t ∣ r → ∑ w : {w : Fin 2 → ZMod t // w ≠ 0},
      trivWeight t w * weierstrassTorsionCoeff t w r = 0 := fun r hr ↦ by
    have hr0 : r ≠ 0 := fun h ↦ hr (by rw [h]; exact dvd_zero _)
    rw [sum_ne_zero_eq_sum _ hW0, sum_trivWeight_mul_coeff hr0,
      ite_eq_right (fun h ↦ hr (dvd_of_mul_left_dvd h)), ite_eq_right hr]
    ring
  rw [trivForm, qCoeff_combGamma1 _ _ _ hsupp, sum_ne_zero_eq_sum _ hW0,
    sum_trivWeight_mul_coeff (mul_ne_zero (NeZero.ne t) hm), ite_eq_left (dvd_mul_right t m),
    Nat.mul_div_cancel_left _ ht, Nat.mul_div_mul_left _ _ ht]
  by_cases htm : t ∣ m
  · rw [ite_eq_left (Nat.mul_dvd_mul_left t htm), ite_eq_left htm]
    ring
  · rw [ite_eq_right (fun h ↦ htm ((Nat.mul_dvd_mul_iff_left ht).mp h)), ite_eq_right htm]
    ring

/-- **The weight-two Eisenstein series with characters `E₂^{ψ,φ,t}`.** Let `N ≥ 1`, let `χ` be a
Dirichlet character modulo `N`, and let `T = (ψ, φ, t)` be a triple of `CharacterTriple N χ`,
with `ψ` primitive modulo `u`, `φ` primitive modulo `v` and `t u v ∣ N`. This is the modular form
of weight two for `Γ₁(N)` whose value at `τ` is `(2 u² g(φ⁻¹))⁻¹ ∑_{w ≠ 0} W(w) ℘_w(t τ)`. The
sum runs over the nonzero `w = (w₀, w₁) ∈ (ℤ / u v ℤ)²` (it is empty when `u = v = 1`),
`℘_w = WLight.weierstrassTorsion (u * v) w`, `t τ` is `heckeDiagMatrix t • τ`,
`g(φ⁻¹) = gaussSum φ⁻¹ ZMod.stdAddChar`, and `W(w) = ψ(w₀ / v) φ⁻¹(w₁ mod v)` if `v ∣ w₀`, the
quotient `w₀ / v` being read modulo `u`, and `W(w) = 0` otherwise. -/
def eisensteinTwoCharacter {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (T : CharacterTriple N χ) : ModularForm (Gamma1 N) 2 :=
  haveI : NeZero T.u := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) T.u_dvd⟩
  haveI : NeZero T.v := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) T.v_dvd⟩
  ((charNorm T.u T.φ)⁻¹ * (T.t : ℂ)⁻¹) •
    ModularForm.rescaleGamma1 (by rw [← mul_assoc]; exact T.mul_mul_dvd) 2 (charForm T.ψ T.φ)

/-- **`E₂^{ψ,φ,t}` has nebentypus `χ`.** For `N ≥ 1`, a Dirichlet character `χ` modulo `N` and
every triple `T` of `CharacterTriple N χ`, the form `eisensteinTwoCharacter T` has nebentypus `χ`,
that is, it lies in `ModularForm.typeSubmodule N 2 χ`. -/
theorem hasNebentypus_eisensteinTwoCharacter {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (T : CharacterTriple N χ) : ModularForm.HasNebentypus χ (eisensteinTwoCharacter T) := by
  have : NeZero T.u := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) T.u_dvd⟩
  have : NeZero T.v := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) T.v_dvd⟩
  have hdiv : T.t * (T.u * T.v) ∣ N := by rw [← mul_assoc]; exact T.mul_mul_dvd
  have h := (hasNebentypus_combGamma1 (charWeight T.ψ T.φ) _
    fun _ hγ w ↦ charWeight_law T.ψ T.φ hγ w).rescaleGamma1 hdiv
  have hχ : DirichletCharacter.changeLevel (dvd_of_mul_left_dvd hdiv)
      (DirichletCharacter.changeLevel (dvd_mul_right T.u T.v) T.ψ *
        DirichletCharacter.changeLevel (dvd_mul_left T.v T.u) T.φ) = χ := by
    rw [map_mul, ← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans]
    exact T.changeLevel_mul_changeLevel
  rw [hχ] at h
  unfold eisensteinTwoCharacter
  exact (ModularForm.typeSubmodule N 2 χ).smul_mem _ h

/-- **The `q`-coefficients of `E₂^{ψ,φ,t}`.** Let `N ≥ 1`, let `χ` be an even Dirichlet character
modulo `N` (`χ (-1) = 1`), and let `T = (ψ, φ, t)` be a triple of `CharacterTriple N χ` with
`(u, v) ≠ (1, 1)`. For `n ≥ 1`, the `n`-th `q`-coefficient of `eisensteinTwoCharacter T` is
`σ₁^{ψ,φ}(n / t)` (`EisensteinSeries.sigmaChar 1 ψ φ`) if `t ∣ n`, and `0` otherwise. -/
theorem qCoeff_eisensteinTwoCharacter {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (T : CharacterTriple N χ) (hχ : χ (-1) = 1) (hT : ¬ (T.u = 1 ∧ T.v = 1)) {n : ℕ}
    (hn : n ≠ 0) :
    ModularFormClass.qCoeff (eisensteinTwoCharacter T) n =
      if T.t ∣ n then sigmaChar 1 T.ψ T.φ (n / T.t) else 0 := by
  have : NeZero T.u := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) T.u_dvd⟩
  have : NeZero T.v := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) T.v_dvd⟩
  have hpar : T.ψ (-1) * T.φ (-1) = 1 := by
    have hcop : IsCoprime (-1 : ℤ) (N : ℤ) := isCoprime_one_left.neg_left
    rw [← T.changeLevel_mul_changeLevel, MulChar.mul_apply] at hχ
    have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' T.ψ T.u_dvd hcop
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' T.φ T.v_dvd hcop
    push_cast at e1 e2
    rwa [e1, e2] at hχ
  have hc := charNorm_ne_zero (u := T.u) T.isPrimitive_φ
  have htc : (T.t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.t_ne_zero
  unfold eisensteinTwoCharacter
  rw [ModularForm.qCoeff_smul, ModularForm.qCoeff_rescaleGamma1]
  split_ifs with ht
  · obtain ⟨m, rfl⟩ := ht
    have hm : m ≠ 0 := by rintro rfl; exact hn (mul_zero _)
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero T.t_ne_zero),
      qCoeff_charForm _ _ T.isPrimitive_ψ T.isPrimitive_φ hpar hT hm,
      show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
    calc (charNorm T.u T.φ)⁻¹ * (T.t : ℂ)⁻¹ *
          ((T.t : ℂ) * (charNorm T.u T.φ * sigmaChar 1 T.ψ T.φ m))
        = ((charNorm T.u T.φ)⁻¹ * charNorm T.u T.φ) *
            (((T.t : ℂ)⁻¹ * T.t) * sigmaChar 1 T.ψ T.φ m) := by ring
      _ = sigmaChar 1 T.ψ T.φ m := by
          rw [inv_mul_cancel₀ hc, inv_mul_cancel₀ htc, one_mul, one_mul]
  · rw [mul_zero]

/-- **The `q`-expansion of `E₂^{ψ,φ,t}`.** Under the hypotheses of
`EisensteinSeries.qCoeff_eisensteinTwoCharacter` (`N ≥ 1`, `χ (-1) = 1`, `(u, v) ≠ (1, 1)`), the
`q`-expansion of `eisensteinTwoCharacter T` is its constant term plus the power series
`∑_{n ≥ 1} σ₁^{ψ,φ}(n) q^{t n}`, the `t`-fold expansion of `∑_n σ₁^{ψ,φ}(n) q^n`. -/
theorem qExpansion_eisensteinTwoCharacter {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (T : CharacterTriple N χ) (hχ : χ (-1) = 1) (hT : ¬ (T.u = 1 ∧ T.v = 1)) :
    qExpansion 1 (eisensteinTwoCharacter T) =
      PowerSeries.C (ModularFormClass.qCoeff (eisensteinTwoCharacter T) 0) +
        PowerSeries.expand T.t T.t_ne_zero (PowerSeries.mk (sigmaChar 1 T.ψ T.φ)) := by
  ext n
  rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_expand, ← ModularFormClass.qCoeff_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, zero_add, qCoeff_eisensteinTwoCharacter T hχ hT hn,
      PowerSeries.coeff_mk]

/-- **The weight-two Eisenstein form of level `t` with trivial character.** For `N ≥ 1` and
`t ∣ N`, this is the modular form of weight two for `Γ₁(N)` whose value at `τ` is
`(-2 t)⁻¹ ∑_{b ≠ 0} ℘_{(0, b)}(τ)`, the sum running over the nonzero `b ∈ ℤ / t ℤ` (it is empty
when `t = 1`), with `℘_w = WLight.weierstrassTorsion t w`. -/
def eisensteinTwoTrivial (N : ℕ) [NeZero N] {t : ℕ} (ht : t ∣ N) : ModularForm (Gamma1 N) 2 :=
  haveI : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) ht⟩
  (-2 * (t : ℂ))⁻¹ • ModularForm.rescaleGamma1 (by rwa [one_mul] : 1 * t ∣ N) 2 (trivForm t)

/-- **`eisensteinTwoTrivial N ht` has trivial nebentypus.** For `N ≥ 1` and `t ∣ N`, the form
`eisensteinTwoTrivial N ht` has nebentypus the trivial character modulo `N`, that is, it lies in
`ModularForm.typeSubmodule N 2 1`. -/
theorem hasNebentypus_eisensteinTwoTrivial (N : ℕ) [NeZero N] {t : ℕ} (ht : t ∣ N) :
    ModularForm.HasNebentypus (1 : DirichletCharacter ℂ N) (eisensteinTwoTrivial N ht) := by
  have : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) ht⟩
  have hdiv : 1 * t ∣ N := by rwa [one_mul]
  have h := (hasNebentypus_combGamma1 (trivWeight t) 1
    fun _ hγ w ↦ trivWeight_law hγ w).rescaleGamma1 hdiv
  rw [DirichletCharacter.changeLevel_one] at h
  unfold eisensteinTwoTrivial
  exact (ModularForm.typeSubmodule N 2 1).smul_mem _ h

/-- **The `q`-coefficients of `eisensteinTwoTrivial N ht`.** For `N ≥ 1`, `t ∣ N` and `n ≥ 1`, the
`n`-th `q`-coefficient of `eisensteinTwoTrivial N ht` is `σ₁(n) - t σ₁(n / t)` if `t ∣ n`, and
`σ₁(n)` otherwise, with `σ₁ = ArithmeticFunction.sigma 1`. -/
theorem qCoeff_eisensteinTwoTrivial (N : ℕ) [NeZero N] {t : ℕ} (ht : t ∣ N) {n : ℕ}
    (hn : n ≠ 0) :
    ModularFormClass.qCoeff (eisensteinTwoTrivial N ht) n =
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) -
        (t : ℂ) * (if t ∣ n then ((ArithmeticFunction.sigma 1 (n / t) : ℕ) : ℂ) else 0) := by
  have : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) ht⟩
  have h2t : -2 * (t : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (Nat.cast_ne_zero.mpr (NeZero.ne t))
  unfold eisensteinTwoTrivial
  rw [ModularForm.qCoeff_smul, ModularForm.qCoeff_rescaleGamma1, ite_eq_left (one_dvd n),
    Nat.div_one, Nat.cast_one, _root_.one_zpow, one_mul, qCoeff_trivForm hn, ← mul_assoc,
    inv_mul_cancel₀ h2t, one_mul]

/-- **The `q`-expansion of `eisensteinTwoTrivial N ht`.** For `N ≥ 1` and `t ∣ N`, the
`q`-expansion of `eisensteinTwoTrivial N ht` is its constant term plus `∑_{n ≥ 1} σ₁(n) q^n`
minus `t` times the `t`-fold expansion of that series. -/
theorem qExpansion_eisensteinTwoTrivial (N : ℕ) [NeZero N] {t : ℕ} (ht : t ∣ N) :
    qExpansion 1 (eisensteinTwoTrivial N ht) =
      PowerSeries.C (ModularFormClass.qCoeff (eisensteinTwoTrivial N ht) 0) +
        PowerSeries.mk (fun n ↦ ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ)) -
        (t : ℂ) • PowerSeries.expand t (ne_zero_of_dvd_ne_zero (NeZero.ne N) ht)
          (PowerSeries.mk (fun n ↦ ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ))) := by
  ext n
  rw [map_sub, map_add, map_smul, PowerSeries.coeff_C, PowerSeries.coeff_expand,
    PowerSeries.coeff_mk, ← ModularFormClass.qCoeff_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, zero_add, qCoeff_eisensteinTwoTrivial N ht hn, smul_eq_mul]
    split_ifs <;> simp [PowerSeries.coeff_mk]

end Forms

end EisensteinSeries
