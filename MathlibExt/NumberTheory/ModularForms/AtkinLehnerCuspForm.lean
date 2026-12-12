/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash
public import MathlibExt.NumberTheory.ModularForms.PeterssonSlashMove
public import MathlibExt.NumberTheory.ModularForms.PeterssonProperties
public import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSetTransport
public import MathlibExt.NumberTheory.ModularForms.FrickeGamma0
public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSquare

/-!
# Atkin–Lehner operators on cusp forms for `Γ₀(N)`

For an Atkin–Lehner datum `W : ModularForm.AtkinLehnerDatum N Q`, with matrix
`W.mat = !![Q a, b; Q R, Q]`, `N = Q R` and `Q a - R b = 1`, this file shows:

* `W.mat` normalizes `Γ₀(N)`, with explicit conjugates
  (`ModularForm.AtkinLehnerDatum.exists_alGL_mul_mapGL_eq`,
  `ModularForm.AtkinLehnerDatum.exists_mapGL_mul_alGL_eq`,
  `ModularForm.AtkinLehnerDatum.toConjAct_alGL_inv_smul`);
* `CuspForm.atkinLehner W k`: the operator `f ↦ f ∣[k] W` as a `ℂ`-linear map on
  `CuspForm (Gamma0 N) k`; as `W.mat ^ 2 = Q γ₀` with `γ₀ ∈ Γ₀(N)`, its square is multiplication by
  `Q ^ (k - 2)` (`CuspForm.atkinLehner_atkinLehner`);
* it preserves the Petersson product in weight two (`CuspForm.petersson_atkinLehner_atkinLehner`).

For `Q = N` these are the corresponding statements for the Fricke operator (an involution in weight
two).

## References

* C. Delaunay, *Critical and ramification points of the modular parametrization of an elliptic
  curve*, J. Théor. Nombres Bordeaux 17 (2005), 109–124: §2, p. 112 (the Atkin–Lehner operator
  `W_Q` for `Q ∣ N` with `gcd(Q, N/Q) = 1`) and p. 114 (its matrix `!![Q x, y; N z, Q w]` of
  determinant `Q`).
-/

@[expose] public section

set_option autoImplicit false

open Matrix UpperHalfPlane CongruenceSubgroup ModularForm MeasureTheory
open scoped MatrixGroups Pointwise

namespace ModularForm.AtkinLehnerDatum

variable {N Q : ℕ}

-- `A * Y = X` with `det X = det Y ≠ 0` gives `det A = 1`.
private lemma det_eq_one_of_mul_eq {A X Y : Matrix (Fin 2) (Fin 2) ℤ} (h : A * Y = X)
    (hXY : X.det = Y.det) (hY : Y.det ≠ 0) : A.det = 1 := by
  have h' := congrArg Matrix.det h
  rw [det_mul, hXY] at h'
  exact mul_right_cancel₀ hY (by rw [h', one_mul])

-- `Y * A = X` with `det X = det Y ≠ 0` gives `det A = 1`.
private lemma det_eq_one_of_mul_eq' {A X Y : Matrix (Fin 2) (Fin 2) ℤ} (h : Y * A = X)
    (hXY : X.det = Y.det) (hY : Y.det ≠ 0) : A.det = 1 := by
  have h' := congrArg Matrix.det h
  rw [det_mul, hXY] at h'
  exact mul_left_cancel₀ hY (by rw [h', mul_one])

private lemma det_mat_ne_zero [NeZero N] (W : AtkinLehnerDatum N Q) : W.mat.det ≠ 0 := by
  rw [det_mat]
  exact_mod_cast W.q_pos.ne'

-- An identity `W.mat * A = B * W.mat` of integer matrices, read in `GL(2, ℝ)`.
private lemma alGL_mul_mapGL_of_mat [NeZero N] (W : AtkinLehnerDatum N Q) {A B : SL(2, ℤ)}
    (h : W.mat * (A : Matrix (Fin 2) (Fin 2) ℤ) = B * W.mat) :
    W.alGL * SpecialLinearGroup.mapGL ℝ A = SpecialLinearGroup.mapGL ℝ B * W.alGL := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, alGL_coe, SpecialLinearGroup.mapGL_coe_matrix,
    SpecialLinearGroup.map_apply_coe, SpecialLinearGroup.mapGL_coe_matrix,
    SpecialLinearGroup.map_apply_coe, ← Matrix.map_mul, ← Matrix.map_mul, h]

-- `W γ W⁻¹ ∈ Γ₀(N)` for `γ ∈ Γ₀(N)`, explicitly; the case `Q = N` is the Fricke analogue
-- `ModularForm.exists_frickeGL_mul_eq`.
theorem exists_alGL_mul_mapGL_eq [NeZero N] (W : AtkinLehnerDatum N Q) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) : ∃ γ' ∈ Gamma0 N,
      W.alGL * SpecialLinearGroup.mapGL ℝ γ = SpecialLinearGroup.mapGL ℝ γ' * W.alGL := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
  have hN := W.hM_int
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    !![Q * W.a * γ 0 0 + W.b * (Q * W.R * c) - Q * W.R * W.a * γ 0 1 - W.b * W.R * γ 1 1,
      -W.a * W.b * γ 0 0 - W.b ^ 2 * W.R * c + Q * W.a ^ 2 * γ 0 1 + W.a * W.b * γ 1 1;
      N * (γ 0 0 + Q * c - W.R * γ 0 1 - γ 1 1),
      -W.R * W.b * γ 0 0 - Q * W.R * W.b * c + Q * W.R * W.a * γ 0 1 + Q * W.a * γ 1 1]
  have hA : A * W.mat = W.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, mat, Matrix.mul_apply, Fin.sum_univ_two, hc, hN]
    · linear_combination (Q * W.a * γ 0 0 + W.b * (Q * W.R * c)) * W.bezout
    · linear_combination (Q * W.a * γ 0 1 + W.b * γ 1 1) * W.bezout
    · linear_combination (Q * W.R * γ 0 0 + Q * (Q * W.R * c)) * W.bezout
    · linear_combination (Q * W.R * γ 0 1 + Q * γ 1 1) * W.bezout
  have hdet : A.det = 1 := det_eq_one_of_mul_eq hA (by simp [det_mul]) W.det_mat_ne_zero
  exact ⟨(⟨A, hdet⟩ : SL(2, ℤ)),
    Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨_, rfl⟩),
    W.alGL_mul_mapGL_of_mat hA.symm⟩

-- `W⁻¹ δ W ∈ Γ₀(N)` for `δ ∈ Γ₀(N)`, explicitly; with the previous lemma, the general-`Q`
-- analogue of the Fricke lemma `ModularForm.exists_frickeGL_mul_eq` (the case `Q = N`).
theorem exists_mapGL_mul_alGL_eq [NeZero N] (W : AtkinLehnerDatum N Q) {δ : SL(2, ℤ)}
    (hδ : δ ∈ Gamma0 N) : ∃ γ ∈ Gamma0 N,
      W.alGL * SpecialLinearGroup.mapGL ℝ γ = SpecialLinearGroup.mapGL ℝ δ * W.alGL := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hδ)
  have hN := W.hM_int
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    !![Q * W.a * δ 0 0 - W.a * W.b * (Q * W.R * c) + Q * W.R * δ 0 1 - W.b * W.R * δ 1 1,
      W.b * δ 0 0 - W.b ^ 2 * W.R * c + Q * δ 0 1 - W.b * δ 1 1;
      N * (-W.a * δ 0 0 + Q * W.a ^ 2 * c - W.R * δ 0 1 + W.a * δ 1 1),
      -W.R * W.b * δ 0 0 + W.a * W.b * (Q * W.R * c) - Q * W.R * δ 0 1 + Q * W.a * δ 1 1]
  have hA : W.mat * A = (δ : Matrix (Fin 2) (Fin 2) ℤ) * W.mat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, mat, Matrix.mul_apply, Fin.sum_univ_two, hc, hN]
    · linear_combination (Q * W.a * δ 0 0 + Q * W.R * δ 0 1) * W.bezout
    · linear_combination (W.b * δ 0 0 + Q * δ 0 1) * W.bezout
    · linear_combination (Q * W.R * c * (Q * W.a) + Q * W.R * δ 1 1) * W.bezout
    · linear_combination (Q * W.R * c * W.b + Q * δ 1 1) * W.bezout
  have hdet : A.det = 1 := det_eq_one_of_mul_eq' hA (by simp [det_mul]) W.det_mat_ne_zero
  exact ⟨(⟨A, hdet⟩ : SL(2, ℤ)),
    Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨_, rfl⟩),
    W.alGL_mul_mapGL_of_mat hA⟩

-- `W⁻¹ Γ₀(N) W = Γ₀(N)` in `GL(2, ℝ)`; for `Q = N` this is
-- `ModularForm.toConjAct_frickeGL_inv_smul`.
theorem toConjAct_alGL_inv_smul [NeZero N] (W : AtkinLehnerDatum N Q) :
    ConjAct.toConjAct W.alGL⁻¹ • (Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) =
      (Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  constructor
  · rintro ⟨γ, hγ, hx⟩
    obtain ⟨γ₁, hγ₁, h⟩ := W.exists_mapGL_mul_alGL_eq hγ
    refine ⟨γ₁, hγ₁, mul_left_cancel (a := W.alGL) ?_⟩
    rw [h, hx]
    group
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨γ', hγ', h⟩ := W.exists_alGL_mul_mapGL_eq hγ
    exact ⟨γ', hγ', by rw [h, mul_inv_cancel_right]⟩

end ModularForm.AtkinLehnerDatum

namespace CuspForm

variable {N Q : ℕ} [NeZero N]

private lemma det_alGL_pos (W : AtkinLehnerDatum N Q) :
    (0 : ℝ) < (GeneralLinearGroup.det W.alGL : ℝ) := by
  rw [AtkinLehnerDatum.val_det_alGL]
  exact_mod_cast W.q_pos

/-- **The Atkin–Lehner slash as a linear operator on cusp forms.**
The Atkin–Lehner operator `f ↦ f ∣[k] W` on cusp forms of weight `k` for `Γ₀(N)`, for a
positive level `N` (`[NeZero N]`) and an Atkin–Lehner datum `W` at an exact divisor `Q` of `N`
(its matrix `W.mat = !![Q a, b; Q R, Q]`, with `N = Q R` and `Q a - R b = 1`), as a `ℂ`-linear
map.

Source: A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970),
134–160, p. 138, for the matrices `W_Q = (Qx, y; mz, Qw)` in `GL⁺(2, ℤ)` with
`det(W_Q) = Q`, `Q ∣ m` and `(Q, m/Q) = 1`, of which `W.mat` is the case `m = N`, `x = a`,
`y = b`, `z = w = 1`, and for Lemma 8, p. 138: if `V ∈ Γ₀(m)` then `W_Q V W'_Q ∈ Γ₀(m)`,
whence `W_Q` lies in the normalizer of `Γ₀(m)` in `GL⁺(2, ℤ)`.

Source: C. Delaunay, *Critical and ramification points of the modular parametrization of an
elliptic curve*, J. Théor. Nombres Bordeaux 17 (2005), 109–124, §2, p. 112, for the Atkin–Lehner
operator `W_Q`, `Q ∣ N`, `gcd(Q, N/Q) = 1`, and p. 114, for its matrix `!![Q x, y; N z, Q w]` of
determinant `Q`, of which `W.mat` is the case `x = a`, `y = b`, `z = w = 1`.

Source: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., CUP, 1997, online
edition, §2.4, p. 19, for a prime power `Q = q^α` exactly dividing `N`: the matrix
`W_q = !![q^α x, y; N z, q^α w]`, with `q^α x w - (N/q^α) y z = 1`, has determinant `q^α`,
normalizes `Γ₀(N)` modulo scalar matrices, and acts on `S₂(Γ₀(N))` by the weight-two slash of
p. 18; that `f ↦ f ∣[k] W` is a `ℂ`-linear map of `S_k(Γ₀(N))` for every exact divisor `Q` and
every weight `k` is derived here. No source cited here states this step. -/
noncomputable def atkinLehner (W : AtkinLehnerDatum N Q) (k : ℤ) :
    CuspForm (Gamma0 N) k →ₗ[ℂ] CuspForm (Gamma0 N) k where
  toFun f := CuspForm.mcast rfl (CuspForm.translate f W.alGL) W.toConjAct_alGL_inv_smul.symm
  map_add' f g := by
    ext τ
    change ((⇑f + ⇑g) ∣[k] W.alGL) τ = (⇑f ∣[k] W.alGL) τ + (⇑g ∣[k] W.alGL) τ
    rw [SlashAction.add_slash]
    rfl
  map_smul' c f := by
    ext τ
    have hσ : UpperHalfPlane.σ W.alGL = .refl ℝ ℂ := by
      simp only [UpperHalfPlane.σ, det_alGL_pos W, ↓reduceIte]
    change ((c • ⇑f) ∣[k] W.alGL) τ = c * (⇑f ∣[k] W.alGL) τ
    rw [smul_slash, hσ]
    rfl

theorem coe_atkinLehner (W : AtkinLehnerDatum N Q) (k : ℤ) (f : CuspForm (Gamma0 N) k) :
    ⇑(atkinLehner W k f) = alSlash W k ⇑f :=
  rfl

-- The square of the Atkin–Lehner operator is multiplication by `Q ^ (k - 2)`; for `Q = N` and
-- `k = 2` this is the Fricke involution `CuspForm.fricke_fricke_two`. It uses
-- `W.mat ^ 2 = Q γ₀` with `γ₀ ∈ Γ₀(N)` (`ModularForm.AtkinLehnerDatum.alGL_mul_alGL`,
-- `ModularForm.AtkinLehnerDatum.sqSL_mem`).
theorem atkinLehner_atkinLehner (W : AtkinLehnerDatum N Q) (k : ℤ) (f : CuspForm (Gamma0 N) k) :
    atkinLehner W k (atkinLehner W k f) = ((Q : ℂ) ^ (k - 2)) • f := by
  apply DFunLike.coe_injective
  rw [FunLike.coe_smul]
  change (⇑f ∣[k] W.alGL) ∣[k] W.alGL = _
  rw [← SlashAction.slash_mul, W.alGL_mul_alGL,
    SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq f _
      (Subgroup.mem_map_of_mem _ W.sqSL_mem),
    slash_scalar_natCast]

-- The Atkin–Lehner operator preserves the Petersson product on `S₂(Γ₀(N))`; for `Q = N` this is
-- `CuspForm.petersson_fricke_fricke`.
theorem petersson_atkinLehner_atkinLehner (W : AtkinLehnerDatum N Q)
    (f g : CuspForm (Gamma0 N) 2) :
    petersson (atkinLehner W 2 f) (atkinLehner W 2 g) = petersson f g := by
  have hneg : (-1 : SL(2, ℤ)) ∈ Gamma0 N := Gamma0_mem.2 (by simp)
  have hpt : UpperHalfPlane.petersson 2 ⇑(atkinLehner W 2 f) ⇑(atkinLehner W 2 g) =
      fun τ => UpperHalfPlane.petersson 2 ⇑f ⇑g (W.alGL • τ) :=
    funext fun τ => petersson_slash_of_det_pos (det_alGL_pos W) _ _ τ
  rw [petersson_eq_integral, petersson_eq_integral, hpt]
  exact (setIntegral_gammaFundamentalSet_comp_smul hneg hneg W.alGL
    (fun γ hγ => W.exists_alGL_mul_mapGL_eq hγ) (fun δ hδ => W.exists_mapGL_mul_alGL_eq hδ)
    fun δ hδ τ => by
      rw [GammaFundamentalSet.smul_eq_mapGL_smul]
      exact SlashInvariantFormClass.petersson_smul (Subgroup.mem_map_of_mem _ hδ)).symm

end CuspForm

end
