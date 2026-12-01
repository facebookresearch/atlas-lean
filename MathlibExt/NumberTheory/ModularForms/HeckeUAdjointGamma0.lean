/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.PeterssonSlashMove

/-!
# Moving the representatives of `U_p` across the Petersson pairing on `S₂(Γ₀(N))`

For a prime `p` (`p ∣ N` included), `j : ℕ` and cusp forms `f, g` of weight `2` on `Γ₀(N)`, on
the fundamental set of the normal subgroup `H = ±Γ(p²N)`,
`∫_{D_H} ⟨f ∣ !![1, j; 0, p], g⟩ = ∫_{D_H} ⟨f, g ∣ diag(p, 1)⟩`
(`CuspForm.setIntegral_petersson_heckeUpperMatrix`), the input to the adjoint of `U_p`.

For an integral `A` of determinant `p`, `A Γ(pM) A⁻¹ ⊆ Γ(M)` and `Γ(p²M) ⊆ A Γ(pM) A⁻¹`; the
integral moves to the fundamental sets of `±Γ(pN)` and of its conjugate by `A`, where `A` becomes
its adjugate, `adj !![1, j; 0, p] = !![1, -j; 0, 1] diag(p, 1)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory UpperHalfPlane Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace CuspForm

variable {N p : ℕ}

-- The image in `GL(2, ℝ)` of an integral matrix of nonzero determinant.
local macro "glZ " A:term:max h:term:max : term =>
  `(GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL $A $h))

/-! ### Principal congruence subgroups and integral matrices of determinant `p` -/

-- `±Γ(a M) ≤ ±Γ(M)`.
private lemma adjoinNegOne_le {a M : ℕ} :
    (Gamma (a * M)).adjoinNegOne ≤ (Gamma M).adjoinNegOne := by
  have key : ∀ γ : SL(2, ℤ), γ ∈ Gamma (a * M) → γ ∈ Gamma M := fun γ hγ => by
    obtain ⟨X, hX⟩ := exists_eq_one_add_smul hγ
    exact mem_Gamma_of_eq (X := (a : ℤ) • X) (by rw [hX, smul_smul, Nat.cast_mul, mul_comm])
  rintro γ (hγ | hγ)
  · exact Or.inl (key γ hγ)
  · exact Or.inr (key _ hγ)

-- `±Γ(M) ≤ Γ₀(N)` for `N ∣ M`.
private lemma adjoinNegOne_le_Gamma0 {M : ℕ} (hNM : N ∣ M) :
    (Gamma M).adjoinNegOne ≤ Gamma0 N := by
  have key : ∀ γ : SL(2, ℤ), γ ∈ Gamma M → γ ∈ Gamma0 N := fun γ hγ => by
    obtain ⟨X, hX⟩ := exists_eq_one_add_smul hγ
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hX]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.one_apply_ne (by decide), zero_add]
    exact (Int.natCast_dvd_natCast.2 hNM).mul_right _
  rintro γ (hγ | hγ)
  · exact key γ hγ
  · simpa using neg_mem_Gamma0 (key _ hγ)

variable {A : Matrix (Fin 2) (Fin 2) ℤ}

-- The next four lemmas are the analogues, for every prime `p` (including `p ∣ N`), of the
-- containments `CongruenceSubgroup.exists_Gamma0_mul_eq`, `CongruenceSubgroup.le_conjByIntMatrix`
-- and `CongruenceSubgroup.conjByIntMatrix_le_Gamma0`, which need `p ∤ N`. They use the
-- principal congruence subgroups `±Γ(p M)` and `±Γ(p² M)` instead of `Γ₀(N) ⊓ ±Γ(p)` and
-- `Γ₀(N) ⊓ ±Γ(p²)`.
-- `A γ = δ A` with `δ = 1 + M A X adj(A) ∈ Γ(M)`, for `γ = 1 + p M X` and `det A = p`.
private lemma exists_mul_eq_of_mem_Gamma_mul {M : ℕ} (hp0 : p ≠ 0) (hdet : A.det = p)
    {γ : SL(2, ℤ)} (h : γ ∈ Gamma (p * M)) :
    ∃ δ ∈ Gamma M, A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  obtain ⟨X, hX⟩ := exists_eq_one_add_smul h
  have hp0' : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  set D : Matrix (Fin 2) (Fin 2) ℤ := 1 + (M : ℤ) • (A * X * A.adjugate) with hD
  have hDA : D * A = A * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [hX, hD]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc, Matrix.adjugate_mul, hdet, smul_smul]
    rw [Nat.cast_mul, mul_comm]
  have hDdet : D.det = 1 := by
    have e := congrArg Matrix.det hDA
    rw [Matrix.det_mul, Matrix.det_mul, hdet, γ.2, mul_one] at e
    exact mul_right_cancel₀ hp0' (e.trans (one_mul _).symm)
  exact ⟨⟨D, hDdet⟩, mem_Gamma_of_eq hD, hDA.symm⟩

private lemma exists_mul_eq_of_mem_adjoinNegOne {M : ℕ} (hp0 : p ≠ 0) (hdet : A.det = p)
    {γ : SL(2, ℤ)} (h : γ ∈ (Gamma (p * M)).adjoinNegOne) :
    ∃ δ ∈ (Gamma M).adjoinNegOne,
      A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  rcases h with h | h
  · obtain ⟨δ, hδ, e⟩ := exists_mul_eq_of_mem_Gamma_mul hp0 hdet h
    exact ⟨δ, Or.inl hδ, e⟩
  · obtain ⟨δ, hδ, e⟩ := exists_mul_eq_of_mem_Gamma_mul hp0 hdet h
    refine ⟨-δ, Or.inr (by rwa [neg_neg]), ?_⟩
    simp only [SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul] at e ⊢
    rw [← e, neg_neg]

-- `A γ = δ A` with `γ ∈ ±Γ(p M)`, for `δ ∈ ±Γ(p² M)`: the previous lemma for `adj A`.
private lemma exists_mul_eq_of_mem_adjoinNegOne' {M : ℕ} (hp0 : p ≠ 0) (hdet : A.det = p)
    {δ : SL(2, ℤ)} (h : δ ∈ (Gamma (p * (p * M))).adjoinNegOne) :
    ∃ γ ∈ (Gamma (p * M)).adjoinNegOne,
      A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  have hdet' : A.adjugate.det = p := by rw [det_adjugate, Fintype.card_fin, pow_one, hdet]
  obtain ⟨γ, hγ, e⟩ := exists_mul_eq_of_mem_adjoinNegOne hp0 hdet' h
  have e' := adjugate_mul_eq_of_mul_eq hp0 hdet' e
  rw [adjugate_adjugate _ (by simp), Fintype.card_fin, pow_zero, one_smul] at e'
  exact ⟨γ, hγ, e'⟩

-- The conjugate of `±Γ(p M)` by `A`, `det A = p`, lies in `±Γ(M)`.
private lemma conjByIntMatrix_adjoinNegOne_le {M : ℕ} (hp0 : p ≠ 0) (hdet : A.det = p) :
    conjByIntMatrix A (Gamma (p * M)).adjoinNegOne ≤ (Gamma M).adjoinNegOne := by
  rintro δ ⟨γ, hγ, e⟩
  obtain ⟨δ', hδ', e'⟩ := exists_mul_eq_of_mem_adjoinNegOne hp0 hdet hγ
  have hp0' : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  suffices h : δ = δ' from h ▸ hδ'
  apply Subtype.ext
  have e2 : (δ : Matrix (Fin 2) (Fin 2) ℤ) * A * A.adjugate =
      (δ' : Matrix (Fin 2) (Fin 2) ℤ) * A * A.adjugate := by
    rw [← e, e']
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, hdet, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one] at e2
  exact smul_right_injective _ hp0' e2

/-! ### Moving a representative across the pairing -/

variable (hp : p.Prime)

-- For an integral `A` of determinant `p` and `H = ±Γ(p²N)`:
-- `∫_{D_H} petersson 2 (f ∣ A) g = ∫_{D_H} petersson 2 f (g ∣ adj A)`, through the fundamental
-- sets of `±Γ(pN)` and of its conjugate by `A`: the analogue, for every prime `p` (`p ∣ N`
-- included), of `CuspForm.setIntegral_petersson_slash_eq_adjugate`, which needs `p ∤ N`.
include hp in
private lemma setIntegral_slash_eq_adjugate [NeZero N] (hdet : A.det = p) (h₁ : A.det ≠ 0)
    (h₂ : A.adjugate.det ≠ 0) (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g τ =
      ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂) τ := by
  have : NeZero (p * N) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne N)⟩
  have : NeZero (p * (p * N)) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne _)⟩
  set H' := (Gamma (p * N)).adjoinNegOne
  set H := (Gamma (p * (p * N))).adjoinNegOne
  set K := conjByIntMatrix A H'
  have hf : ∀ γ ∈ Gamma0 N, ⇑f ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ⇑f := fun γ hγ =>
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)
  have hg : ∀ γ ∈ Gamma0 N, ⇑g ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ⇑g := fun γ hγ =>
    SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ hγ)
  have hpos : ∀ {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B.det = p) (h : B.det ≠ 0),
      (0 : ℝ) < (GeneralLinearGroup.det (glZ B h) : ℝ) := fun hB h => by
    rw [det_map_intMatrixToGL, hB]; exact_mod_cast hp.pos
  have hdet' : A.adjugate.det = p := by rw [det_adjugate, Fintype.card_fin, pow_one, hdet]
  have hH'0 : H' ≤ Gamma0 N := adjoinNegOne_le_Gamma0 (dvd_mul_left N p)
  have hK0 : K ≤ Gamma0 N :=
    (conjByIntMatrix_adjoinNegOne_le hp.ne_zero hdet).trans (adjoinNegOne_le_Gamma0 dvd_rfl)
  have hHK : H ≤ K := fun δ hδ => exists_mul_eq_of_mem_adjoinNegOne' hp.ne_zero hdet hδ
  have hHH' : H ≤ H' := adjoinNegOne_le
  have : K.FiniteIndex := Subgroup.finiteIndex_of_le hHK
  have hH'1 : (-1 : SL(2, ℤ)) ∈ H' := Subgroup.neg_one_mem_adjoinNegOne _
  have hK1 : (-1 : SL(2, ℤ)) ∈ K := neg_one_mem_conjByIntMatrix hH'1
  have hH1 : (-1 : SL(2, ℤ)) ∈ H := Subgroup.neg_one_mem_adjoinNegOne _
  have hα : ∀ γ ∈ H', ∃ δ ∈ K, glZ A h₁ * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * glZ A h₁ := fun γ hγ => by
    obtain ⟨δ, -, e⟩ := exists_mul_eq_of_mem_adjoinNegOne hp.ne_zero hdet hγ
    exact ⟨δ, ⟨γ, hγ, e⟩, map_intMatrixToGL_mul_mapGL _ e⟩
  have hα' : ∀ δ ∈ K, ∃ γ ∈ H', glZ A h₁ * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * glZ A h₁ := fun δ ⟨γ, hγ, e⟩ =>
    ⟨γ, hγ, map_intMatrixToGL_mul_mapGL _ e⟩
  have hinvK : ∀ δ ∈ K, ∀ τ : ℍ,
      UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂) (δ • τ) =
      UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂) τ := by
    rintro δ ⟨γ, hγ, e⟩ τ
    refine petersson_smul_eq_of_slash_eq (hf _ (hK0 ⟨γ, hγ, e⟩)) ?_ τ
    rw [← SlashAction.slash_mul,
      map_intMatrixToGL_mul_mapGL _ (adjugate_mul_eq_of_mul_eq hp.ne_zero hdet e),
      SlashAction.slash_mul, hg _ (hH'0 hγ)]
  have hinvH' : ∀ γ ∈ H', ∀ τ : ℍ,
      UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g (γ • τ) =
      UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g τ := by
    intro γ hγ τ
    obtain ⟨δ, hδ, e⟩ := exists_mul_eq_of_mem_adjoinNegOne hp.ne_zero hdet hγ
    refine petersson_smul_eq_of_slash_eq ?_ (hg _ (hH'0 hγ)) τ
    rw [← SlashAction.slash_mul, map_intMatrixToGL_mul_mapGL _ e, SlashAction.slash_mul,
      hf _ (adjoinNegOne_le_Gamma0 dvd_rfl hδ)]
  have htrans := setIntegral_gammaFundamentalSet_comp_smul hK1 hH'1 _ hα hα' hinvK
  have hpt : (fun τ =>
      UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂) (glZ A h₁ • τ)) =
      UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g := by
    funext τ
    rw [← petersson_slash_of_det_pos (hpos hdet h₁),
      slash_two_adjugate_slash A (by rw [hdet]; exact_mod_cast hp.pos)]
  rw [hpt] at htrans
  have hrel : H.relIndex K = H.relIndex H' := by
    have h1 := Subgroup.relIndex_mul_index hHK
    rw [index_eq_of_conj hK1 hH'1 _ hα hα'] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      (h1.trans (Subgroup.relIndex_mul_index hHH').symm)
  have h1pos : (0 : ℝ) < (GeneralLinearGroup.det (1 : GL (Fin 2) ℝ) : ℝ) := by simp
  have hi₁ : IntegrableOn (UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g)
      (gammaFundamentalSet H') := by
    simpa using integrableOn_petersson_slash f g (hpos hdet h₁) h1pos H'
  have hi₂ : IntegrableOn (UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂))
      (gammaFundamentalSet K) := by
    simpa using integrableOn_petersson_slash f g h1pos (hpos hdet' h₂) K
  rw [setIntegral_gammaFundamentalSet_of_le hHH' hH'1 hH1 hinvH' hi₁,
    setIntegral_gammaFundamentalSet_of_le hHK hK1 hH1 hinvK hi₂, htrans, hrel]

-- On the fundamental set of `H = ±Γ(p²N)`, for a prime `p` (`p ∣ N` included) and `j : ℕ`:
-- `∫_{D_H} petersson 2 (f ∣ !![1, j; 0, p]) g = ∫_{D_H} petersson 2 f (g ∣ diag(p, 1))`, as
-- `adj !![1, j; 0, p] = !![1, -j; 0, 1] diag(p, 1)` with `!![1, -j; 0, 1] ∈ Γ₀(N)`. This is the
-- `p ∣ N` analogue, for the representatives of `U_p`, of
-- `CuspForm.setIntegral_petersson_slash_eq_adjugate`.
include hp in
theorem setIntegral_petersson_heckeUpperMatrix [NeZero N] (j : ℕ) (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] heckeUpperMatrix p j) ⇑g τ =
      ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) τ := by
  have hU : (!![1, (j : ℤ); 0, (p : ℤ)]).det = p := by simp [det_fin_two_of]
  have hD : (!![(p : ℤ), 0; 0, 1]).det = p := by simp [det_fin_two_of]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hU0 : (!![1, (j : ℤ); 0, (p : ℤ)]).det ≠ 0 := by rw [hU]; exact hp0
  have hD0 : (!![(p : ℤ), 0; 0, 1]).det ≠ 0 := by rw [hD]; exact hp0
  let T : SL(2, ℤ) := ⟨!![1, -(j : ℤ); 0, 1], by simp [det_fin_two_of]⟩
  have hT0 : (T : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by simp
  have hTD : ((T : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1]).det ≠ 0 := by
    rw [det_mul, T.2, one_mul]; exact hD0
  have hUa : (!![1, (j : ℤ); 0, (p : ℤ)]).adjugate.det ≠ 0 := by
    rw [det_adjugate, Fintype.card_fin, pow_one]; exact hU0
  rw [show heckeUpperMatrix p j = glZ !![1, (j : ℤ); 0, (p : ℤ)] hU0 from Units.ext (by
      rw [coe_map_intMatrixToGL, val_heckeUpperMatrix_eq_map hp.ne_zero j]),
    show heckeDiagMatrix p = glZ !![(p : ℤ), 0; 0, 1] hD0 from Units.ext (by
      rw [coe_map_intMatrixToGL, val_heckeDiagMatrix_eq_map hp.ne_zero]),
    setIntegral_slash_eq_adjugate hp hU hU0 hUa,
    show glZ (!![1, (j : ℤ); 0, (p : ℤ)]).adjugate hUa =
      glZ ((T : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1]) hTD from Units.ext (by
      rw [coe_map_intMatrixToGL, coe_map_intMatrixToGL,
        Matrix.adjugate_fin_two_of_one_zero_eq_mul (p : ℤ) (j : ℤ)]),
    map_intMatrixToGL_mul hT0 hD0, map_intMatrixToGL_coe_eq_mapGL T hT0, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq g _
      (Subgroup.mem_map_of_mem _ (Gamma0_mem.2 (by simp [T])))]

end CuspForm

end
