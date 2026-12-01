/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.Petersson
public import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSetIndex
public import MathlibExt.NumberTheory.ModularForms.HeckeAdjointGroups
public import MathlibExt.NumberTheory.ModularForms.HeckeCosetRepsAdjugate

/-!
# Moving a slash across the Petersson product of weight-two cusp forms on `Γ₀(N)`

For a prime `p ∤ N`, an upper triangular integral `A` of determinant `p` and cusp forms `f, g` of
weight `2` on `Γ₀(N)`, the integrals of `petersson 2 (f ∣ A) g` and `petersson 2 f (g ∣ adj A)`
over the fundamental set of `Γ₀(N) ⊓ ±Γ(p²)` agree
(`CuspForm.setIntegral_petersson_slash_eq_adjugate`). This is the step of the self-adjointness of
the Hecke operators `T_p` that moves one coset representative across the pairing.

For the images `GeneralLinearGroup.map (Rat.castHom ℝ) (CuspForm.intMatrixToGL A h)` in
`GL(2, ℝ)` of integral matrices of nonzero determinant, `CuspForm.map_intMatrixToGL_mul`,
`CuspForm.map_intMatrixToGL_coe_eq_mapGL`, `CuspForm.det_map_intMatrixToGL` and
`CuspForm.map_intMatrixToGL_mul_mapGL` give products, elements of `SL(2, ℤ)`, determinants and
`A γ = δ A`; `CuspForm.adjugate_mul_eq_of_mul_eq` turns `A γ = δ A` into `adj(A) δ = γ adj(A)`.
-/

@[expose] public section

open MeasureTheory UpperHalfPlane Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups Pointwise

namespace CuspForm

variable {N p : ℕ}

-- The image in `GL(2, ℝ)` of an integral matrix of nonzero determinant.
local macro "glZ " A:term:max h:term:max : term =>
  `(GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL $A $h))

-- The image in `GL(2, ℝ)` of a product of integral matrices is the product of the images.
theorem map_intMatrixToGL_mul {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0)
    (hB : B.det ≠ 0) (hAB : (A * B).det ≠ 0) : glZ (A * B) hAB = glZ A hA * glZ B hB := by
  apply Units.ext
  rw [Units.val_mul, coe_map_intMatrixToGL, coe_map_intMatrixToGL, coe_map_intMatrixToGL]
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

-- The image in `GL(2, ℝ)` of `γ ∈ SL(2, ℤ)`, as an integral matrix, is `mapGL ℝ γ`.
theorem map_intMatrixToGL_coe_eq_mapGL (γ : SL(2, ℤ))
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0) :
    glZ (γ : Matrix (Fin 2) (Fin 2) ℤ) h = SpecialLinearGroup.mapGL ℝ γ := by
  apply Units.ext
  rw [coe_map_intMatrixToGL, SpecialLinearGroup.mapGL_coe_matrix]
  rfl

-- The determinant of the image in `GL(2, ℝ)` of an integral matrix `A` is `det A`.
theorem det_map_intMatrixToGL (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det ≠ 0) :
    (GeneralLinearGroup.det (glZ A h) : ℝ) = (A.det : ℝ) := by
  rw [GeneralLinearGroup.val_det_apply, coe_map_intMatrixToGL]
  exact (RingHom.map_det (Int.castRingHom ℝ) A).symm

-- From `A γ = δ A` over `ℤ`, for `γ, δ ∈ SL(2, ℤ)`, the same identity in `GL(2, ℝ)`.
theorem map_intMatrixToGL_mul_mapGL {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0)
    {γ δ : SL(2, ℤ)}
    (e : A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A) :
    glZ A hA * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * glZ A hA := by
  have hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by simp
  have hδ : (δ : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by simp
  have h1 : (A * (γ : Matrix (Fin 2) (Fin 2) ℤ)).det ≠ 0 := by
    rw [det_mul]; exact mul_ne_zero hA hγ
  have h2 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) * A).det ≠ 0 := by
    rw [det_mul]; exact mul_ne_zero hδ hA
  rw [← map_intMatrixToGL_coe_eq_mapGL γ hγ, ← map_intMatrixToGL_coe_eq_mapGL δ hδ,
    ← map_intMatrixToGL_mul hA hγ h1, ← map_intMatrixToGL_mul hδ hA h2]
  exact Units.ext (by rw [coe_map_intMatrixToGL, coe_map_intMatrixToGL, e])

-- `adj(A) δ = γ adj(A)` from `A γ = δ A`, for an integral `A` of determinant `p ≠ 0`, as
-- `adj(A) A = det(A) • 1`.
theorem adjugate_mul_eq_of_mul_eq {A : Matrix (Fin 2) (Fin 2) ℤ} (hp0 : p ≠ 0)
    (hdet : A.det = p) {γ δ : SL(2, ℤ)}
    (e : A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A) :
    A.adjugate * (δ : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * A.adjugate := by
  apply smul_right_injective (Matrix (Fin 2) (Fin 2) ℤ)
    (show A.det ≠ 0 by rw [hdet]; exact_mod_cast hp0)
  calc A.det • (A.adjugate * (δ : Matrix (Fin 2) (Fin 2) ℤ))
      = A.adjugate * (δ : Matrix (Fin 2) (Fin 2) ℤ) * (A * A.adjugate) := by
        rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    _ = A.adjugate * (A * (γ : Matrix (Fin 2) (Fin 2) ℤ)) * A.adjugate := by
        rw [e]; simp only [Matrix.mul_assoc]
    _ = A.det • ((γ : Matrix (Fin 2) (Fin 2) ℤ) * A.adjugate) := by
        rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

-- Slashing both factors of the pointwise weight-2 Petersson product by `b` with `det b > 0` moves
-- the point by `b`.
theorem petersson_slash_of_det_pos {b : GL (Fin 2) ℝ}
    (hb : (0 : ℝ) < (GeneralLinearGroup.det b : ℝ)) (F G : ℍ → ℂ) (τ : ℍ) :
    petersson 2 (F ∣[(2 : ℤ)] b) (G ∣[(2 : ℤ)] b) τ = petersson 2 F G (b • τ) := by
  rw [UpperHalfPlane.petersson_slash, UpperHalfPlane.σ, ite_eq_left hb]
  simp

-- `|F G| y² ≤ |F|² y² + |G|² y²`.
private lemma norm_petersson_le (F G : ℍ → ℂ) (τ : ℍ) :
    ‖petersson 2 F G τ‖ ≤ ‖petersson 2 F F τ‖ + ‖petersson 2 G G τ‖ := by
  simp only [UpperHalfPlane.petersson, norm_mul, Complex.norm_conj]
  have h3 := norm_nonneg ((τ.im : ℂ) ^ (2 : ℤ))
  nlinarith [mul_nonneg h3 (sq_nonneg (‖F τ‖ - ‖G τ‖))]

-- `petersson 2 (f ∣ b) (f ∣ b)` is bounded for a cusp form `f` on `Γ₀(N)` and `det b > 0`.
private lemma bdd_slash [NeZero N] (f : CuspForm (Gamma0 N) 2) {b : GL (Fin 2) ℝ}
    (hb : (0 : ℝ) < (GeneralLinearGroup.det b : ℝ)) :
    ∃ C, ∀ τ, ‖petersson 2 (⇑f ∣[(2 : ℤ)] b) (⇑f ∣[(2 : ℤ)] b) τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left 2 (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f f
  exact ⟨C, fun τ => by rw [petersson_slash_of_det_pos hb]; exact hC _⟩

private lemma continuous_slash (f : CuspForm (Gamma0 N) 2) (b : GL (Fin 2) ℝ) :
    Continuous (⇑f ∣[(2 : ℤ)] b) := by
  rw [← CuspForm.coe_translate f b]
  exact (CuspForm.translate f b).holo'.continuous

private lemma volume_gfs_ne_top (K : Subgroup SL(2, ℤ)) [K.FiniteIndex] :
    volume (gammaFundamentalSet K) ≠ ⊤ := by
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ K)
  unfold gammaFundamentalSet
  refine ne_top_of_le_ne_top ?_ (measure_iUnion_fintype_le volume _)
  refine ENNReal.sum_ne_top.2 fun q _ => ?_
  rw [measure_smul]
  exact ModularGroup.volume_fd_lt_top.ne

-- `petersson 2 (f ∣ b₁) (g ∣ b₂)` is integrable on the fundamental set of every finite-index
-- subgroup `K ≤ SL(2, ℤ)`, for `det bᵢ > 0`.
theorem integrableOn_petersson_slash [NeZero N] (f g : CuspForm (Gamma0 N) 2)
    {b₁ b₂ : GL (Fin 2) ℝ} (h₁ : (0 : ℝ) < (GeneralLinearGroup.det b₁ : ℝ))
    (h₂ : (0 : ℝ) < (GeneralLinearGroup.det b₂ : ℝ)) (K : Subgroup SL(2, ℤ)) [K.FiniteIndex] :
    IntegrableOn (petersson 2 (⇑f ∣[(2 : ℤ)] b₁) (⇑g ∣[(2 : ℤ)] b₂)) (gammaFundamentalSet K) := by
  obtain ⟨C₁, hC₁⟩ := bdd_slash f h₁
  obtain ⟨C₂, hC₂⟩ := bdd_slash g h₂
  exact Measure.integrableOn_of_bounded (volume_gfs_ne_top K)
    (UpperHalfPlane.petersson_continuous 2 (continuous_slash f b₁)
      (continuous_slash g b₂)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ =>
      (norm_petersson_le _ _ τ).trans (add_le_add (hC₁ τ) (hC₂ τ)))

private lemma one_det_pos : (0 : ℝ) < (GeneralLinearGroup.det (1 : GL (Fin 2) ℝ) : ℝ) := by
  simp

-- A cusp form on `Γ₀(N)` is invariant under `Γ₀(N)`.
private lemma slash_mapGL_eq (f : CuspForm (Gamma0 N) 2) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ⇑f ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ⇑f :=
  SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)

-- `petersson 2 F G` is invariant under `γ ∈ SL(2, ℤ)` when `F` and `G` are.
theorem petersson_smul_eq_of_slash_eq {F G : ℍ → ℂ} {γ : SL(2, ℤ)}
    (hF : F ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = F)
    (hG : G ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = G) (τ : ℍ) :
    petersson 2 F G (γ • τ) = petersson 2 F G τ := by
  have hdet : (0 : ℝ) < (GeneralLinearGroup.det (SpecialLinearGroup.mapGL ℝ γ) : ℝ) := by
    rw [GeneralLinearGroup.val_det_apply, SpecialLinearGroup.mapGL_coe_matrix,
      (SpecialLinearGroup.map (algebraMap ℤ ℝ) γ).2]
    exact one_pos
  rw [GammaFundamentalSet.smul_eq_mapGL_smul, ← petersson_slash_of_det_pos hdet, hF, hG]

-- `Γ(M²) ≤ Γ(M)`.
private lemma mem_Gamma_of_mem_Gamma_sq {M : ℕ} {γ : SL(2, ℤ)} (h : γ ∈ Gamma (M ^ 2)) :
    γ ∈ Gamma M := by
  have hd : (M : ℤ) ∣ ((M ^ 2 : ℕ) : ℤ) := by push_cast; exact dvd_pow_self _ two_ne_zero
  have key : ∀ a b : ℤ, (a : ZMod (M ^ 2)) = b → (a : ZMod M) = b := fun a b hab =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub a b M).2
      (hd.trans ((ZMod.intCast_eq_intCast_iff_dvd_sub a b (M ^ 2)).1 hab))
  rw [Gamma_mem] at h ⊢
  obtain ⟨h00, h01, h10, h11⟩ := h
  exact ⟨by simpa using key _ 1 (by simpa using h00), by simpa using key _ 0 (by simpa using h01),
    by simpa using key _ 0 (by simpa using h10), by simpa using key _ 1 (by simpa using h11)⟩

private lemma neg_one_mem_H' :
    (-1 : SL(2, ℤ)) ∈ Gamma0 N ⊓ (CongruenceSubgroup.Gamma p).adjoinNegOne :=
  ⟨Gamma0_mem.2 (by simp), (CongruenceSubgroup.Gamma p).neg_one_mem_adjoinNegOne⟩

variable (hp : p.Prime) (hpN : ¬ p ∣ N)
variable {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A 1 0 = 0) (hdet : A.det = p)

include hp hdet in
private lemma det_glZ_pos (h : A.det ≠ 0) :
    (0 : ℝ) < (GeneralLinearGroup.det (glZ A h) : ℝ) := by
  rw [det_map_intMatrixToGL, hdet]; exact_mod_cast hp.pos

include hp hdet in
private lemma det_glZ_adj_pos (h : A.adjugate.det ≠ 0) :
    (0 : ℝ) < (GeneralLinearGroup.det (glZ A.adjugate h) : ℝ) := by
  rw [det_map_intMatrixToGL, det_adjugate, Fintype.card_fin, pow_one, hdet]
  exact_mod_cast hp.pos

-- `petersson 2 (f ∣ A) g` is invariant under `Γ₀(N) ⊓ ±Γ(p)`.
include hA hdet hp hpN in
private lemma invariant_left (h₁ : A.det ≠ 0) (f g : CuspForm (Gamma0 N) 2) :
    ∀ γ ∈ Gamma0 N ⊓ (CongruenceSubgroup.Gamma p).adjoinNegOne, ∀ τ : ℍ,
      petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g (γ • τ) =
        petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g τ := by
  intro γ hγ τ
  obtain ⟨δ, hδ, e⟩ := exists_Gamma0_mul_eq hA hdet hp hpN hγ
  refine petersson_smul_eq_of_slash_eq ?_ (slash_mapGL_eq g hγ.1) τ
  rw [← SlashAction.slash_mul, map_intMatrixToGL_mul_mapGL _ e, SlashAction.slash_mul,
    slash_mapGL_eq f hδ]

-- `petersson 2 f (g ∣ adj A)` is invariant under the conjugate of `Γ₀(N) ⊓ ±Γ(p)` by `A`,
-- for an upper triangular integral `A` of determinant `p`, `p` a prime not dividing `N`.
include hA hdet hp hpN in
theorem petersson_slash_adjugate_smul_eq (h₂ : A.adjugate.det ≠ 0)
    (f g : CuspForm (Gamma0 N) 2) :
    ∀ δ ∈ conjByIntMatrix A (Gamma0 N ⊓ (CongruenceSubgroup.Gamma p).adjoinNegOne), ∀ τ : ℍ,
      petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂) (δ • τ) =
        petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂) τ := by
  rintro δ ⟨γ, hγ, e⟩ τ
  refine petersson_smul_eq_of_slash_eq
    (slash_mapGL_eq f (conjByIntMatrix_le_Gamma0 hA hdet hp hpN ⟨γ, hγ, e⟩)) ?_ τ
  rw [← SlashAction.slash_mul,
    map_intMatrixToGL_mul_mapGL _ (adjugate_mul_eq_of_mul_eq hp.ne_zero hdet e),
    SlashAction.slash_mul, slash_mapGL_eq g hγ.1]

include hA hdet hp hpN in
/-- **Moving one coset representative across the Petersson pairing.** Let `p` be a prime not
dividing `N`, let `A` be an upper triangular integral matrix of determinant `p`, and let `f, g` be
cusp forms of weight `2` on `Γ₀(N)`. With `H = Γ₀(N) ⊓ ±Γ(p²)` and `D_H = gammaFundamentalSet H`,

`∫_{D_H} petersson 2 (f ∣ A) g = ∫_{D_H} petersson 2 f (g ∣ adj A)`,

where `petersson 2 F G τ = conj (F τ) * G τ * (Im τ)²`, `∣` is the weight-2 slash by the images in
`GL(2, ℝ)` of `A` and of its adjugate `adj A`, and the integrals are for the hyperbolic measure on
`ℍ`. Both sides are `[Γ₀(N) ⊓ ±Γ(p) : H]` times integrals over the fundamental sets of
`Γ₀(N) ⊓ ±Γ(p)` and of its conjugate by `A`, which `τ ↦ A τ` relates.

This is the `Γ₀(N)`, weight-2 form of `⟨f ∣ α, g⟩ = ⟨f, g ∣ α⁻¹⟩` for `α ∈ GL₂(ℝ)⁺`: in weight
`2` the scalar `det A` acts trivially, so the slash by `adj A = (det A) A⁻¹` is the slash by `A⁻¹`.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Lemma 5.22
(p. 76) and the remark after it (p. 77), at level one. -/
theorem setIntegral_petersson_slash_eq_adjugate [NeZero N] (h₁ : A.det ≠ 0)
    (h₂ : A.adjugate.det ≠ 0) (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne),
        petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g τ =
      ∫ τ in gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne),
        petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂) τ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set H' := Gamma0 N ⊓ (CongruenceSubgroup.Gamma p).adjoinNegOne
  set H := Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne
  set K := conjByIntMatrix A H'
  have hHK : H ≤ K := le_conjByIntMatrix hA hdet hp hpN
  have hHH' : H ≤ H' := inf_le_inf_left _ fun γ hγ =>
    hγ.elim (fun h => Or.inl (mem_Gamma_of_mem_Gamma_sq h))
      (fun h => Or.inr (mem_Gamma_of_mem_Gamma_sq h))
  have : K.FiniteIndex := Subgroup.finiteIndex_of_le hHK
  have hK1 : (-1 : SL(2, ℤ)) ∈ K := neg_one_mem_conjByIntMatrix neg_one_mem_H'
  have hH1 : (-1 : SL(2, ℤ)) ∈ H := ⟨Gamma0_mem.2 (by simp), Subgroup.neg_one_mem_adjoinNegOne _⟩
  have hα : ∀ γ ∈ H', ∃ δ ∈ K, glZ A h₁ * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * glZ A h₁ := fun γ hγ => by
    obtain ⟨δ, -, e⟩ := exists_Gamma0_mul_eq hA hdet hp hpN hγ
    exact ⟨δ, ⟨γ, hγ, e⟩, map_intMatrixToGL_mul_mapGL _ e⟩
  have hα' : ∀ δ ∈ K, ∃ γ ∈ H', glZ A h₁ * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * glZ A h₁ := fun δ ⟨γ, hγ, e⟩ =>
    ⟨γ, hγ, map_intMatrixToGL_mul_mapGL _ e⟩
  have htrans := setIntegral_gammaFundamentalSet_comp_smul hK1 neg_one_mem_H' _ hα hα'
    (petersson_slash_adjugate_smul_eq hp hpN hA hdet h₂ f g)
  have hpt : (fun τ => petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂)
      (glZ A h₁ • τ)) = petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g := by
    funext τ
    rw [← petersson_slash_of_det_pos (det_glZ_pos hp hdet h₁),
      slash_two_adjugate_slash A (by rw [hdet]; exact_mod_cast hp.pos)]
  rw [hpt] at htrans
  have hrel : H.relIndex K = H.relIndex H' := by
    have h1 := Subgroup.relIndex_mul_index hHK
    rw [index_eq_of_conj hK1 neg_one_mem_H' _ hα hα'] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      (h1.trans (Subgroup.relIndex_mul_index hHH').symm)
  have hi₁ : IntegrableOn (petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g)
      (gammaFundamentalSet H') := by
    simpa using integrableOn_petersson_slash f g (det_glZ_pos hp hdet h₁) one_det_pos H'
  have hi₂ : IntegrableOn (petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂))
      (gammaFundamentalSet K) := by
    simpa using integrableOn_petersson_slash f g one_det_pos
      (det_glZ_adj_pos hp hdet h₂) K
  rw [setIntegral_gammaFundamentalSet_of_le hHH' neg_one_mem_H' hH1
      (invariant_left hp hpN hA hdet h₁ f g) hi₁,
    setIntegral_gammaFundamentalSet_of_le hHK hK1 hH1
      (petersson_slash_adjugate_smul_eq hp hpN hA hdet h₂ f g) hi₂, htrans, hrel]

end CuspForm
