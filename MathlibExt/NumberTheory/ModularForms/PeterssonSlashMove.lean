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
the Hecke operators `T_p` that moves one coset representative across the pairing, and the case
`H = Γ₀(N) ⊓ ±Γ(p²) ≤ H' = Γ₀(N) ⊓ ±Γ(p)` of
`CuspForm.setIntegral_petersson_slash_eq_adjugate_of_le`.

For the integral matrix $A$ above, the weight-two slash actions of its adjugate and inverse agree:
$\operatorname{adj}(A)=(\det A)A^{-1}$, and scalar matrices act trivially.

Source: J. S. Milne, *Modular Functions and Modular Forms*, v1.31 (2017), Lemma 5.22 and the
remark following it, pp. 76–77, for moving a slash across the level-one Petersson pairing
using a common finite-index subgroup. The positive-determinant rational matrices used here have
such a subgroup. The weight-two adjugate identity for $\Gamma_0(N)$ is derived here.

`CuspForm.map_intMatrixToGL_mul`, `CuspForm.map_intMatrixToGL_coe_eq_mapGL`,
`CuspForm.det_map_intMatrixToGL` and `CuspForm.map_intMatrixToGL_mul_mapGL` describe the images in
`GL(2, ℝ)` of integral matrices of nonzero determinant;
`Matrix.SpecialLinearGroup.adjugate_mul_eq_of_mul_eq` turns `A γ = δ A` into `adj(A) δ = γ adj(A)`.
-/

@[expose] public section

open MeasureTheory UpperHalfPlane Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups Pointwise

-- For `γ, δ ∈ SL(n, R)` and any square matrix `A` over a commutative ring, `A γ = δ A` implies
-- `adj(A) δ = γ adj(A)`.
theorem Matrix.SpecialLinearGroup.adjugate_mul_eq_of_mul_eq {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] {A : Matrix n n R} {γ δ : SpecialLinearGroup n R}
    (e : A * (γ : Matrix n n R) = (δ : Matrix n n R) * A) :
    A.adjugate * (δ : Matrix n n R) = (γ : Matrix n n R) * A.adjugate := by
  have h := congrArg Matrix.adjugate e
  rw [adjugate_mul_distrib, adjugate_mul_distrib, ← SpecialLinearGroup.coe_inv,
    ← SpecialLinearGroup.coe_inv] at h
  calc A.adjugate * (δ : Matrix n n R)
      = (γ : Matrix n n R) * (((γ⁻¹ : SpecialLinearGroup n R) : Matrix n n R) * A.adjugate) *
          (δ : Matrix n n R) := by
        rw [← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
          SpecialLinearGroup.coe_one, Matrix.one_mul]
    _ = (γ : Matrix n n R) * A.adjugate := by
        rw [h, Matrix.mul_assoc, Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
          SpecialLinearGroup.coe_one, Matrix.mul_one]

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
  have h1 : (A * (γ : Matrix (Fin 2) (Fin 2) ℤ)).det ≠ 0 := by simp [det_mul, hA]
  have h2 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) * A).det ≠ 0 := by simp [det_mul, hA]
  rw [← map_intMatrixToGL_coe_eq_mapGL γ hγ, ← map_intMatrixToGL_coe_eq_mapGL δ hδ,
    ← map_intMatrixToGL_mul hA hγ h1, ← map_intMatrixToGL_mul hδ hA h2]
  exact Units.ext (by rw [coe_map_intMatrixToGL, coe_map_intMatrixToGL, e])

-- Slashing both factors of the pointwise weight-2 Petersson product by `b` with `det b > 0` moves
-- the point by `b`.
theorem _root_.UpperHalfPlane.petersson_slash_of_det_pos {b : GL (Fin 2) ℝ}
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

-- `petersson 2 (f ∣ b₁) (g ∣ b₂)` is integrable on the fundamental set of every finite-index
-- subgroup `K ≤ SL(2, ℤ)`, for `det bᵢ > 0`.
theorem integrableOn_petersson_slash [NeZero N] (f g : CuspForm (Gamma0 N) 2)
    {b₁ b₂ : GL (Fin 2) ℝ} (h₁ : (0 : ℝ) < (GeneralLinearGroup.det b₁ : ℝ))
    (h₂ : (0 : ℝ) < (GeneralLinearGroup.det b₂ : ℝ)) (K : Subgroup SL(2, ℤ)) [K.FiniteIndex] :
    IntegrableOn (petersson 2 (⇑f ∣[(2 : ℤ)] b₁) (⇑g ∣[(2 : ℤ)] b₂)) (gammaFundamentalSet K) := by
  obtain ⟨C₁, hC₁⟩ := bdd_slash f h₁
  obtain ⟨C₂, hC₂⟩ := bdd_slash g h₂
  exact Measure.integrableOn_of_bounded
    (GammaFundamentalSet.volume_gammaFundamentalSet_lt_top K).ne
    (UpperHalfPlane.petersson_continuous 2 (continuous_slash f b₁)
      (continuous_slash g b₂)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ =>
      (norm_petersson_le _ _ τ).trans (add_le_add (hC₁ τ) (hC₂ τ)))

private lemma one_det_pos : (0 : ℝ) < (GeneralLinearGroup.det (1 : GL (Fin 2) ℝ) : ℝ) := by
  simp

-- `petersson 2 F G` is invariant under `γ ∈ SL(2, ℤ)` when `F` and `G` are, by Mathlib's
-- `UpperHalfPlane.petersson_slash_SL`.
private lemma petersson_smul_eq_of_mem (F G : ℍ → ℂ) {γ : SL(2, ℤ)}
    (hF : F ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = F)
    (hG : G ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = G) (τ : ℍ) :
    petersson 2 F G (γ • τ) = petersson 2 F G τ := by
  rw [← UpperHalfPlane.petersson_slash_SL, ModularForm.SL_slash, ModularForm.SL_slash]
  exact congrArg (fun φ => φ τ) (congrArg₂ (petersson 2) hF hG)

private lemma det_glZ_pos_of_pos {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det) :
    (0 : ℝ) < (GeneralLinearGroup.det (glZ A hdet.ne') : ℝ) := by
  rw [det_map_intMatrixToGL]; exact_mod_cast hdet

-- `petersson 2 f (g ∣ adj A)` is invariant under `conjGL H' α⁻¹` if `H'` and it lie in `Γ₀(N)`.
theorem petersson_slash_adjugate_smul_eq_of_le {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : A.det ≠ 0) {H' : Subgroup SL(2, ℤ)} (hH' : H' ≤ Gamma0 N)
    (hK : conjGL H' (glZ A h₁)⁻¹ ≤ Gamma0 N) (f g : CuspForm (Gamma0 N) 2) :
    ∀ δ ∈ conjGL H' (glZ A h₁)⁻¹, ∀ τ : ℍ,
      petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate
        (by rw [det_adjugate, Fintype.card_fin, pow_one]; exact h₁)) (δ • τ) =
        petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate
          (by rw [det_adjugate, Fintype.card_fin, pow_one]; exact h₁)) τ := by
  intro δ hδ τ
  obtain ⟨γ, hγ, e⟩ := (mem_conjGL_inv_iff rfl).1 hδ
  refine petersson_smul_eq_of_mem _ _
    (SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ (hK hδ))) ?_ τ
  rw [← SlashAction.slash_mul,
    map_intMatrixToGL_mul_mapGL _ (SpecialLinearGroup.adjugate_mul_eq_of_mul_eq e),
    SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq g _
      (Subgroup.mem_map_of_mem _ (hH' hγ))]

/-- **Moving a slash across the Petersson pairing, for general subgroups.** Let `A` be an integral
matrix of positive determinant, with image `α` in `GL(2, ℝ)`, and let `H ≤ H'` be subgroups of
`SL(2, ℤ)` with `-1 ∈ H`, `H` of finite index, such that `H ≤ conjGL H' α⁻¹` (the conjugate of
`H'` by `A`), `H'` and `conjGL H' α⁻¹` lie in `Γ₀(N)`, and every `γ ∈ H'` has `A γ = δ A` for some
`δ ∈ SL(2, ℤ)`. Then for cusp forms `f, g` of weight `2` on `Γ₀(N)`, the integrals over
`gammaFundamentalSet H` of `petersson 2 (f ∣ A) g` and `petersson 2 f (g ∣ adj A)` agree, where
`petersson 2 F G τ = conj (F τ) * G τ * (Im τ)²`, `∣` is the weight-2 slash by `α` and by the
image of `adj A` in `GL(2, ℝ)`, and the integrals are for the hyperbolic measure `dx dy / y²` on
`ℍ`.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Lemma 5.22
(p. 76) and the remark after it (p. 77), at level one; this form, for subgroups `H ≤ H'` of
`SL(2, ℤ)` in `Γ₀(N)`, is derived here. No source cited here states this step. -/
theorem setIntegral_petersson_slash_eq_adjugate_of_le [NeZero N]
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    {H H' : Subgroup SL(2, ℤ)} [H.FiniteIndex] (hHH' : H ≤ H')
    (hHK : H ≤ conjGL H' (glZ A hdet.ne')⁻¹) (hH' : H' ≤ Gamma0 N)
    (hK : conjGL H' (glZ A hdet.ne')⁻¹ ≤ Gamma0 N) (hH1 : (-1 : SL(2, ℤ)) ∈ H)
    (hA : ∀ γ ∈ H', ∃ δ : SL(2, ℤ),
      A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A)
    (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet H, petersson 2 (⇑f ∣[(2 : ℤ)] glZ A hdet.ne') ⇑g τ =
      ∫ τ in gammaFundamentalSet H,
        petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate
          (by rw [det_adjugate, Fintype.card_fin, pow_one]; exact hdet.ne')) τ := by
  have h₁ : A.det ≠ 0 := hdet.ne'
  have h₂ : A.adjugate.det ≠ 0 := by rw [det_adjugate, Fintype.card_fin, pow_one]; exact h₁
  have hH'1 := hHH' hH1
  set K := conjGL H' (glZ A h₁)⁻¹
  have : H'.FiniteIndex := Subgroup.finiteIndex_of_le hHH'
  have : K.FiniteIndex := Subgroup.finiteIndex_of_le hHK
  have hK1 : (-1 : SL(2, ℤ)) ∈ K := neg_one_mem_conjGL hH'1 _
  have hα : ∀ γ ∈ H', ∃ δ ∈ K, glZ A h₁ * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * glZ A h₁ := fun γ hγ => by
    obtain ⟨δ, e⟩ := hA γ hγ
    exact ⟨δ, (mem_conjGL_inv_iff rfl).2 ⟨γ, hγ, e⟩, map_intMatrixToGL_mul_mapGL _ e⟩
  have hα' : ∀ δ ∈ K, ∃ γ ∈ H', glZ A h₁ * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * glZ A h₁ := fun δ hδ => by
    obtain ⟨γ, hγ, e⟩ := (mem_conjGL_inv_iff rfl).1 hδ
    exact ⟨γ, hγ, map_intMatrixToGL_mul_mapGL _ e⟩
  have hinvR := petersson_slash_adjugate_smul_eq_of_le h₁ hH' hK f g
  have hinvL : ∀ γ ∈ H', ∀ τ : ℍ,
      petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g (γ • τ) =
        petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g τ := by
    intro γ hγ τ
    obtain ⟨δ, e⟩ := hA γ hγ
    have hδ : δ ∈ Gamma0 N := hK ((mem_conjGL_inv_iff rfl).2 ⟨γ, hγ, e⟩)
    refine petersson_smul_eq_of_mem _ _ ?_
      (SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ (hH' hγ))) τ
    rw [← SlashAction.slash_mul, map_intMatrixToGL_mul_mapGL _ e, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hδ)]
  have htrans := setIntegral_gammaFundamentalSet_comp_smul hK1 hH'1 _ hα hα' hinvR
  have hpt : (fun τ => petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂)
      (glZ A h₁ • τ)) = petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g := by
    funext τ
    rw [← petersson_slash_of_det_pos (det_glZ_pos_of_pos hdet), slash_two_adjugate_slash A hdet]
  rw [hpt] at htrans
  have hrel : H.relIndex K = H.relIndex H' := by
    have h1 := Subgroup.relIndex_mul_index hHK
    rw [index_eq_of_conj hK1 hH'1 _ hα hα'] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      (h1.trans (Subgroup.relIndex_mul_index hHH').symm)
  have hi₁ : IntegrableOn (petersson 2 (⇑f ∣[(2 : ℤ)] glZ A h₁) ⇑g)
      (gammaFundamentalSet H') := by
    simpa using integrableOn_petersson_slash f g (det_glZ_pos_of_pos hdet) one_det_pos H'
  have hi₂ : IntegrableOn (petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate h₂))
      (gammaFundamentalSet K) := by
    simpa using integrableOn_petersson_slash f g one_det_pos (by
      rw [det_map_intMatrixToGL, det_adjugate, Fintype.card_fin, pow_one]; exact_mod_cast hdet) K
  rw [setIntegral_gammaFundamentalSet_of_le hHH' hH'1 hH1 hinvL hi₁,
    setIntegral_gammaFundamentalSet_of_le hHK hK1 hH1 hinvR hi₂, htrans, hrel]

variable (hp : p.Prime) (hpN : ¬ p ∣ N)
variable {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A 1 0 = 0) (hdet : A.det = p)

include hA hdet hp hpN in
/-- **Moving one coset representative across the Petersson pairing.** Let `p` be a prime not
dividing `N`, let `A` be an upper triangular integral matrix of determinant `p`, and let `f, g` be
cusp forms of weight `2` on `Γ₀(N)`. With `H = Γ₀(N) ⊓ ±Γ(p²)` and `D_H = gammaFundamentalSet H`,

`∫_{D_H} petersson 2 (f ∣ A) g = ∫_{D_H} petersson 2 f (g ∣ adj A)`,

where `petersson 2 F G τ = conj (F τ) * G τ * (Im τ)²`, `∣` is the weight-2 slash by the images in
`GL(2, ℝ)` of `A` and of its adjugate `adj A`, and the integrals are for the hyperbolic measure
`dx dy / y²` on `ℍ`.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Lemma 5.22
(p. 76) and the remark after it (p. 77), at level one; the `Γ₀(N)` case is derived here. No
source cited here states this step. -/
theorem setIntegral_petersson_slash_eq_adjugate [NeZero N] (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne),
        petersson 2 (⇑f ∣[(2 : ℤ)] glZ A (by rw [hdet]; exact_mod_cast hp.ne_zero)) ⇑g τ =
      ∫ τ in gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne),
        petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] glZ A.adjugate
          (by rw [det_adjugate, Fintype.card_fin, pow_one, hdet]; exact_mod_cast hp.ne_zero))
          τ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hHH' : Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne ≤
      Gamma0 N ⊓ (CongruenceSubgroup.Gamma p).adjoinNegOne :=
    inf_le_inf_left _ (by rw [sq]; exact adjoinNegOne_Gamma_mul_le)
  exact setIntegral_petersson_slash_eq_adjugate_of_le (by rw [hdet]; exact_mod_cast hp.pos) hHH'
    (le_conjGL_inv rfl hA hdet hp hpN) inf_le_left
    (conjGL_inv_le_Gamma0 rfl hA hdet hp hpN)
    ⟨Gamma0_mem.2 (by simp), Subgroup.neg_one_mem_adjoinNegOne _⟩
    (fun _ hγ => (exists_Gamma0_mul_eq hA hdet hp hpN hγ).imp fun _ h => h.2) f g

end CuspForm
