/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.PeterssonSesquilinear
public import MathlibExt.NumberTheory.ModularForms.PeterssonSlashMove

/-!
# Self-adjointness of the Hecke operators `T_p`, `p ∤ N`, on `S₂(Γ₀(N))`

For a prime `p` not dividing `N` and cusp forms `f, g` of weight `2` on `Γ₀(N)`,
`⟨T_p f, g⟩ = ⟨f, T_p g⟩` for the Petersson pairing (`CuspForm.petersson_heckeTLin`).

On the fundamental set of `H = Γ₀(N) ⊓ ±Γ(p²)`, each representative of `T_p` moves across the
pairing as its adjugate (`CuspForm.setIntegral_petersson_slash_eq_adjugate`). The adjugates give
`p` copies of the integral for `diag(p, 1)` and one for `diag(1, p)`, which agree.

The proof follows Milne's level-one argument (*Modular Functions and Modular Forms*, v1.31,
Lemma 5.22, Theorem 5.23 and Lemma 5.24), adapted to `Γ₀(N)`. Write `H = Γ₀(N) ⊓ ±Γ(p²)`. On
the fundamental set of `H`, each slash moves across the pairing as the slash by the adjugate, via
the fundamental sets of `Γ₀(N) ⊓ ±Γ(p)` and its conjugate. The adjugates turn
`[Γ₀(N) : H] • ⟨T_p f, g⟩` into `p + 1` copies of one integral over the fundamental set of `H`, and
`[Γ₀(N) : H] • ⟨T_p g, f⟩` into `p + 1` copies of its conjugate; conjugate symmetry and cancelling
the nonzero index `[Γ₀(N) : H]` give the identity.
-/

@[expose] public section

open MeasureTheory UpperHalfPlane Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups Pointwise

namespace CuspForm

variable {N p : ℕ}

-- The image in `GL(2, ℝ)` of an integral matrix of nonzero determinant.
local macro "glZ " A:term:max h:term:max : term =>
  `(GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL $A $h))

private lemma glZ_congr {A B : Matrix (Fin 2) (Fin 2) ℤ} (e : A = B) (hA : A.det ≠ 0)
    (hB : B.det ≠ 0) : glZ A hA = glZ B hB :=
  Units.ext (by rw [coe_map_intMatrixToGL, coe_map_intMatrixToGL, e])

private lemma det_coe_ne_zero (γ : SL(2, ℤ)) : (γ : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by
  simp

private lemma neg_one_mem_Gamma0' : (-1 : SL(2, ℤ)) ∈ Gamma0 N :=
  Gamma0_mem.2 (by simp)

private lemma neg_one_mem_H :
    (-1 : SL(2, ℤ)) ∈ Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne :=
  ⟨neg_one_mem_Gamma0', Subgroup.neg_one_mem_adjoinNegOne _⟩

-- `petersson 2 (f ∣ b) g` is integrable on the fundamental set of every finite-index subgroup
-- `K ≤ SL(2, ℤ)`, for `det b > 0`.
private lemma intL [NeZero N] (f g : CuspForm (Gamma0 N) 2) {b : GL (Fin 2) ℝ}
    (h : (0 : ℝ) < (GeneralLinearGroup.det b : ℝ)) (K : Subgroup SL(2, ℤ)) [K.FiniteIndex] :
    IntegrableOn (UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] b) ⇑g) (gammaFundamentalSet K) := by
  simpa using integrableOn_petersson_slash f g h
    (show (0 : ℝ) < (GeneralLinearGroup.det (1 : GL (Fin 2) ℝ) : ℝ) by simp) K

variable (hp : p.Prime) (hpN : ¬ p ∣ N)

include hp in
private lemma neZero_p : NeZero p := ⟨hp.ne_zero⟩

variable {A : Matrix (Fin 2) (Fin 2) ℤ}

include hp in
private lemma det_ne_zero (hdet : A.det = p) : A.det ≠ 0 := by
  rw [hdet]; exact_mod_cast hp.ne_zero

include hp in
private lemma det_adj_ne_zero (hdet : A.det = p) : A.adjugate.det ≠ 0 := by
  rw [det_adjugate, Fintype.card_fin, pow_one]; exact det_ne_zero hp hdet

include hp in
private lemma det_glZ_pos (hdet : A.det = p) :
    (0 : ℝ) < (GeneralLinearGroup.det (glZ A (det_ne_zero hp hdet)) : ℝ) := by
  rw [det_map_intMatrixToGL, hdet]; exact_mod_cast hp.pos

-- The integral matrices `!![1, j; 0, p]`, `diag(p, 1)` and `diag(1, p)`.
private abbrev upperInt (p j : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, (j : ℤ); 0, (p : ℤ)]
private abbrev diagInt (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![(p : ℤ), 0; 0, 1]
private abbrev diagInt' (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, (p : ℤ)]

private lemma det_upperInt (p j : ℕ) : (upperInt p j).det = p := by simp [det_fin_two_of]
private lemma det_diagInt (p : ℕ) : (diagInt p).det = p := by simp [det_fin_two_of]
private lemma det_diagInt' (p : ℕ) : (diagInt' p).det = p := by simp [det_fin_two_of]

private lemma adjugate_diagInt' (p : ℕ) : (diagInt' p).adjugate = diagInt p := by
  rw [adjugate_fin_two]
  ext i k
  fin_cases i <;> fin_cases k <;> simp

private lemma adjugate_diagInt (p : ℕ) : (diagInt p).adjugate = diagInt' p := by
  rw [adjugate_fin_two_of, neg_zero]

include hp in
private lemma heckeUpperMatrix_eq (j : ℕ) :
    heckeUpperMatrix p j = glZ (upperInt p j) (det_ne_zero hp (det_upperInt p j)) := by
  apply Units.ext
  rw [coe_map_intMatrixToGL, val_heckeUpperMatrix_eq_map hp.ne_zero j]

include hp in
private lemma heckeDiagMatrix_eq :
    heckeDiagMatrix p = glZ (diagInt p) (det_ne_zero hp (det_diagInt p)) := by
  apply Units.ext
  rw [coe_map_intMatrixToGL, val_heckeDiagMatrix_eq_map hp.ne_zero]

-- `G ∣ adj !![1, j; 0, p] = G ∣ diag(p, 1)` for `G` invariant under `Γ₀(N)`.
include hp in
private lemma slash_adjugate_upperInt (g : CuspForm (Gamma0 N) 2) (j : ℕ) :
    ⇑g ∣[(2 : ℤ)] glZ (upperInt p j).adjugate (det_adj_ne_zero hp (det_upperInt p j)) =
      ⇑g ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p)) := by
  let T : SL(2, ℤ) := ⟨!![1, -(j : ℤ); 0, 1], by simp [det_fin_two_of]⟩
  have hT : T ∈ Gamma0 N := Gamma0_mem.2 (by simp [T])
  have hTD : ((T : Matrix (Fin 2) (Fin 2) ℤ) * diagInt p).det ≠ 0 := by
    rw [det_mul, T.2, one_mul]; exact det_ne_zero hp (det_diagInt p)
  rw [glZ_congr (adjugate_fin_two_of_one_zero_eq_mul (p : ℤ) (j : ℤ)) _ hTD,
    map_intMatrixToGL_mul (det_coe_ne_zero T)
    (det_ne_zero hp (det_diagInt p)), map_intMatrixToGL_coe_eq_mapGL T (det_coe_ne_zero T),
    SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq g _
      (Subgroup.mem_map_of_mem _ hT)]

-- For a prime `p ∤ N`, `∫_{D_H} petersson f (g ∣ diag(1, p)) =
-- ∫_{D_H} petersson f (g ∣ diag(p, 1))`, from `diag(p, 1) γ' = γ diag(1, p)` with
-- `γ, γ' ∈ Γ₀(N)`; `γ'` normalizes `H`.
include hp hpN in
private lemma setIntegral_diag_eq [NeZero N] (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne),
        UpperHalfPlane.petersson 2 ⇑f
          (⇑g ∣[(2 : ℤ)] glZ (diagInt' p) (det_ne_zero hp (det_diagInt' p))) τ =
      ∫ τ in gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne),
        UpperHalfPlane.petersson 2 ⇑f
          (⇑g ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p))) τ := by
  have := neZero_p hp
  -- `diag(p, 1) γ' = γ diag(1, p)` with `γ, γ' ∈ Γ₀(N)`, from main's `mem_doubleCoset_diag_iff`
  -- and `mem_intSet_mul_iff`.
  obtain ⟨γ, hγ, g₂, hg₂, hy⟩ :=
    (mem_intSet_mul_iff (Gamma0 N) !![1, 0; 0, (p : ℤ)] !![(p : ℤ), 0; 0, 1]).1
      ((mem_doubleCoset_diag_iff hp hpN !![(p : ℤ), 0; 0, 1]).2
        ⟨by simp [Matrix.det_fin_two_of], by simp⟩)
  obtain ⟨γ', hγ', e⟩ : ∃ γ' ∈ Gamma0 N, diagInt p * (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * diagInt' p := by
    refine ⟨g₂⁻¹, (Gamma0 N).inv_mem hg₂, ?_⟩
    have hinv : (g₂ : Matrix (Fin 2) (Fin 2) ℤ) *
        ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
      congrArg Subtype.val (mul_inv_cancel g₂)
    change !![(p : ℤ), 0; 0, 1] * _ = _ * !![1, 0; 0, (p : ℤ)]
    rw [hy, Matrix.mul_assoc _ (g₂ : Matrix (Fin 2) (Fin 2) ℤ), hinv, Matrix.mul_one]
  set H := Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne
  set D := glZ (diagInt p) (det_ne_zero hp (det_diagInt p))
  set Δ := glZ (diagInt' p) (det_ne_zero hp (det_diagInt' p))
  have hDγ' : ((diagInt p) * (γ' : Matrix (Fin 2) (Fin 2) ℤ)).det ≠ 0 := by
    rw [det_mul, γ'.2, mul_one]; exact det_ne_zero hp (det_diagInt p)
  have hγΔ : ((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagInt' p).det ≠ 0 := by
    rw [det_mul, γ.2, one_mul]; exact det_ne_zero hp (det_diagInt' p)
  have hGL : D * SpecialLinearGroup.mapGL ℝ γ' = SpecialLinearGroup.mapGL ℝ γ * Δ := by
    rw [← map_intMatrixToGL_coe_eq_mapGL γ' (det_coe_ne_zero γ'),
      ← map_intMatrixToGL_coe_eq_mapGL γ (det_coe_ne_zero γ),
      ← map_intMatrixToGL_mul _ _ hDγ', ← map_intMatrixToGL_mul _ _ hγΔ]
    exact glZ_congr e hDγ' hγΔ
  have hslash : ⇑g ∣[(2 : ℤ)] Δ = (⇑g ∣[(2 : ℤ)] D) ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ' := by
    rw [← SlashAction.slash_mul, hGL, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ hγ)]
  have hdet : (0 : ℝ) < (GeneralLinearGroup.det (SpecialLinearGroup.mapGL ℝ γ') : ℝ) := by
    rw [SpecialLinearGroup.det_mapGL, Units.val_one]
    exact one_pos
  have hpt : (fun τ => UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] D)
      (SpecialLinearGroup.mapGL ℝ γ' • τ)) = UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] Δ) := by
    funext τ
    rw [← petersson_slash_of_det_pos hdet,
      SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ'), hslash]
  have hN2 : ((CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne).Normal := inferInstance
  have hmem : ∀ γ₀ ∈ H, γ' * γ₀ * γ'⁻¹ ∈ H := fun γ₀ h =>
    ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hγ' h.1) (Subgroup.inv_mem _ hγ'),
      hN2.conj_mem γ₀ h.2 γ'⟩
  have hmem' : ∀ δ ∈ H, γ'⁻¹ * δ * γ'⁻¹⁻¹ ∈ H := fun δ h =>
    ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hγ') h.1)
      (by rw [inv_inv]; exact hγ'), hN2.conj_mem δ h.2 γ'⁻¹⟩
  have hinv : ∀ δ ∈ H, ∀ τ : ℍ, UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] D) (δ • τ) =
      UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] D) τ := by
    intro δ hδ τ
    have h := petersson_slash_adjugate_smul_eq_of_le (A := diagInt' p)
      (det_ne_zero hp (det_diagInt' p)) inf_le_left
      (conjGL_inv_le_Gamma0 rfl (by simp) (det_diagInt' p) hp hpN) f g δ
      (le_conjGL_inv rfl (by simp) (det_diagInt' p) hp hpN hδ) τ
    rwa [glZ_congr (adjugate_diagInt' p) _ (det_ne_zero hp (det_diagInt p))] at h
  rw [setIntegral_gammaFundamentalSet_comp_smul neg_one_mem_H neg_one_mem_H
    (SpecialLinearGroup.mapGL ℝ γ')
    (fun γ₀ h => ⟨_, hmem γ₀ h, by simp [map_mul, mul_assoc]⟩)
    (fun δ h => ⟨_, hmem' δ h, by simp [map_mul, mul_assoc]⟩) hinv, hpt]

-- `∫_{D_H} petersson (T_p f) g = (p + 1) • ∫_{D_H} petersson f (g ∣ diag(p, 1))`.
include hp hpN in
private lemma setIntegral_heckeTLin [NeZero N] (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne),
        UpperHalfPlane.petersson 2 ⇑(heckeTLin 2 hp hpN f) ⇑g τ =
      (p + 1) •
        ∫ τ in gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne),
        UpperHalfPlane.petersson 2 ⇑f
          (⇑g ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p))) τ := by
  have := neZero_p hp
  set S := gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne)
  have hT : (⇑(heckeTLin 2 hp hpN f) : ℍ → ℂ) = (∑ j ∈ Finset.range p,
      ⇑f ∣[(2 : ℤ)] glZ (upperInt p j) (det_ne_zero hp (det_upperInt p j))) +
      ⇑f ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p)) := by
    rw [coe_heckeTLin_apply, ModularForm.heckeT_def, heckeDiagMatrix_eq hp]
    simp only [heckeUpperMatrix_eq hp]
  have hpt : UpperHalfPlane.petersson 2 ⇑(heckeTLin 2 hp hpN f) ⇑g = fun τ =>
      ∑ j ∈ Finset.range p, UpperHalfPlane.petersson 2
        (⇑f ∣[(2 : ℤ)] glZ (upperInt p j) (det_ne_zero hp (det_upperInt p j))) ⇑g τ +
      UpperHalfPlane.petersson 2
        (⇑f ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p))) ⇑g τ := by
    funext τ
    rw [hT]
    simp only [UpperHalfPlane.petersson, Pi.add_apply, Finset.sum_apply, map_add, map_sum,
      add_mul, Finset.sum_mul]
  rw [hpt, integral_add (integrable_finsetSum _ fun j _ => intL f g
      (det_glZ_pos hp (det_upperInt p j)) _)
      (intL f g (det_glZ_pos hp (det_diagInt p)) _),
    integral_finsetSum _ fun j _ => intL f g
      (det_glZ_pos hp (det_upperInt p j)) _]
  have hup : ∀ j ∈ Finset.range p, ∫ τ in S, UpperHalfPlane.petersson 2
      (⇑f ∣[(2 : ℤ)] glZ (upperInt p j) (det_ne_zero hp (det_upperInt p j))) ⇑g τ =
      ∫ τ in S, UpperHalfPlane.petersson 2 ⇑f
        (⇑g ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p))) τ := fun j _ => by
    rw [setIntegral_petersson_slash_eq_adjugate hp hpN (by simp) (det_upperInt p j),
      slash_adjugate_upperInt hp g j]
  have hdiag : ∫ τ in S, UpperHalfPlane.petersson 2
      (⇑f ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p))) ⇑g τ =
      ∫ τ in S, UpperHalfPlane.petersson 2 ⇑f
        (⇑g ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p))) τ := by
    rw [setIntegral_petersson_slash_eq_adjugate hp hpN (by simp) (det_diagInt p),
      glZ_congr (adjugate_diagInt p) _ (det_ne_zero hp (det_diagInt' p)),
      setIntegral_diag_eq hp hpN]
  rw [Finset.sum_congr rfl hup, hdiag, Finset.sum_const, Finset.card_range, succ_nsmul]

/-- **The Hecke operators `T_p`, `p ∤ N`, are self-adjoint for the Petersson product on
`S₂(Γ₀(N))`.** Let `N ≥ 1`, let `p` be a prime with `p ∤ N`, and let `f, g` be cusp forms of
weight `2` on `Γ₀(N)`. Then

$$\langle T_p f, g \rangle = \langle f, T_p g \rangle$$

for the Petersson pairing `⟨f, g⟩ = ∫_{Γ₀(N) \ ℍ} conj(f) g y² dμ`, with `dμ = dx dy / y²` the
hyperbolic measure (`CuspForm.petersson`), and the Hecke operator
`T_p f = Σ_{j < p} f ∣₂ !![1, j; 0, p] + f ∣₂ diag(p, 1)` (`CuspForm.heckeTLin`).

Source: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., CUP, 1997, online
edition, §2.4, p. 19, for the statement: on `S₂(N) = S₂(Γ₀(N))`, with the slash
`(f ∣ M)(z) = (ad - bc)(cz + d)⁻² f(Mz)` (p. 18) and, for primes `p ∤ N`,
`f ∣ T_p = f ∣ (!![p, 0; 0, 1] + ∑_{r=0}^{p-1} !![1, r; 0, p])`, the `T_p`, `p ∤ N`, and the
`W_q`, `q ∣ N`, "together generate a commutative ℚ-algebra", and "each operator is
self-adjoint with respect to the so-called Petersson inner product on `S₂(N)`".

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Lemma 5.22
(p. 76), Theorem 5.23 and Lemma 5.24 (p. 77), for the level-one argument adapted here; the
`Γ₀(N)` case of the proof is derived here. -/
theorem petersson_heckeTLin [NeZero N] {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f g : CuspForm (Gamma0 N) 2) :
    petersson (heckeTLin 2 hp hpN f) g = petersson f (heckeTLin 2 hp hpN g) := by
  have := neZero_p hp
  set H := Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne
  have hle : H ≤ Gamma0 N := inf_le_left
  have key : ∀ f g : CuspForm (Gamma0 N) 2, H.relIndex (Gamma0 N) •
      petersson (heckeTLin 2 hp hpN f) g = (p + 1) • ∫ τ in gammaFundamentalSet H,
        UpperHalfPlane.petersson 2 ⇑f
          (⇑g ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p))) τ := by
    intro f g
    rw [petersson_eq_integral, ← setIntegral_gammaFundamentalSet_of_le hle neg_one_mem_Gamma0'
      neg_one_mem_H (fun γ hγ τ => by
        rw [GammaFundamentalSet.smul_eq_mapGL_smul]
        exact SlashInvariantFormClass.petersson_smul (Subgroup.mem_map_of_mem _ hγ))
      (petersson_eq_integral_gammaFundamentalSet _ g).1, setIntegral_heckeTLin hp hpN]
  have hconj : starRingEnd ℂ (∫ τ in gammaFundamentalSet H, UpperHalfPlane.petersson 2 ⇑g
      (⇑f ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p))) τ) =
      ∫ τ in gammaFundamentalSet H, UpperHalfPlane.petersson 2 ⇑f
        (⇑g ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p))) τ := by
    rw [← integral_conj]
    simp_rw [← UpperHalfPlane.petersson_symm]
    rw [setIntegral_petersson_slash_eq_adjugate hp hpN (by simp) (det_diagInt p),
      glZ_congr (adjugate_diagInt p) _ (det_ne_zero hp (det_diagInt' p)),
      setIntegral_diag_eq hp hpN]
  have hr : H.relIndex (Gamma0 N) ≠ 0 := by
    have h := Subgroup.relIndex_mul_index hle
    exact left_ne_zero_of_mul (h ▸ Subgroup.FiniteIndex.index_ne_zero)
  have h1 := key f g
  have h2 : H.relIndex (Gamma0 N) • petersson f (heckeTLin 2 hp hpN g) =
      (p + 1) • ∫ τ in gammaFundamentalSet H, UpperHalfPlane.petersson 2 ⇑f
        (⇑g ∣[(2 : ℤ)] glZ (diagInt p) (det_ne_zero hp (det_diagInt p))) τ := by
    rw [petersson_conj_symm, ← map_nsmul, key g f, map_nsmul, hconj]
  rw [← h2, nsmul_eq_mul, nsmul_eq_mul] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hr) h1

end CuspForm
