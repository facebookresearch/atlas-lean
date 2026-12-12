/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.FrickeNewSubspace
public import MathlibExt.NumberTheory.ModularForms.HeckeUAdjointGamma0
public import MathlibExt.NumberTheory.ModularForms.HeckeUOldSubspace

import MathlibExt.NumberTheory.ModularForms.FrickeHecke

/-!
# `U_p` and the Fricke involution on the new subspace of `S₂(Γ₀(N))`

For `N ≥ 1`, a prime `p ∣ N` and cusp forms `f, g` of weight `2` on `Γ₀(N)`:

* `CuspForm.petersson_heckeULin`: `⟨U_p f, g⟩ = ⟨f, W_N U_p W_N g⟩` for the Petersson pairing,
  where `U_p` is `CuspForm.heckeULin` and `W_N` is the Fricke involution `CuspForm.fricke`;
* `CuspForm.heckeULin_mem_newSubmoduleGamma0`: `U_p` maps the new subspace to itself, since
  `W_N U_p W_N` maps the old subspace to itself;
* `CuspForm.heckeULin_fricke_mem_newSubmoduleGamma0`: the new subspace is stable under the `U_p`,
  `p ∣ N`, and under `W_N`, and `W_N` commutes with the `T_ℓ`, for primes `ℓ ∤ N`.

Both sides of the adjoint formula are computed on the fundamental set of `H = ±Γ(p²N)`. On the
left, each `!![1, j; 0, p]` moves across the pairing as `diag(p, 1)`
(`CuspForm.setIntegral_petersson_heckeUpperMatrix`). On the right,
`W_N !![1, j; 0, p] W_N = N diag(p, 1) L_j` with `L_j = !![-1, 0; N j, -1] ∈ Γ₀(N)`, and `L_j`
normalizes `H`. Multiplied by the index `[Γ₀(N) : H]`, each side is `p` copies of
`∫_{D_H} ⟨f, g ∣ diag(p, 1)⟩`, and the index cancels.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160,
  doi:10.1007/BF01359701 (open copy:
  https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0185/LOG_0035.pdf). Lemma 11,
  p. 139: if `(p, m) = 1`, `q ∣ m` and `f` is on `Γ₀(m)`, then
  `(f | T_p*) | W_q = (f | W_q) | T_p*`, for the operator `W_q` of a prime power `q^α ∥ m`
  ((2.3), Lemma 9, p. 139); by p. 141 it holds for their `T_p`, which at their `k = 1`
  (weight two, p. 135) is the `T_ℓ` here. The note after Lemma 9, p. 139, says that
  `∏_{j=1}^{i} W_{q_j}` differs from `(0, -1; m, 0)` by a factor in `Γ₀(m)`, the matrix of `W_N`.
* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (2003), §11.1: the operators
  `U^N_d` (p. 94), the old and new subspaces (Definitions 11.1.2 and 11.1.6, pp. 95–96) and the
  Atkin–Lehner operators `W^M_q` (p. 96).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory UpperHalfPlane Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace CuspForm

variable {N p : ℕ}

private lemma det_mapGL_pos (γ : SL(2, ℤ)) :
    (0 : ℝ) < (GeneralLinearGroup.det (SpecialLinearGroup.mapGL ℝ γ) : ℝ) := by
  rw [SpecialLinearGroup.det_mapGL, Units.val_one]
  exact one_pos

/-! ### The adjoint of `U_p` -/

-- `L_j = !![-1, 0; N j, -1] ∈ Γ₀(N)`.
private def lowerSL (N j : ℕ) : SL(2, ℤ) := ⟨!![-1, 0; (N : ℤ) * j, -1], by simp [det_fin_two_of]⟩

private lemma lowerSL_mem (j : ℕ) : lowerSL N j ∈ Gamma0 N := Gamma0_mem.2 (by simp [lowerSL])

-- `W_N !![1, j; 0, p] W_N = diag(p, 1) L_j · N`.
private lemma frickeGL_mul_heckeUpperMatrix_mul_frickeGL [NeZero N] (hp0 : p ≠ 0) (j : ℕ) :
    frickeGL N * heckeUpperMatrix p j * frickeGL N =
      heckeDiagMatrix p * SpecialLinearGroup.mapGL ℝ (lowerSL N j) * GeneralLinearGroup.scalar
        (Fin 2) (Units.mk0 (N : ℝ) (Nat.cast_ne_zero.2 (NeZero.ne N))) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, val_frickeGL,
    val_heckeUpperMatrix hp0, val_heckeDiagMatrix hp0,
    show ((GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (N : ℝ) (Nat.cast_ne_zero.2 (NeZero.ne N))) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) (N : ℝ) from rfl]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, SpecialLinearGroup.mapGL_coe_matrix,
      SpecialLinearGroup.map_apply_coe, Matrix.map_apply] <;>
    simp [lowerSL, Matrix.natCast_apply]

-- `W_N U_p W_N g = ∑_j (g ∣ diag(p, 1)) ∣ L_j` in weight `2`.
private lemma coe_fricke_heckeULin_fricke [NeZero N] (hp0 : p ≠ 0) (hpN : p ∣ N)
    (g : CuspForm (Gamma0 N) 2) :
    (⇑(fricke N 2 (heckeULin 2 hpN (fricke N 2 g))) : ℍ → ℂ) = ∑ j ∈ Finset.range p,
      (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ (lowerSL N j) := by
  rw [coe_fricke, coe_heckeULin_apply, coe_fricke, ModularForm.heckeU_def, SlashAction.sum_slash]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, ← mul_assoc,
    frickeGL_mul_heckeUpperMatrix_mul_frickeGL hp0, SlashAction.slash_mul, slash_scalar_natCast,
    SlashAction.slash_mul, sub_self, zpow_zero, one_smul]

-- `diag(p, 1) δ = δ' diag(p, 1)` with `δ' ∈ Γ₀(N)`, when `p² N ∣ δ₁₀`.
private lemma exists_heckeDiagMatrix_mul_eq (hp0 : p ≠ 0) {δ : SL(2, ℤ)}
    (h : ((p * N : ℕ) : ℤ) * p ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
    ∃ δ' ∈ Gamma0 N, heckeDiagMatrix p * SpecialLinearGroup.mapGL ℝ δ =
      SpecialLinearGroup.mapGL ℝ δ' * heckeDiagMatrix p := by
  obtain ⟨c, hc⟩ := h
  have hdet := δ.2
  rw [det_fin_two, hc] at hdet
  have hdet' : (!![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, p * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1;
      (p * N : ℕ) * c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1]).det = 1 := by
    rw [det_fin_two_of]; linear_combination hdet
  let δ' : SL(2, ℤ) := ⟨_, hdet'⟩
  refine ⟨δ', ?_, ?_⟩
  · refine Gamma0_mem.2 ?_
    change ((((p * N : ℕ) : ℤ) * c : ℤ) : ZMod N) = 0
    push_cast
    simp
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, val_heckeDiagMatrix hp0]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, SpecialLinearGroup.mapGL_coe_matrix,
        SpecialLinearGroup.map_apply_coe, Matrix.map_apply] <;>
      simp [hc, δ'] <;> ring

-- `petersson 2 f (g ∣ diag(p, 1))` is invariant under `±Γ(p²N)`.
private lemma petersson_slash_heckeDiagMatrix_smul [NeZero N] (hp0 : p ≠ 0)
    (f g : CuspForm (Gamma0 N) 2) {δ : SL(2, ℤ)} (hδ : δ ∈ (Gamma (p * (p * N))).adjoinNegOne)
    (τ : ℍ) : UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) (δ • τ) =
      UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) τ := by
  have : NeZero (p * (p * N)) := ⟨mul_ne_zero hp0 (mul_ne_zero hp0 (NeZero.ne N))⟩
  have key : ∀ γ : SL(2, ℤ), γ ∈ Gamma (p * (p * N)) →
      ((p * N : ℕ) : ℤ) * p ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := fun γ hγ => by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma_mem.1 hγ).2.2.1
    rwa [show (((p * (p * N) : ℕ)) : ℤ) = ((p * N : ℕ) : ℤ) * p by push_cast; ring] at h
  have hdvd : ((p * N : ℕ) : ℤ) * p ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    rcases hδ with h | h
    · exact key δ h
    · simpa using key _ h
  obtain ⟨δ', hδ', e⟩ := exists_heckeDiagMatrix_mul_eq hp0 hdvd
  have hδ0 : δ ∈ Gamma0 N :=
    adjoinNegOne_Gamma_le_Gamma0 ((dvd_mul_left N p).trans (dvd_mul_left _ p)) hδ
  have hg' : (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ δ =
      ⇑g ∣[(2 : ℤ)] heckeDiagMatrix p := by
    rw [← SlashAction.slash_mul, e, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ hδ')]
  rw [← UpperHalfPlane.petersson_slash_SL, ModularForm.SL_slash, ModularForm.SL_slash]
  exact congrArg (fun φ => φ τ) (congrArg₂ (UpperHalfPlane.petersson 2)
    (SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hδ0)) hg')

-- `∫_{D_H} petersson 2 (U_p f) g = p • ∫_{D_H} petersson 2 f (g ∣ diag(p, 1))`, `H = ±Γ(p²N)`.
private lemma setIntegral_heckeULin [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 ⇑(heckeULin 2 hpN f) ⇑g τ =
      p • ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) τ := by
  have : NeZero (p * (p * N)) := ⟨mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero (NeZero.ne N))⟩
  have hpt : UpperHalfPlane.petersson 2 ⇑(heckeULin 2 hpN f) ⇑g = fun τ => ∑ j ∈ Finset.range p,
      UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] heckeUpperMatrix p j) ⇑g τ := by
    funext τ
    rw [coe_heckeULin_apply, ModularForm.heckeU_def]
    simp only [UpperHalfPlane.petersson, Finset.sum_apply, map_sum, Finset.sum_mul]
  rw [hpt, integral_finsetSum _ fun j _ => by
      have h := integrableOn_petersson_slash f g (b₂ := 1) (det_heckeUpperMatrix_pos p j) (by simp)
        (Gamma (p * (p * N))).adjoinNegOne
      rw [SlashAction.slash_one] at h
      exact h,
    Finset.sum_congr rfl fun j _ => setIntegral_petersson_heckeUpperMatrix hp j f g,
    Finset.sum_const, Finset.card_range]

-- `∫_{D_H} petersson 2 f (W_N U_p W_N g) = p • ∫_{D_H} petersson 2 f (g ∣ diag(p, 1))`.
private lemma setIntegral_fricke_heckeULin_fricke [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 ⇑f ⇑(fricke N 2 (heckeULin 2 hpN (fricke N 2 g))) τ =
      p • ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) τ := by
  have : NeZero (p * (p * N)) := ⟨mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero (NeZero.ne N))⟩
  set H := (Gamma (p * (p * N))).adjoinNegOne
  have hH1 : (-1 : SL(2, ℤ)) ∈ H := Subgroup.neg_one_mem_adjoinNegOne _
  have hN : H.Normal := inferInstance
  have hpt : UpperHalfPlane.petersson 2 ⇑f ⇑(fricke N 2 (heckeULin 2 hpN (fricke N 2 g))) =
      fun τ => ∑ j ∈ Finset.range p, UpperHalfPlane.petersson 2 ⇑f
        ((⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) ∣[(2 : ℤ)]
          SpecialLinearGroup.mapGL ℝ (lowerSL N j)) τ := by
    funext τ
    rw [coe_fricke_heckeULin_fricke hp.ne_zero hpN]
    simp only [UpperHalfPlane.petersson, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ j ∈ Finset.range p, ∫ τ in gammaFundamentalSet H, UpperHalfPlane.petersson 2 ⇑f
      ((⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ (lowerSL N j)) τ =
      ∫ τ in gammaFundamentalSet H,
        UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) τ := fun j _ => by
    set L := lowerSL N j
    have hL : (fun τ => UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p)
        (SpecialLinearGroup.mapGL ℝ L • τ)) = UpperHalfPlane.petersson 2 ⇑f
          ((⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ L) := by
      funext τ
      rw [← petersson_slash_of_det_pos (det_mapGL_pos L),
        SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ (lowerSL_mem j))]
    rw [← hL, setIntegral_gammaFundamentalSet_comp_smul hH1 hH1 (SpecialLinearGroup.mapGL ℝ L)
      (fun γ h => ⟨_, hN.conj_mem γ h L, by simp [map_mul, mul_assoc]⟩)
      (fun δ h => ⟨_, hN.conj_mem δ h L⁻¹, by simp [map_mul, mul_assoc]⟩)
      (fun δ hδ τ => petersson_slash_heckeDiagMatrix_smul hp.ne_zero f g hδ τ)]
  rw [hpt, integral_finsetSum _ fun j _ => by
      rw [← SlashAction.slash_mul]
      have h := integrableOn_petersson_slash f g (b₁ := 1) (by simp)
        (b₂ := heckeDiagMatrix p * SpecialLinearGroup.mapGL ℝ (lowerSL N j))
        (by rw [map_mul, Units.val_mul]
            exact mul_pos (det_heckeDiagMatrix_pos p) (det_mapGL_pos _)) H
      rw [SlashAction.slash_one] at h
      exact h,
    Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]

-- The adjoint of `U_p`, `p ∣ N`, for the Petersson pairing on `S₂(Γ₀(N))` is `W_N U_p W_N`.
theorem petersson_heckeULin [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (f g : CuspForm (Gamma0 N) 2) :
    petersson (heckeULin 2 hpN f) g =
      petersson f (fricke N 2 (heckeULin 2 hpN (fricke N 2 g))) := by
  have : NeZero (p * (p * N)) := ⟨mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero (NeZero.ne N))⟩
  set H := (Gamma (p * (p * N))).adjoinNegOne
  have hle : H ≤ Gamma0 N :=
    adjoinNegOne_Gamma_le_Gamma0 ((dvd_mul_left N p).trans (dvd_mul_left _ p))
  have hH1 : (-1 : SL(2, ℤ)) ∈ H := Subgroup.neg_one_mem_adjoinNegOne _
  have hG1 : (-1 : SL(2, ℤ)) ∈ Gamma0 N := Gamma0_mem.2 (by simp)
  have hr : H.relIndex (Gamma0 N) ≠ 0 := by
    have h := Subgroup.relIndex_mul_index hle
    exact left_ne_zero_of_mul (h ▸ Subgroup.FiniteIndex.index_ne_zero)
  have h1 : H.relIndex (Gamma0 N) • petersson (heckeULin 2 hpN f) g = p •
      ∫ τ in gammaFundamentalSet H,
        UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) τ := by
    rw [petersson_eq_integral, ← setIntegral_gammaFundamentalSet_of_le hle hG1 hH1
      (fun γ hγ τ => by
        rw [GammaFundamentalSet.smul_eq_mapGL_smul]
        exact SlashInvariantFormClass.petersson_smul (Subgroup.mem_map_of_mem _ hγ))
      (petersson_eq_integral_gammaFundamentalSet _ g).1, setIntegral_heckeULin hp hpN]
  have h2 : H.relIndex (Gamma0 N) • petersson f (fricke N 2 (heckeULin 2 hpN (fricke N 2 g))) =
      p • ∫ τ in gammaFundamentalSet H,
        UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) τ := by
    rw [petersson_eq_integral, ← setIntegral_gammaFundamentalSet_of_le hle hG1 hH1
      (fun γ hγ τ => by
        rw [GammaFundamentalSet.smul_eq_mapGL_smul]
        exact SlashInvariantFormClass.petersson_smul (Subgroup.mem_map_of_mem _ hγ))
      (petersson_eq_integral_gammaFundamentalSet f _).1, setIntegral_fricke_heckeULin_fricke hp hpN]
  rw [← h2, nsmul_eq_mul, nsmul_eq_mul] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hr) h1

/-! ### The new subspace -/

-- `U_p`, for a prime `p ∣ N`, maps the new subspace of `S₂(Γ₀(N))` to itself.
theorem heckeULin_mem_newSubmoduleGamma0 [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    {f : CuspForm (Gamma0 N) 2} (hf : f ∈ newSubmoduleGamma0 N 2) :
    heckeULin 2 hpN f ∈ newSubmoduleGamma0 N 2 := fun h hh => by
  rw [petersson_conj_symm, petersson_heckeULin hp, ← petersson_conj_symm,
    hf _ (fricke_mem_oldSubmoduleGamma0 (heckeULin_mem_oldSubmoduleGamma0 hp hpN
      (fricke_mem_oldSubmoduleGamma0 hh)))]

/-- **U_p and the Fricke involution preserve the new subspace.** Let `N ≥ 1`. For every prime
`p ∣ N`, the Hecke operator `U_p` (`CuspForm.heckeULin`) on `S₂(Γ₀(N))` maps `S₂(Γ₀(N))^new`
(`CuspForm.newSubmoduleGamma0`) into itself. The Fricke involution `W_N` (`CuspForm.fricke`),
`(W_N f)(τ) = N⁻¹ τ⁻² f(-1/(Nτ))`, that is `f ∣₂ !![0, -1; N, 0]` with the `det^{k/2}`
normalization, also maps `S₂(Γ₀(N))^new` into itself, and it commutes with the Hecke operators
`T_ℓ` (`CuspForm.heckeTLin`) for every prime `ℓ ∤ N`.

Source: H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series
in Mathematics 101, American Mathematical Society, 2004, author's version, by its printed page
numbers: (2.6), p. 14, for `U_p` (Darmon's `T_p`, `p ∣ N`), and Corollary 2.9, p. 17, for the
Hecke algebra `𝐓`, generated by all the `T_n` (p. 15), acting on `S₂^new(N)`; (2.12), p. 17, for
the involution `w_N` of `S₂^new(N)`.

Source: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge
University Press, 1997, online edition, §2.4, pp. 18–19, for `W_N` with matrix `!![0, -1; N, 0]`,
acting by `(f ∣ M)(z) = (ad - bc)(cz + d)⁻² f(Mz)`, and its commutation with the `T_p`, `p ∤ N`,
on `S₂(Γ₀(N))`.

Source: A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970),
134–160, doi:10.1007/BF01359701, for the commutation of `W_N` with the `T_ℓ`: Lemma 11, p. 139,
`(f | T_p*) | W_q = (f | W_q) | T_p*` for `(p, m) = 1`, `q ∣ m` and `f` on `Γ₀(m)`, with `W_q`
as in (2.3), Lemma 9, p. 139; by p. 141 Lemma 11 holds for their `T_p`, which at their `k = 1`
(weight two, p. 135) is the `T_ℓ` here; and the note after Lemma 9, p. 139, that
`∏_{j=1}^{i} W_{q_j}` differs from `(0, -1; m, 0)` by a factor in `Γ₀(m)`, the matrix of `W_N`.
The composition of Lemma 11 over the `W_q` into the commutation for `W_N` is derived here. No
source cited here states this step. -/
theorem heckeULin_fricke_mem_newSubmoduleGamma0 [NeZero N] :
    (∀ (p : ℕ) (_ : p.Prime) (hpN : p ∣ N), ∀ f ∈ newSubmoduleGamma0 N 2,
      heckeULin 2 hpN f ∈ newSubmoduleGamma0 N 2) ∧
    (∀ f ∈ newSubmoduleGamma0 N 2, fricke N 2 f ∈ newSubmoduleGamma0 N 2) ∧
    ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (f : CuspForm (Gamma0 N) 2),
      fricke N 2 (heckeTLin 2 hℓ hℓN f) = heckeTLin 2 hℓ hℓN (fricke N 2 f) :=
  ⟨fun _ hp hpN _ hf => heckeULin_mem_newSubmoduleGamma0 hp hpN hf,
    fun _ hf => fricke_mem_newSubmoduleGamma0 hf,
    fun _ hℓ hℓN f => fricke_heckeTLin hℓ hℓN f⟩

end CuspForm

end
