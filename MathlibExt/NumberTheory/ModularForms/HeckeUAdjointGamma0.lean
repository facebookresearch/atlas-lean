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

For `N ≥ 1`, a prime `p` (`p ∣ N` included), `j : ℕ` and cusp forms `f, g` of weight `2` on
`Γ₀(N)`, on the fundamental set of the normal subgroup `H = ±Γ(p²N)`,
`∫_{D_H} ⟨f ∣ !![1, j; 0, p], g⟩ = ∫_{D_H} ⟨f, g ∣ diag(p, 1)⟩`
(`CuspForm.setIntegral_petersson_heckeUpperMatrix`), the input to the adjoint of `U_p`.

For `M : ℕ` and an integral `A` of determinant `p ≠ 0`, the part of `A ±Γ(pM) A⁻¹` in
`SL(2, ℤ)` lies in `±Γ(M)` and contains `±Γ(p²M)`
(`CongruenceSubgroup.conjGL_inv_adjoinNegOne_Gamma_le`,
`CongruenceSubgroup.le_conjGL_inv_adjoinNegOne_Gamma`); with `H' = ±Γ(pN)`,
`CuspForm.setIntegral_petersson_slash_eq_adjugate_of_le` moves `A` across the pairing as its
adjugate, and `adj !![1, j; 0, p] = !![1, -j; 0, 1] diag(p, 1)`.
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

-- On the fundamental set of `H = ±Γ(p²N)`, for a prime `p` (`p ∣ N` included) and `j : ℕ`:
-- `∫_{D_H} petersson 2 (f ∣ !![1, j; 0, p]) g = ∫_{D_H} petersson 2 f (g ∣ diag(p, 1))`, as
-- `adj !![1, j; 0, p] = !![1, -j; 0, 1] diag(p, 1)` with `!![1, -j; 0, 1] ∈ Γ₀(N)`. This is
-- `CuspForm.setIntegral_petersson_slash_eq_adjugate_of_le` for `H ≤ H' = ±Γ(pN)`: the `p ∣ N`
-- analogue, for the representatives of `U_p`, of
-- `CuspForm.setIntegral_petersson_slash_eq_adjugate`.
theorem setIntegral_petersson_heckeUpperMatrix (hp : p.Prime) [NeZero N] (j : ℕ)
    (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] heckeUpperMatrix p j) ⇑g τ =
      ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) τ := by
  have : NeZero (p * N) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne N)⟩
  have : NeZero (p * (p * N)) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne _)⟩
  have hU : (!![1, (j : ℤ); 0, (p : ℤ)]).det = p := by simp [det_fin_two_of]
  have hD : (!![(p : ℤ), 0; 0, 1]).det = p := by simp [det_fin_two_of]
  have hUpos : 0 < (!![1, (j : ℤ); 0, (p : ℤ)]).det := by rw [hU]; exact_mod_cast hp.pos
  have hD0 : (!![(p : ℤ), 0; 0, 1]).det ≠ 0 := by rw [hD]; exact_mod_cast hp.ne_zero
  let T : SL(2, ℤ) := ⟨!![1, -(j : ℤ); 0, 1], by simp [det_fin_two_of]⟩
  have hT0 : (T : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by simp
  have hTD : ((T : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1]).det ≠ 0 := by
    rw [det_mul, T.2, one_mul]; exact hD0
  have hUa : (!![1, (j : ℤ); 0, (p : ℤ)]).adjugate.det ≠ 0 := by
    rw [det_adjugate, Fintype.card_fin, pow_one]; exact hUpos.ne'
  have hgen := setIntegral_petersson_slash_eq_adjugate_of_le hUpos
    (H := (Gamma (p * (p * N))).adjoinNegOne) (H' := (Gamma (p * N)).adjoinNegOne)
    adjoinNegOne_Gamma_mul_le (le_conjGL_inv_adjoinNegOne_Gamma rfl hp.ne_zero hU)
    (adjoinNegOne_Gamma_le_Gamma0 (dvd_mul_left N p))
    ((conjGL_inv_adjoinNegOne_Gamma_le rfl hp.ne_zero hU).trans
      (adjoinNegOne_Gamma_le_Gamma0 dvd_rfl))
    (Subgroup.neg_one_mem_adjoinNegOne _)
    (fun _ hγ => (exists_mul_eq_of_mem_adjoinNegOne_Gamma_mul hp.ne_zero hU hγ).imp
      fun _ h => h.2) f g
  rw [show heckeUpperMatrix p j = glZ !![1, (j : ℤ); 0, (p : ℤ)] hUpos.ne' from Units.ext (by
      rw [coe_map_intMatrixToGL, val_heckeUpperMatrix_eq_map hp.ne_zero j]),
    show heckeDiagMatrix p = glZ !![(p : ℤ), 0; 0, 1] hD0 from Units.ext (by
      rw [coe_map_intMatrixToGL, val_heckeDiagMatrix_eq_map hp.ne_zero]),
    hgen,
    show glZ (!![1, (j : ℤ); 0, (p : ℤ)]).adjugate hUa =
      glZ ((T : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1]) hTD from Units.ext (by
      rw [coe_map_intMatrixToGL, coe_map_intMatrixToGL,
        Matrix.adjugate_fin_two_of_one_zero_eq_mul (p : ℤ) (j : ℤ)]),
    map_intMatrixToGL_mul hT0 hD0, map_intMatrixToGL_coe_eq_mapGL T hT0, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq g _
      (Subgroup.mem_map_of_mem _ (Gamma0_mem.2 (by simp [T])))]

end CuspForm

end
