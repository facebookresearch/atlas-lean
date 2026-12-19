/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.RealignmentCriterion
import Mathlib.Tactic.NormNum

/-!
# Two-qubit realignment examples

Realignment sends the Bell density matrix to half the four-dimensional identity,
but fixes the product projector onto `|00⟩`.
-/

namespace Realignment.Examples

/- The pure density matrix of the normalized ket `(|00⟩ + |11⟩) / √2`. -/
private noncomputable def bell : MState (Fin 2 × Fin 2) := MState.pure (Ket.MES (Fin 2))

/- The two correlated basis vectors support all four entries, including both coherences. -/
private lemma bell_apply (x y : Fin 2 × Fin 2) :
    bell.m x y = if x.1 = x.2 ∧ y.1 = y.2 then 1 / 2 else 0 := by
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := y
  by_cases h : i = k <;> by_cases h' : j = l <;>
    simp [bell, Ket.apply, Ket.MES, h, h', ← mul_inv_rev, ← Complex.ofReal_mul,
      Real.mul_self_sqrt]

/- Realignment puts the four nonzero Bell entries on the diagonal. -/
private lemma realign_bell : realign bell.m = (1 / 2 : ℂ) • 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h : i = k <;> by_cases h' : j = l <;>
    simp [realign, bell_apply, Prod.ext_iff, h, h']

/- The provider trace norm of the realigned Bell state is two. -/
private lemma traceNorm_realign_bell : (realign bell.m).traceNorm = 2 := by
  rw [realign_bell, Matrix.traceNorm_smul]
  norm_num [Matrix.traceNorm, Fintype.card_prod, norm_div]

/- The tensor product of two computational zero-state projectors. -/
private noncomputable def zeroProduct : MState (Fin 2 × Fin 2) :=
  let ρ := MState.pure (Ket.basis (0 : Fin 2))
  MState.prod ρ ρ

/- Only the all-zero entry survives, so realignment fixes this projector. -/
private lemma realign_zeroProduct : realign zeroProduct.m = zeroProduct.m := by
  ext ⟨i, j⟩ ⟨k, l⟩
  unfold zeroProduct
  rw [← MState.pure_prod_pure]
  simp [realign, MState.pure_apply, Ket.prod, Ket.apply, Ket.basis, apply_ite]
  grind

/- The product projector attains trace norm one after realignment. -/
private lemma traceNorm_realign_zeroProduct : (realign zeroProduct.m).traceNorm = 1 := by
  rw [realign_zeroProduct, MState.traceNorm_eq_one]

/- On an imaginary off-diagonal entry realignment changes indices, not the phase. -/
private lemma realign_imaginary_unit :
    realign (Matrix.single (0, 0) (1, 0) Complex.I) =
      (Matrix.single (0, 1) (0, 0) Complex.I :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [realign, Matrix.single, Prod.ext_iff]
  grind

-- On the Bell state the criterion gives a contradiction to any separable decomposition.
example : ¬bell.IsSeparable := by
  intro hs
  have h := traceNorm_realign_le_one bell hs
  rw [traceNorm_realign_bell] at h
  norm_num at h

-- The product factors can be mixed and the two subsystem dimensions can differ.
example (A : MState (Fin 2)) (B : MState (Fin 3)) :
    (∑ k ∈ Finset.range 9, (realign (MState.prod A B).m).toEuclideanLin.singularValues k) ≤ 1 := by
  have h := traceNorm_realign_le_one _ (MState.IsSeparable_prod A B)
  rw [rect_traceNorm_eq_sum_singularValues] at h
  simpa using h

end Realignment.Examples
