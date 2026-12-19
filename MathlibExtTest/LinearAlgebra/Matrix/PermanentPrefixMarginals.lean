/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PermanentPrefixMarginals
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Prefix marginals of a three-row isometry

Both columns contribute to the first row. Repeating that row in the output gives a nonzero
squared permanent, which tests that suffix rows are sampled with replacement.
-/

open Finset Equiv

namespace Matrix.PermanentMarginal.Examples

private noncomputable def A : Matrix (Fin 3) (Fin 2) ℂ :=
  !![-1 / 3, 2 / 3; 2 / 3, -1 / 3; 2 / 3, 2 / 3]

private lemma iso : Aᴴ * A = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, Matrix.one_apply,
      map_ofNat]

private lemma perm_two (B : Matrix (Fin 2) (Fin 2) ℂ) :
    B.permanent = B 0 0 * B 1 1 + B 1 0 * B 0 1 := by
  rw [permanent, ← Perm.decomposeFin.symm.sum_comp (fun σ : Perm (Fin 2) ↦ ∏ i, B (σ i) i),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Fin.prod_univ_two, Equiv.swap_apply_def]

private def r : Fin 1 → Fin 3 := ![0]
private noncomputable abbrev weight (j : Fin 3) := ‖(A.submatrix ![0, j] id).permanent‖ ^ 2

private lemma weights : weight 0 = 16 / 81 ∧ weight 1 = 25 / 81 ∧ weight 2 = 4 / 81 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [weight, perm_two] <;>
    norm_num [A, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

private lemma prefix_mass : (∑ s : Fin 1 → Fin 3, ‖(A.submatrix (Fin.append r s) id).permanent‖ ^ 2)
    = 5 / 9 := by
  let f := fun s : Fin 1 → Fin 3 ↦ ‖(A.submatrix (Fin.append r s) id).permanent‖ ^ 2
  change (∑ s, f s) = _
  rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp f, Fin.sum_univ_succ, Fin.sum_univ_two]
  change weight 0 + (weight 1 + weight 2) = _
  rw [weights.1, weights.2.1, weights.2.2]; norm_num

example : (∑ J : {s : Finset (Fin 2) // s.card = 1},
    ‖(A.submatrix r (J.val.orderEmbOfFin J.2)).permanent‖ ^ 2) = 5 / 9 := by
  have e := (prefix_marginal_and_total (k := 1) (l := 1) A iso r).1
  rw [prefix_mass] at e; simpa using e.symm

-- The full prefix contains a collision; an empty suffix adds no multiplicity.
example : (∑ J : {s : Finset (Fin 2) // s.card = 2},
    ‖(A.submatrix (![0, 0] : Fin 2 → Fin 3) (J.val.orderEmbOfFin J.2)).permanent‖ ^ 2) =
      16 / 81 := by
  have e := (prefix_marginal_and_total (k := 2) (l := 0) A iso ![0, 0]).1
  rw [Fintype.sum_unique] at e
  change weight 0 = _ at e; rw [weights.1] at e; simpa using e.symm

example : (∑ z : Fin 2 → Fin 3, ‖(A.submatrix z id).permanent‖ ^ 2) = 2 := by
  simpa using (prefix_marginal_and_total (k := 0) (l := 2) A iso Fin.elim0).2

end Matrix.PermanentMarginal.Examples
