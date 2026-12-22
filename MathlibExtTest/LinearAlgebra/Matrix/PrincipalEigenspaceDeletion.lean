/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PrincipalEigenspaceDeletion
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

namespace Matrix.PrincipalDeletionTests

open Module LinearMap

-- One deleted coordinate can cost exactly one independent eigenvector, even in characteristic 2.
private lemma id_mult (n : ℕ) (K : Type*) [Field K] :
    finrank K (End.eigenspace (toLin' (1 : Matrix (Fin n) (Fin n) K)) 1) = n := by
  have h : End.eigenspace (toLin' (1 : Matrix (Fin n) (Fin n) K)) 1 = ⊤ := by
    ext x; simp [toLin'_one]
  rw [h, finrank_top, finrank_fin_fun]

example : let A := (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))
    let e : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
    finrank (ZMod 2) (End.eigenspace A.toLin' 1) =
      finrank (ZMod 2) (End.eigenspace (A.submatrix e e).toLin' 1) + 1 := by
  dsimp only; rw [submatrix_one_embedding, id_mult, id_mult]

-- The smaller multiplicity is one even though the generic half-size bound is two.
example : ∃ (A : Matrix (Fin 5) (Fin 5) ℝ) (e : Fin 1 ↪ Fin 5), A.IsSymm ∧
    finrank ℝ (End.eigenspace A.toLin' 2) = 4 ∧ finrank ℝ (End.eigenspace A.toLin' (-2)) = 1 ∧
    A.submatrix e e = 0 := by
  obtain ⟨A, e, h, hp, hm, _, hz⟩ := exists_isSymm_zero_principal_min_eigenvalue_multiplicities 4 1
  exact ⟨A, e, h, hp, hm, hz⟩

-- Apply the upper bound to an arbitrary avoiding submatrix, not just the sharpness witness.
example {k : ℕ} (A : Matrix (Fin 5) (Fin 5) ℝ) (e : Fin k ↪ Fin 5)
    (hσ : spectrum ℝ A = {2, -2}) (hd : (⨆ t, End.eigenspace A.toLin' t) = ⊤)
    (hp : finrank ℝ (End.eigenspace A.toLin' 2) = 4)
    (hm : finrank ℝ (End.eigenspace A.toLin' (-2)) = 1)
    (h₁ : 2 ∉ spectrum ℝ (A.submatrix e e)) (h₂ : -2 ∉ spectrum ℝ (A.submatrix e e)) :
    k ≤ 1 := by
  simpa only [Fintype.card_fin, hp, hm, show min 4 1 = 1 by decide] using
    (card_principal_avoiding_two_eigenvalues_le A e (by norm_num : (2 : ℝ) ≠ -2) hσ hd h₁ h₂).2

-- Check the other asymmetric profile: the signs have not been interchanged.
example : ∃ (A : Matrix (Fin 5) (Fin 5) ℝ) (e : Fin 1 ↪ Fin 5), A.IsSymm ∧
    finrank ℝ (End.eigenspace A.toLin' 2) = 1 ∧ finrank ℝ (End.eigenspace A.toLin' (-2)) = 4 ∧
    A.submatrix e e = 0 := by
  obtain ⟨A, e, h, hp, hm, _, hz⟩ := exists_isSymm_zero_principal_min_eigenvalue_multiplicities 1 4
  exact ⟨A, e, h, hp, hm, hz⟩

example {k : ℕ} (A : Matrix (Fin 5) (Fin 5) ℝ) (e : Fin k ↪ Fin 5) (hA : A.IsSymm)
    (h : spectrum ℝ A ⊆ {-2, 2}) (hs : spectrum ℝ (A.submatrix e e) ⊆ Set.Ioo (-2) 2) :
    k ≤ 2 := by
  have hsim : ∃ U : (Matrix (Fin 5) (Fin 5) ℝ)ˣ, ((U⁻¹).val * A * U.val).IsSymm :=
    ⟨1, by simpa using hA⟩
  simpa only [Fintype.card_fin] using
    card_principal_of_spectrum_Ioo_neg_two_two_le_half A e hsim h hs

end Matrix.PrincipalDeletionTests
