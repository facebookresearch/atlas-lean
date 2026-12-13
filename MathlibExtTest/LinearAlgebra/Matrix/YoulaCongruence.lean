/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.YoulaCongruence
import Mathlib.Tactic.NormNum

open scoped Matrix
open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.YoulaCongruence

-- The unpaired coordinate in odd size belongs to the zero block. The parity assertion applies
-- to the multiplicity of each individual positive singular value, not just to the total rank.
example {m : ℕ} (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ) (h : Aᵀ = -A) :
    (∃ i : Fin (2 * m + 1), A.toEuclideanLin.singularValues i = 0) ∧
    ∀ t : ℝ, 0 < t → Even (Finset.univ.filter fun i : Fin (2 * m + 1) =>
      t = A.toEuclideanLin.singularValues i).card := by
  obtain ⟨r, k, s, e, _, hs, _, hcount⟩ := A.exists_youla_unitary_congruence h
  have hd := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hd
  constructor
  · have hk : 0 < k := by omega
    have hz := hcount 0
    simp only [ite_true] at hz
    have hpos : 0 < (Finset.univ.filter fun i : Fin (2 * m + 1) =>
        0 = A.toEuclideanLin.singularValues i).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2.symm⟩
  · intro t ht
    refine ⟨(Finset.univ.filter fun j => t = s j).card, ?_⟩
    simpa only [ht.ne', ite_false, add_zero, two_mul] using hcount t

-- For a four-by-four skew unitary matrix the singular value 1 occurs four times. The theorem
-- must produce two *equal* positive block weights and no zero coordinates, not four blocks.
example (A : Matrix (Fin 4) (Fin 4) ℂ) (h : Aᵀ = -A) (hu : A ∈ unitaryGroup (Fin 4) ℂ) :
    ∃ (e : ((Fin 2 × Fin 2) ⊕ Fin 0) ≃ Fin 4) (U : unitaryGroup (Fin 4) ℂ),
      A = U.val * (fromBlocks (blockDiagonal fun _ : Fin 2 => !![(0 : ℂ), 1; -1, 0])
        0 0 (0 : Matrix (Fin 0) (Fin 0) ℂ)).reindex e e * U.valᵀ := by
  let T := A.toEuclideanLin
  have hG : T.adjoint ∘ₗ T = LinearMap.id := by
    rw [show T.adjoint = Aᴴ.toEuclideanLin from (toEuclideanLin_conjTranspose_eq_adjoint A).symm,
      ← toLpLin_mul_same 2 Aᴴ A, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hu]
    exact toLpLin_one 2
  have hone (i : Fin 4) : A.toEuclideanLin.singularValues i = 1 := by
    let g := T.isSymmetric_adjoint_comp_self
    let b := g.eigenvectorBasis finrank_euclideanSpace_fin
    have hi := g.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    let a := g.eigenvalues finrank_euclideanSpace_fin i
    change (T.adjoint ∘ₗ T) (b i) = (a : ℂ) • b i at hi
    have hx : b i = (a : ℂ) • b i := (DFunLike.congr_fun hG (b i)).symm.trans hi
    have eig : (1 : ℂ) = a := by
      have eqi := congrArg (fun x => b.repr x i) hx
      change b.repr (b i) i = b.repr ((a : ℂ) • b i) i at eqi
      rw [map_smul] at eqi
      simpa using eqi
    have eig' : a = 1 := Complex.ofReal_injective (by simpa using eig.symm)
    change T.singularValues i = _
    rw [T.singularValues_fin finrank_euclideanSpace_fin, show g.eigenvalues _ i = 1 from eig']
    simp
  obtain ⟨r, k, s, e, U, _, hA, hc⟩ := A.exists_youla_unitary_congruence h
  have hm := hc 1
  simp [hone] at hm
  have hd := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hd
  let S := Finset.univ.filter fun j => (1 : ℝ) = s j
  have hle : S.card ≤ r := by simpa using Finset.card_le_univ S
  change 4 = 2 * S.card at hm
  obtain rfl : r = 2 := by omega
  obtain rfl : k = 0 := by omega
  have hS : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simpa using (show 2 ≤ S.card by omega))
  have hs (j : Fin 2) : s j = 1 := by
    have hj : j ∈ S := hS ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp hj).2.symm
  exact ⟨e, U, by simpa [hs] using hA⟩

end MathlibExtTest.LinearAlgebra.Matrix.YoulaCongruence
