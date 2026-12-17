/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.SchmidtExpansionFromGramBasis

namespace MathlibExtTest.Analysis.InnerProductSpace.SchmidtExpansionFromGramBasis

open Module

-- For twice the complex identity, the repeated singular value works in any prescribed basis.
example {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (b : OrthonormalBasis ι ℂ E) :
    let T : End ℂ E := (2 : ℂ) • LinearMap.id
    Orthonormal ℂ (fun i : {_i : ι // 0 < (2 : ℝ)} ↦ (2 : ℂ)⁻¹ • T (b i)) := by
  let T : End ℂ E := (2 : ℂ) • LinearMap.id
  apply (T.schmidt_expansion_of_gram_eigenbasis b (fun _ ↦ 2) (by norm_num) ?_).1
  intro i
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
  simp [T, map_smulₛₗ, smul_smul, pow_two, htwo]

-- A zero eigenvalue in the first slot is omitted; the map need not be an endomorphism.
example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) (b : OrthonormalBasis (Fin 2) ℝ E)
    (h0 : T.adjoint (T (b 0)) = 0) (h1 : T.adjoint (T (b 1)) = (4 : ℝ) • b 1) (x : E) :
    T x = inner ℝ (b 1) x • T (b 1) := by
  let s (i : Fin 2) : ℝ := if i = 1 then 2 else 0
  have hG (i : Fin 2) : T.adjoint (T (b i)) = (s i) ^ 2 • b i := by
    fin_cases i <;> norm_num [s, h0, h1]
  have hs (i : Fin 2) : 0 ≤ s i := by fin_cases i <;> norm_num [s]
  have h := (T.schmidt_expansion_of_gram_eigenbasis b s hs hG).2 x
  let j : {i // 0 < s i} := ⟨1, by norm_num [s]⟩
  rw [Fintype.sum_eq_single j] at h
  · simpa [s, j, smul_smul, mul_right_comm] using h
  · intro i hi
    exfalso
    apply hi
    apply Subtype.ext
    change i.val = 1
    by_contra hn
    simpa [s, hn] using i.property

end MathlibExtTest.Analysis.InnerProductSpace.SchmidtExpansionFromGramBasis
