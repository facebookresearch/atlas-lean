/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebaseImage

/-!
A face through vertex zero accepts a single displacement. A face omitting zero rejects
that same displacement despite its support being in the image, but accepts a signed pair.
The scalar in both cases is `7`.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped BigOperators Simplicial

namespace PairwiseNeighbourFirstOrderRebaseImageTest

private abbrev Edge := ⦋1⦌
private abbrev Triangle := ⦋2⦌
private abbrev throughZero : Edge ⟶ Triangle := SimplexCategory.δ 2
private abbrev dropZero : Edge ⟶ Triangle := SimplexCategory.δ 0
private abbrev Vec := (Fin 2 × Unit) →₀ ℤ
private abbrev Target := TruncatedCoordinateRing ℤ Unit 1 Triangle

private def first : Vec := Finsupp.single (0, ()) 3
private def second : Vec := Finsupp.single (1, ()) 3
private def signed : Vec := second - first

private def input (v : Vec) : Target :=
  (firstOrderSquareZeroEquiv ℤ Unit Triangle).symm
    (TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr v)

private theorem input_in_image (θ : Edge ⟶ Triangle) (v : Vec) :
    input v ∈ Set.range (truncatedReindex (ι := Unit) ℤ 1 θ) ↔
      RebaseImageCondition ℤ Unit θ v := by
  rw [mem_range_firstOrderReindex_iff, input, AlgEquiv.apply_symm_apply,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

private theorem omitted : (0 : Fin 3) ∉ Set.range dropZero.toOrderHom := by
  rintro ⟨v, hv⟩
  fin_cases v <;> exact (by decide : ¬ _) hv

private theorem drop_support (b : Fin 2) : b.succ ∈ Set.range dropZero.toOrderHom := by
  fin_cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

example : input first ∈ Set.range (truncatedReindex (ι := Unit) ℤ 1 throughZero) := by
  apply (input_in_image throughZero first).mpr
  constructor
  · intro b i hb
    cases i
    fin_cases b
    · exact (hb ⟨1, rfl⟩).elim
    · simp [first]
  · intro h
    exact (h ⟨0, rfl⟩).elim

example : input second ∉ Set.range (truncatedReindex (ι := Unit) ℤ 1 throughZero) := by
  rw [input_in_image]
  intro h
  have hnot : (2 : Fin 3) ∉ Set.range throughZero.toOrderHom := by
    rintro ⟨v, hv⟩
    fin_cases v <;> exact (by decide : ¬ _) hv
  have hz := h.1 (1 : Fin 2) () hnot
  simp [second] at hz

example : input first ∉ Set.range (truncatedReindex (ι := Unit) ℤ 1 dropZero) := by
  rw [input_in_image]
  intro h
  have hz := h.2 omitted ()
  simp [Fin.sum_univ_two, first] at hz

example : input signed ∈ Set.range (truncatedReindex (ι := Unit) ℤ 1 dropZero) := by
  apply (input_in_image dropZero signed).mpr
  constructor
  · intro b i hb
    exact (hb (drop_support b)).elim
  · intro _ i
    cases i
    simp [Fin.sum_univ_two, signed, first, second]

private def signedSource : TruncatedCoordinateRing ℤ Unit 1 Edge :=
  (firstOrderSquareZeroEquiv ℤ Unit Edge).symm
    (TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr (Finsupp.single ((0 : Fin 1), ()) 3))

example : truncatedReindex ℤ 1 dropZero signedSource = input signed := by
  have hlinear : rebaseLinear ℤ Unit dropZero (Finsupp.single ((0 : Fin 1), ()) 3) = signed := by
    rw [rebaseLinear, Finsupp.linearCombination_single]
    change (3 : ℤ) • (Finsupp.single ((1 : Fin 2), ()) 1 - Finsupp.single (0, ()) 1) = _
    rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  apply (firstOrderSquareZeroEquiv ℤ Unit Triangle).injective
  apply TrivSqZeroExt.ext
  · rw [firstOrderSquareZeroEquiv_reindex_fst ℤ Unit dropZero signedSource]
    simp only [input, signedSource, AlgEquiv.apply_symm_apply,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  · rw [firstOrderSquareZeroEquiv_reindex_snd ℤ Unit dropZero signedSource]
    simp only [input, signedSource, AlgEquiv.apply_symm_apply,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, hlinear]

example : (firstOrderSquareZeroEquiv ℤ Unit Triangle (input signed)).fst = 7 := by
  rw [input, AlgEquiv.apply_symm_apply,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

example : (firstOrderSquareZeroEquiv ℤ Unit Triangle (input signed)).snd (0, ()) = -3 ∧
    (firstOrderSquareZeroEquiv ℤ Unit Triangle (input signed)).snd (1, ()) = 3 := by
  rw [input, AlgEquiv.apply_symm_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr, zero_add]
  simp [signed, first, second]

example : (Finsupp.single ((1 : Fin 2), true) (3 : ℤ) - Finsupp.single (0, false) 3) ∉
    LinearMap.range (rebaseLinear ℤ Bool dropZero) := by
  rw [mem_range_rebaseLinear_iff]
  intro h
  have hz := h.2 omitted false
  simp [Fin.sum_univ_two] at hz

end PairwiseNeighbourFirstOrderRebaseImageTest
