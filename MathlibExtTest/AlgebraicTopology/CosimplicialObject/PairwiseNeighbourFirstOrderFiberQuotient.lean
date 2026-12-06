/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderFiberQuotient

/-!
The degeneracy `σ 1 : [3] → [2]` identifies vertices 1 and 2. The signed difference of
those two displacements is killed, while scalar `7` and coefficient `3` in the third
displacement survive. Its face section supplies a representative of the inverse image.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourFirstOrderFiberQuotientTest

private abbrev source := ⦋3⦌
private abbrev target := ⦋2⦌
private abbrev collapse : source ⟶ target := SimplexCategory.σ 1
private abbrev face : target ⟶ source := SimplexCategory.δ 1
private abbrev A := TruncatedCoordinateRing ℤ Unit 1 source
private abbrev B := TruncatedCoordinateRing ℤ Unit 1 target
private abbrev relations := firstOrderFiberIdeal ℤ Unit collapse

private instance : relations.IsTwoSided := firstOrderFiberIdeal_isTwoSided ℤ Unit collapse

private theorem collapse_surjective : Function.Surjective collapse.toOrderHom :=
  SimplexCategory.epi_iff_surjective.mp inferInstance

private theorem face_section : face ≫ collapse = 𝟙 target :=
  SimplexCategory.δ_comp_σ_self (i := (1 : Fin 3))

private def x (b : Fin 3) : A := truncation ℤ Unit 1 source (coord ℤ b ())
private def y (b : Fin 2) : B := truncation ℤ Unit 1 target (coord ℤ b ())
private def signed : A := x 1 - x 0
private def sourceInput : A := algebraMap ℤ A 7 + signed + (3 : ℤ) • x 2
private def targetInput : B := algebraMap ℤ B 7 + (3 : ℤ) • y 1
private def sectionInput : A := algebraMap ℤ A 7 + (3 : ℤ) • x 2

private def comparison : (A ⧸ relations) ≃ₐ[ℤ] B :=
  firstOrderFiberQuotientEquiv ℤ Unit collapse collapse_surjective

private theorem signed_mem : signed ∈ relations := Ideal.subset_span ⟨2, 1, (), rfl, rfl⟩

example : Ideal.Quotient.mk relations signed = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr signed_mem

private theorem signed_coefficients :
    (firstOrderSquareZeroEquiv ℤ Unit source signed).snd (0, ()) = -1 ∧
    (firstOrderSquareZeroEquiv ℤ Unit source signed).snd (1, ()) = 1 := by
  have project (b : Fin 3) : firstOrderSquareZeroEquiv ℤ Unit source (x b) =
      TrivSqZeroExt.inr (Finsupp.single (b, ()) 1) :=
    firstOrderToSquareZero_coord ℤ Unit source b ()
  rw [signed, map_sub, project 1, project 0, ← TrivSqZeroExt.inr_sub, TrivSqZeroExt.snd_inr]
  simp

example : sourceInput ≠ sectionInput := by
  intro h
  have hs : signed = 0 := by
    unfold sourceInput sectionInput at h
    exact add_left_cancel ((add_right_cancel h).trans (add_zero _).symm)
  have hcoord := signed_coefficients.1
  rw [hs, map_zero] at hcoord
  have impossible : (0 : ℤ) = -1 := hcoord
  simp at impossible

private theorem collapse_survivor : truncatedReindex ℤ 1 collapse (x 2) = y 1 := by
  have h := truncatedReindex_coord ℤ 1 collapse (2 : Fin 3) ()
  change truncatedReindex ℤ 1 collapse (x 2) =
    y 1 - truncation ℤ Unit 1 target (vertex ℤ (0 : Fin 3) ()) at h
  rwa [vertex_zero, map_zero, sub_zero] at h

private theorem collapse_signed : truncatedReindex ℤ 1 collapse signed = 0 := by
  have h₀ := truncatedReindex_coord ℤ 1 collapse (0 : Fin 3) ()
  have h₁ := truncatedReindex_coord ℤ 1 collapse (1 : Fin 3) ()
  change truncatedReindex ℤ 1 collapse (x 0) =
    y 0 - truncation ℤ Unit 1 target (vertex ℤ (0 : Fin 3) ()) at h₀
  change truncatedReindex ℤ 1 collapse (x 1) =
    y 0 - truncation ℤ Unit 1 target (vertex ℤ (0 : Fin 3) ()) at h₁
  rw [signed, map_sub, h₁, h₀, sub_self]

example : signed ∈ RingHom.ker (truncatedReindex ℤ 1 collapse).toRingHom := by
  rw [ker_firstOrderReindex_eq_fiberIdeal ℤ Unit collapse collapse_surjective]
  exact signed_mem

private theorem source_rebases : truncatedReindex ℤ 1 collapse sourceInput = targetInput := by
  simp only [sourceInput, targetInput, map_add, map_smul, AlgHom.commutes, collapse_signed,
    add_zero, collapse_survivor]

private theorem section_survivor : truncatedReindex ℤ 1 face (y 1) = x 2 := by
  have h := truncatedReindex_coord ℤ 1 face (1 : Fin 2) ()
  change truncatedReindex ℤ 1 face (y 1) =
    x 2 - truncation ℤ Unit 1 source (vertex ℤ (0 : Fin 4) ()) at h
  rwa [vertex_zero, map_zero, sub_zero] at h

private theorem target_lifts : truncatedReindex ℤ 1 face targetInput = sectionInput := by
  simp only [targetInput, sectionInput, map_add, map_smul, AlgHom.commutes, section_survivor]

example : comparison (Ideal.Quotient.mk relations sourceInput) = targetInput := by
  exact (firstOrderFiberQuotientEquiv_mk ℤ Unit collapse collapse_surjective sourceInput).trans
    source_rebases

example : comparison.symm targetInput = Ideal.Quotient.mk relations sourceInput := by
  rw [← source_rebases]
  exact firstOrderFiberQuotientEquiv_symm_reindex ℤ Unit collapse collapse_surjective sourceInput

example : comparison.symm targetInput = Ideal.Quotient.mk relations sectionInput := by
  have h := firstOrderFiberQuotientEquiv_symm_section ℤ Unit collapse collapse_surjective
    face_section targetInput
  rwa [target_lifts] at h

example : firstOrderSquareZeroEquiv ℤ Unit target targetInput =
    TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr (Finsupp.single ((1 : Fin 2), ()) 3) := by
  have h : firstOrderSquareZeroEquiv ℤ Unit target (y 1) =
      TrivSqZeroExt.inr (Finsupp.single ((1 : Fin 2), ()) 1) :=
    firstOrderToSquareZero_coord ℤ Unit target 1 ()
  rw [targetInput, map_add, map_smul, AlgEquiv.commutes, h]
  change TrivSqZeroExt.inl (7 : ℤ) +
    (3 : ℤ) • TrivSqZeroExt.inrHom ℤ _ (Finsupp.single ((1 : Fin 2), ()) 1) = _
  rw [← (TrivSqZeroExt.inrHom ℤ _).map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

example : x 0 ∈ firstOrderFiberIdeal ℤ Unit (SimplexCategory.σ 0 : source ⟶ target) := by
  have h : x 0 - truncation ℤ Unit 1 source (vertex ℤ (0 : Fin 4) ()) ∈
      firstOrderFiberIdeal ℤ Unit (SimplexCategory.σ 0 : source ⟶ target) :=
    Ideal.subset_span ⟨1, 0, (), rfl, rfl⟩
  rwa [vertex_zero, map_zero, sub_zero] at h

example : truncatedReindex ℤ 1 (SimplexCategory.σ 0 : source ⟶ target) (x 0) = 0 := by
  have h := truncatedReindex_coord ℤ 1 (SimplexCategory.σ 0 : source ⟶ target) (0 : Fin 3) ()
  let z := truncation ℤ Unit 1 target (vertex ℤ (0 : Fin 3) ())
  change truncatedReindex ℤ 1 (SimplexCategory.σ 0 : source ⟶ target) (x 0) = z - z at h
  exact h.trans (sub_self z)

end PairwiseNeighbourFirstOrderFiberQuotientTest
