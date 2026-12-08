/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.Braid
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic

/-!
# An exact braid with a nonzero integer diagonal

The upper diagonal is the inclusion of the first summand `ℤ → ℤ × ℤ` followed by
projection onto the second summand. The remaining braid terms are zero. Its required
exactness hypotheses are earned from the split direct-sum row and the surjective
projection; the diagonal conclusion is supplied by the general exact-braid theorem.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace ExactBraidIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev V := ModuleCat.of ℤ (ℤ × ℤ)
private def inclusion : Z ⟶ V := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private def projection : V ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
private def retraction : V ⟶ Z := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
private def sectionMap : Z ⟶ V := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)

private lemma inclusion_projection : inclusion ≫ projection = 0 := by
  ext x
  rfl

private instance : Epi projection :=
  (ModuleCat.epi_iff_surjective projection).2 (fun x => ⟨(0, x), rfl⟩)

private def row : ShortComplex C := ShortComplex.mk inclusion projection inclusion_projection

private def splitRow : row.Splitting where
  r := retraction
  s := sectionMap
  f_r := by ext x; rfl
  s_g := by ext x; rfl
  id := by
    ext v
    rcases v with ⟨x, y⟩
    change (x, 0) + (0, y) = (x, y)
    simp

private def braid : ExactBraid C where
  A := Z
  X := V
  P := Z
  Q := V
  R := Z
  B₁ := 0
  A₁ := 0
  X₁ := 0
  P₁ := 0
  Q₁ := 0
  B₂ := 0
  ax := inclusion
  aP := 𝟙 Z
  pB := 0
  bA := 0
  aP₁ := 0
  pB₂ := 0
  xQ := 𝟙 V
  qB := 0
  bX := 0
  xQ₁ := 0
  qB₂ := 0
  xR := projection
  rA := 0
  aX := 0
  pQ := inclusion
  qR := projection
  pQ₁ := 0
  z_pB_bA := by simp
  z_xQ_qB := by simp
  z_ax_xR := inclusion_projection
  z_bA_aP₁ := by simp
  z_qB_bX := by simp
  z_xR_rA := by simp
  z_rA_aX := by simp
  z_aP₁_pB₂ := by simp
  z_bX_xQ₁ := by simp
  hABB := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)
  hXBQ := (ShortComplex.exact_iff_epi _ rfl).2 inferInstance
  hXA₀ := splitRow.exact
  hABA := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)
  hXBB := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)
  hXAR := (ShortComplex.exact_iff_epi _ rfl).2 inferInstance
  hXAA := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)
  hABP₁ := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)
  hXBX := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)
  comm_aP := by simp
  comm_pB := by simp
  comm_xR := by simp
  comm_rA := by simp
  comm_bX := by simp
  comm_aP₁ := by simp
  comm_pB₂ := by simp
  zero_pq := inclusion_projection

example :
    (ComposableArrows.mk₄ braid.pQ braid.qR (braid.rA ≫ braid.aP₁) braid.pQ₁).Exact :=
  braid.exact

example : braid.pQ.hom (3 : ℤ) = (3, 0) := rfl

example : braid.qR.hom (5, 7) = (7 : ℤ) := rfl

example : braid.qR ≠ 0 := by
  intro h
  have hValue := congrArg (fun f : V ⟶ Z => f.hom (0, 7)) h
  change (7 : ℤ) = 0 at hValue
  norm_num at hValue

end ExactBraidIntegerTests
