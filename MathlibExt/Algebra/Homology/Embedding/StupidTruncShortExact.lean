/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.AreComplementary
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Short exact sequences of complementary stupid truncations

Complementary shape embeddings give an inclusion and projection sequence of complexes. In each
degree one cut has the original term and the other has zero, so this sequence is degreewise
split and short exact.

The sequence is natural in the original complex. Its degreewise splitting need not commute
with the differential across the cut.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  {ι ι₁ ι₂ : Type*} {c : ComplexShape ι}
  {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
  (K L : HomologicalComplex C c) (φ : K ⟶ L)
  (e₁ : c₁.Embedding c) (e₂ : c₂.Embedding c)
  [e₁.IsRelIff] [e₂.IsRelIff] [e₁.IsTruncGE] [e₂.IsTruncLE]
  (ac : ComplexShape.Embedding.AreComplementary e₁ e₂)

include ac

/-- The stupid-truncation inclusion followed by the complementary projection is zero. -/
theorem ιStupidTrunc_πStupidTrunc :
    K.ιStupidTrunc e₁ ≫ K.πStupidTrunc e₂ = 0 := by
  ext i
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := ac.union i
  · have hzero := K.isZero_stupidTrunc_X e₂ (e₁.f j)
      (fun k => (ac.disjoint j k).symm)
    exact hzero.eq_of_tgt _ _
  · have hzero := K.isZero_stupidTrunc_X e₁ (e₂.f j) (ac.disjoint · j)
    exact hzero.eq_of_src _ _

/-- The original complex is the middle object of the complementary truncation sequence. -/
def stupidTruncShortComplex : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (K.ιStupidTrunc e₁) (K.πStupidTrunc e₂)
    (K.ιStupidTrunc_πStupidTrunc e₁ e₂ ac)

/-- Each degree of the complementary truncation sequence splits. -/
def stupidTruncShortComplexDegreeSplitting (i : ι) :
    ((K.stupidTruncShortComplex e₁ e₂ ac).map (eval C c i)).Splitting := by
  let S := (K.stupidTruncShortComplex e₁ e₂ ac).map (eval C c i)
  change S.Splitting
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := ac.union i
  · letI : IsIso S.f := K.isIso_ιStupidTrunc_f e₁ hj
    have hzero : IsZero S.X₃ := K.isZero_stupidTrunc_X e₂ i (fun k hk =>
      ac.disjoint j k (hj.trans hk.symm))
    exact
      { r := inv S.f
        s := 0
        f_r := by simp
        s_g := hzero.eq_of_src _ _
        id := by simp }
  · letI : IsIso S.g := K.isIso_πStupidTrunc_f e₂ hj
    have hzero : IsZero S.X₁ := K.isZero_stupidTrunc_X e₁ i (fun k hk =>
      ac.disjoint k j (hk.trans hj.symm))
    exact
      { r := 0
        s := inv S.g
        f_r := hzero.eq_of_src _ _
        s_g := by simp
        id := by simp }

/-- The complementary truncation sequence is short exact in the category of complexes. -/
theorem stupidTruncShortComplex_shortExact :
    (K.stupidTruncShortComplex e₁ e₂ ac).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  exact (K.stupidTruncShortComplexDegreeSplitting e₁ e₂ ac i).shortExact

/-- A complex morphism induces a morphism of the complementary truncation sequences. -/
def stupidTruncShortComplexMap :
    K.stupidTruncShortComplex e₁ e₂ ac ⟶
      L.stupidTruncShortComplex e₁ e₂ ac where
  τ₁ := stupidTruncMap φ e₁
  τ₂ := φ
  τ₃ := stupidTruncMap φ e₂
  comm₁₂ := ιStupidTrunc_naturality K L φ e₁
  comm₂₃ := (πStupidTrunc_naturality K L φ e₂).symm

@[simp]
theorem stupidTruncShortComplexMap_τ₂ :
    (stupidTruncShortComplexMap K L φ e₁ e₂ ac).τ₂ = φ := rfl

end HomologicalComplex
