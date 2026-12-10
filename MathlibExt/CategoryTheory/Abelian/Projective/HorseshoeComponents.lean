/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Projective.Horseshoe

/-! # The actual split component row of a projective horseshoe -/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution.HorseshoeData

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S : ShortComplex C} {hS : S.ShortExact}
  {P₁ : ProjectiveResolution S.X₁} {P₃ : ProjectiveResolution S.X₃}
  (H : HorseshoeData hS P₁ P₃)

/-- Evaluate the actual inclusion and projection in resolution degree `n`. -/
def componentShortComplex (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (H.i.f n) (H.p.f n) (by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      HomologicalComplex.congr_hom H.zero n)

namespace Spec

variable {H} (s : H.Spec)

/-- The stored endpoint coordinates identify the actual row with the
standard biproduct row. -/
def componentShortComplexIso (n : ℕ) :
    H.componentShortComplex n ≅
      ShortComplex.mk
        (biprod.inl : P₁.complex.X n ⟶ P₁.complex.X n ⊞ P₃.complex.X n)
        biprod.snd (by simp) :=
  ShortComplex.isoMk (Iso.refl _) (s.middleXIso n) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.id_comp] using (s.i_f n).symm)
    (by
      have hp : (s.middleXIso n).hom ≫ biprod.snd = H.p.f n := by
        rw [← s.p_f n]
        simp
      simpa only [Iso.refl_hom, Category.comp_id] using hp)

/-- The splitting belongs to the actual horseshoe component, rather than
an independently supplied split row. -/
def componentSplitting (n : ℕ) : (H.componentShortComplex n).Splitting :=
  ShortComplex.Splitting.ofIso
    (ShortComplex.Splitting.ofHasBinaryBiproduct (P₁.complex.X n) (P₃.complex.X n))
    (s.componentShortComplexIso n).symm

theorem componentShortExact (n : ℕ) : (H.componentShortComplex n).ShortExact :=
  (s.componentSplitting n).shortExact

@[simp]
theorem componentSplitting_r (n : ℕ) :
    (s.componentSplitting n).r = (s.middleXIso n).hom ≫ biprod.fst := by
  simp [componentSplitting, ShortComplex.Splitting.ofIso,
    ShortComplex.Splitting.ofHasBinaryBiproduct, componentShortComplexIso]

@[simp]
theorem componentSplitting_s (n : ℕ) :
    (s.componentSplitting n).s = biprod.inr ≫ (s.middleXIso n).inv := by
  simp [componentSplitting, ShortComplex.Splitting.ofIso,
    ShortComplex.Splitting.ofHasBinaryBiproduct, componentShortComplexIso]

end Spec

end CategoryTheory.ProjectiveResolution.HorseshoeData
