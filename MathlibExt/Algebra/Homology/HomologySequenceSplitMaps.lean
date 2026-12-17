/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequenceTwoOutOfThree
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Original split-sequence maps and middle quasi-isomorphisms

The sequence is the actual biproduct inclusion and projection of ordinary
complexes. Its splitting is the native first projection and second inclusion.
The map of sequences is the native biproduct map of the supplied outer arrows.
The middle quasi-isomorphism follows from the long exact sequence criterion.
Composition in these formulas uses diagram order \(a\,;\,b\): first \(a\), then \(b\).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex.HomologySequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} {c : ComplexShape I}

/-- **Original split sequence of two ordinary complexes.**

For \(K,L\), use the actual short complex
\(K\xrightarrow{\mathrm{inl}}K\oplus L\xrightarrow{\mathrm{snd}}L\).

Source: derived here.
-/
def splitSequence (K L : HomologicalComplex C c) :
    ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (biprod.inl : K ⟶ K ⊞ L) biprod.snd biprod.inl_snd

/-- **Native splitting of the original biproduct sequence.**

The retraction is \(\mathrm{fst}\), the section is \(\mathrm{inr}\), and
\(\mathrm{fst}\,;\,\mathrm{inl}+\mathrm{snd}\,;\,\mathrm{inr}=1\) is the native
binary biproduct total identity.

Source: derived here.
-/
def splitSequenceSplitting (K L : HomologicalComplex C c) :
    (splitSequence K L).Splitting where
  r := biprod.fst
  s := biprod.inr
  f_r := biprod.inl_fst
  s_g := biprod.inr_snd
  id := by
    apply biprod.hom_ext
    · simp only [Preadditive.add_comp, Category.assoc, biprod.inl_fst,
        biprod.inr_fst, Category.comp_id, CategoryTheory.Limits.comp_zero,
        add_zero, Category.id_comp]
    · simp only [Preadditive.add_comp, Category.assoc, biprod.inl_snd,
        biprod.inr_snd, Category.comp_id, CategoryTheory.Limits.comp_zero,
        zero_add, Category.id_comp]

/-- **Original short exact biproduct sequence.**

For arbitrary ordinary \(K,L\), the actual split sequence is short exact.

Source: derived here.
-/
theorem splitSequence_shortExact (K L : HomologicalComplex C c) :
    (splitSequence K L).ShortExact :=
  (splitSequenceSplitting K L).shortExact

/-- **Actual sequence map of two ordinary arrows.**

For \(f:K\to K'\) and \(g:L\to L'\), the middle arrow is the native
\(f\oplus g\); its two squares are the biproduct projection laws.

Source: derived here.
-/
def splitSequenceMap {K K' L L' : HomologicalComplex C c} (f : K ⟶ K') (g : L ⟶ L') :
    splitSequence K L ⟶ splitSequence K' L' where
  τ₁ := f
  τ₂ := biprod.map f g
  τ₃ := g
  comm₁₂ := by simp only [splitSequence, biprod.inl_map]
  comm₂₃ := by simp only [splitSequence, biprod.map_snd]

/-- **Original middle quasi-isomorphism of a biproduct sequence map.**

For actual quasi-isomorphisms \(f,g\), the native \(f\oplus g\) is a
quasi-isomorphism, earned from the original short exact sequence.

Source: derived here.
-/
theorem quasiIso_biprodMap_of_original_sequence
    {K K' L L' : HomologicalComplex C c} (f : K ⟶ K') (g : L ⟶ L')
    (hf : QuasiIso f) (hg : QuasiIso g) : QuasiIso (biprod.map f g) :=
  quasiIso_middle (splitSequenceMap f g)
    (splitSequence_shortExact K L) (splitSequence_shortExact K' L') hf hg

/-- **Native first inclusion of the original sequence map.**

The actual square is \(\mathrm{inl}\,;\,(f\oplus g)=f\,;\,\mathrm{inl}\).

Source: derived here.
-/
@[reassoc]
theorem splitSequenceMap_inl
    {K K' L L' : HomologicalComplex C c} (f : K ⟶ K') (g : L ⟶ L') :
    (biprod.inl : K ⟶ K ⊞ L) ≫ (splitSequenceMap f g).τ₂ =
      f ≫ (biprod.inl : K' ⟶ K' ⊞ L') :=
  biprod.inl_map f g

/-- **Native last projection of the original sequence map.**

The actual square is \((f\oplus g)\,;\,\mathrm{snd}=\mathrm{snd}\,;\,g\).

Source: derived here.
-/
@[reassoc]
theorem splitSequenceMap_snd
    {K K' L L' : HomologicalComplex C c} (f : K ⟶ K') (g : L ⟶ L') :
    (splitSequenceMap f g).τ₂ ≫ (biprod.snd : K' ⊞ L' ⟶ L') =
      (biprod.snd : K ⊞ L ⟶ L) ≫ g :=
  biprod.map_snd f g

end HomologicalComplex.HomologySequence
