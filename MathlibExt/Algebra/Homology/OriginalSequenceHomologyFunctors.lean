/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Actual homology and connecting functors on original short exact sequences

The source category consists of original short exact sequences of ordinary
complexes, with their actual short-complex morphisms. The three homology functors
read the original three terms in a specified degree. Their arrows and connecting
transformation are native homology maps and the native long exact boundary.
Identities, composition and naturality are therefore stated on the original
sequence objects, without a replacement model or assumed comparison outcome.
Composition in these formulas uses diagram order \(a\,;\,b\): first \(a\), then \(b\).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex.HomologySequence

universe u v w

variable (C : Type u) [Category.{v} C] [Abelian C]
    {I : Type w} (c : ComplexShape I)

/-- **Original short-exact-sequence category of ordinary complexes.**

Use the full subcategory of \(\mathrm{ShortComplex}(\mathrm{Complex}_c(C))\)
on actual short exact sequences.

Source: derived here.
-/
abbrev OriginalShortExactSequences := ShortExactSequence (HomologicalComplex C c)

/-- **Original first-term homology functor.**

The actual object is \(H_i(S_1)\), and an original sequence morphism is sent
to the native homology map of its first component.

Source: derived here.
-/
def sequenceHomologyFirst (i : I) : OriginalShortExactSequences C c ⥤ C :=
  (ShortComplex.shortExact (HomologicalComplex C c)).ι ⋙
    ShortComplex.π₁ ⋙ homologyFunctor C c i

/-- **Original middle-term homology functor.**

The actual object is \(H_i(S_2)\), and the actual arrow is \(H_i(φ_2)\).

Source: derived here.
-/
def sequenceHomologyMiddle (i : I) : OriginalShortExactSequences C c ⥤ C :=
  (ShortComplex.shortExact (HomologicalComplex C c)).ι ⋙
    ShortComplex.π₂ ⋙ homologyFunctor C c i

/-- **Original last-term homology functor.**

The actual object is \(H_i(S_3)\), and the actual arrow is \(H_i(φ_3)\).

Source: derived here.
-/
def sequenceHomologyLast (i : I) : OriginalShortExactSequences C c ⥤ C :=
  (ShortComplex.shortExact (HomologicalComplex C c)).ι ⋙
    ShortComplex.π₃ ⋙ homologyFunctor C c i

/-- **Original first homology arrow as a functor map.**

For the original full-subcategory arrow \(φ:S\to T\), the functor map is
exactly \(H_i(φ_1)\).

Source: derived here.
-/
theorem sequenceHomologyFirst_map (i : I)
    {S T : OriginalShortExactSequences C c} (φ : S ⟶ T) :
    (sequenceHomologyFirst C c i).map φ = homologyMap φ.hom.τ₁ i := rfl

/-- **Original middle homology arrow as a functor map.**

For the original sequence arrow \(φ\), the functor map is \(H_i(φ_2)\).

Source: derived here.
-/
theorem sequenceHomologyMiddle_map (i : I)
    {S T : OriginalShortExactSequences C c} (φ : S ⟶ T) :
    (sequenceHomologyMiddle C c i).map φ = homologyMap φ.hom.τ₂ i := rfl

/-- **Original last homology arrow as a functor map.**

For the original sequence arrow \(φ\), the functor map is \(H_i(φ_3)\).

Source: derived here.
-/
theorem sequenceHomologyLast_map (i : I)
    {S T : OriginalShortExactSequences C c} (φ : S ⟶ T) :
    (sequenceHomologyLast C c i).map φ = homologyMap φ.hom.τ₃ i := rfl

/-- **Original first homology sequence arrow.**

The natural transformation has component \(H_i(S.f):H_i(S_1)\to H_i(S_2)\).
Its naturality is the original first commutative square.

Source: derived here.
-/
def sequenceHomologyInclusion (i : I) :
    sequenceHomologyFirst C c i ⟶ sequenceHomologyMiddle C c i where
  app S := homologyMap S.obj.f i
  naturality φ := by
    simp only [sequenceHomologyFirst_map, sequenceHomologyMiddle_map,
      ← homologyMap_comp, φ.hom.comm₁₂]

/-- **Original last homology sequence arrow.**

The natural transformation has component \(H_i(S.g):H_i(S_2)\to H_i(S_3)\).
Its naturality is the original second commutative square.

Source: derived here.
-/
def sequenceHomologyProjection (i : I) :
    sequenceHomologyMiddle C c i ⟶ sequenceHomologyLast C c i where
  app S := homologyMap S.obj.g i
  naturality φ := by
    simp only [sequenceHomologyMiddle_map, sequenceHomologyLast_map,
      ← homologyMap_comp, φ.hom.comm₂₃]

/-- **Original connecting morphism as an actual natural transformation.**

For \(c(i,j)\), the component is the native original
\(\delta_S:H_i(S_3)\to H_j(S_1)\).

Source: derived here.
-/
def sequenceHomologyConnecting (i j : I) (hij : c.Rel i j) :
    sequenceHomologyLast C c i ⟶ sequenceHomologyFirst C c j where
  app S := S.property.δ i j hij
  naturality φ :=
    (δ_naturality φ.hom _ _ i j hij).symm

/-- **Original inclusion-projection composition is zero.**

The actual transformations satisfy \(H_i(f)\,;\,H_i(g)=0\) on every original
short exact sequence.

Source: derived here.
-/
theorem sequenceHomologyInclusion_comp_projection (i : I) :
    sequenceHomologyInclusion C c i ≫ sequenceHomologyProjection C c i = 0 := by
  ext S
  change homologyMap S.obj.f i ≫ homologyMap S.obj.g i = 0
  rw [← homologyMap_comp, S.obj.zero, homologyMap_zero]

/-- **Original projection-connecting composition is zero.**

For \(c(i,j)\), the actual transformations satisfy \(H_i(g)\,;\,\delta_S=0\).

Source: derived here.
-/
theorem sequenceHomologyProjection_comp_connecting (i j : I) (hij : c.Rel i j) :
    sequenceHomologyProjection C c i ≫ sequenceHomologyConnecting C c i j hij = 0 := by
  ext S
  exact S.property.comp_δ i j hij

/-- **Original connecting-inclusion composition is zero.**

For \(c(i,j)\), the actual transformations satisfy \(\delta_S\,;\,H_j(f)=0\).

Source: derived here.
-/
theorem sequenceHomologyConnecting_comp_inclusion (i j : I) (hij : c.Rel i j) :
    sequenceHomologyConnecting C c i j hij ≫ sequenceHomologyInclusion C c j = 0 := by
  ext S
  exact S.property.δ_comp i j hij

end HomologicalComplex.HomologySequence
