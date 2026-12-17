/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Additive

/-!
# Naturality of complex composition in the first coefficient functor

A transformation \(\alpha:F\to F'\) acts on a complex before the
second coefficient functor \(G\). The existing comparison between
\((GF)(K)\) and \(G(F(K))\) retains that same component map.
The statement holds for every complex shape and zero-preserving functor.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

universe uC vC uD vD uE vE w

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  {F F' : C ⥤ D} [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms]
  (G : D ⥤ E) [G.PreservesZeroMorphisms]
  {ι : Type w} (c : ComplexShape ι)

/-- **First-coefficient inverse complex-composition square.** Let \(C,D,E\) be categories with zero
morphisms. Let \(F,F':C\to D\) and \(G:D\to E\) preserve zero morphisms, \(\alpha:F\to F'\), and
\(c\) any complex shape. For a complex \(K\), write \(F_c,G_c\) for the induced complex functors
and \(c_F(K):G_c(F_cK)\cong(GF)_cK\) for the native composition comparison. Here \(GF=G\circ
F\), and \(\alpha G:GF\to GF'\) is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in
C\).

Write \(\alpha_c(K):F_cK\to F'_cK\) for the coefficient map. The displayed maps have common type
\((GF)_cK\to G_c(F'_cK)\).

\((\alpha G)_c(K)\gg c_{F'}(K)^{-1}=c_F(K)^{-1}\gg G_c(\alpha_c(K)).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem mapHomologicalComplexCompIso_inv_first_coefficient_naturality
    (α : F ⟶ F') (K : HomologicalComplex C c) :
    (NatTrans.mapHomologicalComplex (whiskerRight α G) c).app K ≫
        ((mapHomologicalComplexCompIso (Iso.refl (F' ⋙ G)) c).app K).inv =
      ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K).inv ≫
        (G.mapHomologicalComplex c).map ((NatTrans.mapHomologicalComplex α c).app K) := by
  ext i
  change G.map (α.app (K.X i)) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (α.app (K.X i))
  simp only [Category.comp_id, Category.id_comp]

/-- **First-coefficient forward complex-composition square.** Let \(C,D,E\) be categories with zero
morphisms. Let \(F,F':C\to D\) and \(G:D\to E\) preserve zero morphisms, \(\alpha:F\to F'\), and
\(c\) any complex shape. For a complex \(K\), write \(F_c,G_c\) for the induced complex functors
and \(c_F(K):G_c(F_cK)\cong(GF)_cK\) for the native composition comparison. Here \(GF=G\circ
F\), and \(\alpha G:GF\to GF'\) is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in
C\).

Write \(\alpha_c(K)\) for the original complex coefficient map. Both sides map \(G_c(F_cK)\) to
\((GF')_cK\).

\(G_c(\alpha_c(K))\gg c_{F'}(K)=c_F(K)\gg(\alpha G)_c(K).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem mapHomologicalComplexCompIso_hom_first_coefficient_naturality
    (α : F ⟶ F') (K : HomologicalComplex C c) :
    (G.mapHomologicalComplex c).map ((NatTrans.mapHomologicalComplex α c).app K) ≫
        ((mapHomologicalComplexCompIso (Iso.refl (F' ⋙ G)) c).app K).hom =
      ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K).hom ≫
        (NatTrans.mapHomologicalComplex (whiskerRight α G) c).app K := by
  ext i
  change G.map (α.app (K.X i)) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (α.app (K.X i))
  simp only [Category.comp_id, Category.id_comp]

end CategoryTheory.Functor
