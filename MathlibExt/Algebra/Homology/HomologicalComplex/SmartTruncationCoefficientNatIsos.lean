/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationComparisonIsomorphisms

/-!
# Actual one-sided coefficient/truncation natural isomorphisms

The full upper coefficient comparison is invertible for a left-exact additive
coefficient functor, and the reverse lower comparison is invertible for a
right-exact additive coefficient functor. Their actual source naturality gives
natural isomorphisms of the native complex functors. No second exactness side is
introduced; the native kernel/cokernel conditions are stated on the correct side.

Source: the actual comparison complex morphisms, source and coefficient
naturality, and the proved componentwise one-sided comparison isomorphisms.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Left-exact coefficient functor commutes with actual upper smart truncation.**
For the stated abelian categories and morphism universes, additive
`F : C ⥤ D` preserving finite limits, and integer cut `n`, the actual natural
isomorphism is
\[
  F\circ\tau_{\le n}\cong\tau_{\le n}\circ F.
\]
Both uses of `F` are the native mapped-complex functor, with original term maps.

Source: native kernel preservation, full comparison isomorphy, and actual source naturality. -/
noncomputable def upperSmartCoefficientNatIso (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (n : ℤ) :
    (embeddingUpIntLE n).truncLEFunctor C ⋙ F.mapHomologicalComplex (.up ℤ) ≅
      F.mapHomologicalComplex (.up ℤ) ⋙ (embeddingUpIntLE n).truncLEFunctor D :=
  NatIso.ofComponents (fun K ↦ by
      letI := isIso_upperSmartCoefficientMorphism K F n
      exact asIso (upperSmartCoefficientMorphism K F n))
    (fun f ↦ upperSmartCoefficientMorphism_naturality f F n)

/-- **Right-exact coefficient functor commutes with actual lower smart truncation.**
For the same categories, additive `F : C ⥤ D` preserving finite colimits, and
integer cut `n`, the natural reverse comparison is
\[
  \tau_{\ge n}\circ F\cong F\circ\tau_{\ge n}.
\]
No kernel preservation or flatness assumption is made.

Source: native cokernel preservation and the actual reverse lower comparison isomorphisms. -/
noncomputable def lowerSmartCoefficientNatIso (F : C ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] (n : ℤ) :
    F.mapHomologicalComplex (.up ℤ) ⋙ (embeddingUpIntGE n).truncGEFunctor D ≅
      (embeddingUpIntGE n).truncGEFunctor C ⋙ F.mapHomologicalComplex (.up ℤ) :=
  NatIso.ofComponents (fun K ↦ by
      letI := isIso_lowerSmartCoefficientMorphism K F n
      exact asIso (lowerSmartCoefficientMorphism K F n))
    (fun f ↦ lowerSmartCoefficientMorphism_naturality f F n)

/-- **Upper comparison is natural in noninvertible left-exact coefficient transformations.**
For the same categories, additive left-exact `F,G`, arbitrary `τ : F ⟶ G`,
and cut `n`, the actual natural-transformations square is
\[
  \tau_{\tau_{\le n}(-)}\,\eta^+_G=\eta^+_F\,\tau_{\le n}(\tau_{(-)}).
\]

Source: actual coefficient naturality of the constructed upper complex morphisms. -/
lemma upperSmartCoefficientNatIso_coefficient {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] (τ : F ⟶ G) (n : ℤ) :
    whiskerLeft ((embeddingUpIntLE n).truncLEFunctor C) (τ.mapHomologicalComplex (.up ℤ)) ≫
        (upperSmartCoefficientNatIso G n).hom =
      (upperSmartCoefficientNatIso F n).hom ≫
        whiskerRight (τ.mapHomologicalComplex (.up ℤ)) ((embeddingUpIntLE n).truncLEFunctor D) := by
  apply NatTrans.ext'
  funext K
  exact upperSmartCoefficientMorphism_coefficient K τ n

/-- **Lower comparison is natural in noninvertible right-exact coefficient transformations.**
For the same categories, additive right-exact `F,G`, arbitrary `τ : F ⟶ G`,
and cut `n`,
\[
  \eta^-_F\,\tau_{\tau_{\ge n}(-)}=\tau_{\ge n}(\tau_{(-)})\,\eta^-_G.
\]

Source: the actual coefficient naturality of the native lower descent comparisons. -/
lemma lowerSmartCoefficientNatIso_coefficient {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G] (τ : F ⟶ G) (n : ℤ) :
    (lowerSmartCoefficientNatIso F n).hom ≫
        whiskerLeft ((embeddingUpIntGE n).truncGEFunctor C) (τ.mapHomologicalComplex (.up ℤ)) =
      whiskerRight (τ.mapHomologicalComplex (.up ℤ)) ((embeddingUpIntGE n).truncGEFunctor D) ≫
        (lowerSmartCoefficientNatIso G n).hom := by
  apply NatTrans.ext'
  funext K
  exact lowerSmartCoefficientMorphism_coefficient K τ n

end CochainComplex
