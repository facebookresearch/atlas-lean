/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationCoefficientEndpoints

/-!
# Natural coefficient endpoint functors of native smart truncations

A right-exact additive coefficient functor gives a natural comparison after
actual smart upper truncation. A left-exact additive functor gives the lower
comparison. These are uniform versions of the preceding local cokernel/kernel
statements. Natural transformations of coefficient functors commute with the
comparisons, without an invertibility assumption.

Source: native truncation functors and the proved actual endpoint comparisons.
The truncation is applied to the original complex before the coefficient functor.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Right-exact coefficient comparison of actual upper truncation functors.**
For abelian `C : Type uC`, `Category.{vC} C`, abelian `D : Type uD`,
`Category.{vD} D`, additive `F : C ⥤ D` preserving finite colimits, and `n : ℤ`,
the natural isomorphism of functors on actual integer cochains is
\[
  H^n\circ F\circ\tau_{\le n}\ \cong\ F\circ H^n.
\]
Here the first `F` denotes its native mapped-complex functor.

Source: native `embeddingUpIntLE.truncLEFunctor`, actual endpoint isomorphisms,
and their source naturality; only right exactness is used. -/
noncomputable def upperSmartEndpointFunctorIso (F : C ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] (n : ℤ) :
    (embeddingUpIntLE n).truncLEFunctor C ⋙ F.mapHomologicalComplex (.up ℤ) ⋙
        homologyFunctor D (.up ℤ) n ≅ homologyFunctor C (.up ℤ) n ⋙ F :=
  NatIso.ofComponents (fun K ↦ upperSmartEndpointIso K F n)
    (fun φ ↦ upperSmartEndpointIso_naturality φ F n)

/-- **Left-exact coefficient comparison of actual lower truncation functors.**
For the same abelian categories and morphism universes, additive `F : C ⥤ D`
preserving finite limits, and `n : ℤ`, the actual natural isomorphism is
\[
  H^n\circ F\circ\tau_{\ge n}\ \cong\ F\circ H^n.
\]
No preservation of cokernels or all homology by `F` is asserted.

Source: native `embeddingUpIntGE.truncGEFunctor` and the proved lower endpoint
isomorphisms with actual source naturality. -/
noncomputable def lowerSmartEndpointFunctorIso (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (n : ℤ) :
    (embeddingUpIntGE n).truncGEFunctor C ⋙ F.mapHomologicalComplex (.up ℤ) ⋙
        homologyFunctor D (.up ℤ) n ≅ homologyFunctor C (.up ℤ) n ⋙ F :=
  NatIso.ofComponents (fun K ↦ lowerSmartEndpointIso K F n)
    (fun φ ↦ lowerSmartEndpointIso_naturality φ F n)

/-- **Upper endpoint naturality in a noninvertible coefficient transformation.**
For the same abelian categories, additive `F,G : C ⥤ D` preserving finite
colimits, arbitrary `τ : F ⟶ G`, and `n : ℤ`, the natural-transformations square is
\[
  H^n(\tau_{\tau_{\le n}(-)})\,e_G=e_F\,\tau_{H^n(-)}.
\]
The complex map is native `NatTrans.mapHomologicalComplex`.

Source: the actual componentwise upper endpoint coefficient square and native whiskering. -/
lemma upperSmartEndpointFunctorIso_coefficient {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G] (τ : F ⟶ G) (n : ℤ) :
    whiskerRight (whiskerLeft ((embeddingUpIntLE n).truncLEFunctor C)
        (NatTrans.mapHomologicalComplex τ (.up ℤ))) (homologyFunctor D (.up ℤ) n) ≫
        (upperSmartEndpointFunctorIso G n).hom =
      (upperSmartEndpointFunctorIso F n).hom ≫ whiskerLeft (homologyFunctor C (.up ℤ) n) τ := by
  apply NatTrans.ext'
  funext K
  exact upperSmartEndpointIso_coefficient K τ n

/-- **Lower endpoint naturality in a noninvertible coefficient transformation.**
For the same abelian categories, additive `F,G : C ⥤ D` preserving finite
limits, arbitrary `τ : F ⟶ G`, and `n : ℤ`, the actual square is
\[
  H^n(\tau_{\tau_{\ge n}(-)})\,e_G=e_F\,\tau_{H^n(-)}.
\]

Source: the actual lower endpoint coefficient square and native functor whiskering. -/
lemma lowerSmartEndpointFunctorIso_coefficient {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] (τ : F ⟶ G) (n : ℤ) :
    whiskerRight (whiskerLeft ((embeddingUpIntGE n).truncGEFunctor C)
        (NatTrans.mapHomologicalComplex τ (.up ℤ))) (homologyFunctor D (.up ℤ) n) ≫
        (lowerSmartEndpointFunctorIso G n).hom =
      (lowerSmartEndpointFunctorIso F n).hom ≫ whiskerLeft (homologyFunctor C (.up ℤ) n) τ := by
  apply NatTrans.ext'
  funext K
  exact lowerSmartEndpointIso_coefficient K τ n

end CochainComplex
