/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OriginalSequenceHomologyFunctors
public import MathlibExt.Algebra.Homology.ExactFunctorHomologySequenceNaturality

/-!
# Two-variable coefficient naturality of original long exact sequences

The original sequence arrow and the coefficient transformation give a genuine
commutative square of native mapped short complexes. The first, middle and last
homology rectangles follow by applying native homology to that square. The
connecting rectangle then uses the actual naturality of the mapped short exact
sequences. No map or isomorphism is supplied as an expected comparison outcome.
Composition in these formulas uses diagram order \(a\,;\,b\): first \(a\), then \(b\).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex.HomologySequence

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} {c : ComplexShape I}
    (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {S T : ShortComplex (HomologicalComplex C c)}

/-- **Actual mapped original sequence arrow.**

For an original \(φ:S\to T\), use the native short-complex functor on
\(F_c\), so its components are exactly \(F_c(φ_k)\).

Source: derived here.
-/
abbrev sequenceCoefficientMap (φ : S ⟶ T) :
    S.map (F.mapHomologicalComplex c) ⟶ T.map (F.mapHomologicalComplex c) :=
  (F.mapHomologicalComplex c).mapShortComplex.map φ

/-- **Original sequence coefficient-natural square.**

For \(η:F\to G\) and the actual sequence arrow \(φ:S\to T\),
\(F_c(φ)\,;\,η_T=η_S\,;\,G_c(φ)\) as native short-complex maps.

Source: derived here.
-/
theorem sequenceCoefficientMap_naturality (η : F ⟶ G) (φ : S ⟶ T) :
    sequenceCoefficientMap F φ ≫ T.mapNatTrans (NatTrans.mapHomologicalComplex η c) =
      S.mapNatTrans (NatTrans.mapHomologicalComplex η c) ≫ sequenceCoefficientMap G φ := by
  ext : 1
  · exact (NatTrans.mapHomologicalComplex η c).naturality φ.τ₁
  · exact (NatTrans.mapHomologicalComplex η c).naturality φ.τ₂
  · exact (NatTrans.mapHomologicalComplex η c).naturality φ.τ₃

/-- **Original first homology coefficient-natural rectangle.**

For the same actual arrows, the homology maps satisfy
\(H_i(F_cφ_1)\,;\,H_i(η_{T_1})=H_i(η_{S_1})\,;\,H_i(G_cφ_1)\).

Source: derived here.
-/
theorem sequenceCoefficientMap_homology_first (η : F ⟶ G) (φ : S ⟶ T) (i : I) :
    homologyMap ((F.mapHomologicalComplex c).map φ.τ₁) i ≫
        homologyMap ((NatTrans.mapHomologicalComplex η c).app T.X₁) i =
      homologyMap ((NatTrans.mapHomologicalComplex η c).app S.X₁) i ≫
        homologyMap ((G.mapHomologicalComplex c).map φ.τ₁) i := by
  rw [← homologyMap_comp, ← homologyMap_comp,
    (NatTrans.mapHomologicalComplex η c).naturality φ.τ₁]

/-- **Original middle homology coefficient-natural rectangle.**

The actual middle rectangle is
\(H_i(F_cφ_2)\,;\,H_i(η_{T_2})=H_i(η_{S_2})\,;\,H_i(G_cφ_2)\).

Source: derived here.
-/
theorem sequenceCoefficientMap_homology_middle (η : F ⟶ G) (φ : S ⟶ T) (i : I) :
    homologyMap ((F.mapHomologicalComplex c).map φ.τ₂) i ≫
        homologyMap ((NatTrans.mapHomologicalComplex η c).app T.X₂) i =
      homologyMap ((NatTrans.mapHomologicalComplex η c).app S.X₂) i ≫
        homologyMap ((G.mapHomologicalComplex c).map φ.τ₂) i := by
  rw [← homologyMap_comp, ← homologyMap_comp,
    (NatTrans.mapHomologicalComplex η c).naturality φ.τ₂]

/-- **Original last homology coefficient-natural rectangle.**

The actual last rectangle is
\(H_i(F_cφ_3)\,;\,H_i(η_{T_3})=H_i(η_{S_3})\,;\,H_i(G_cφ_3)\).

Source: derived here.
-/
theorem sequenceCoefficientMap_homology_last (η : F ⟶ G) (φ : S ⟶ T) (i : I) :
    homologyMap ((F.mapHomologicalComplex c).map φ.τ₃) i ≫
        homologyMap ((NatTrans.mapHomologicalComplex η c).app T.X₃) i =
      homologyMap ((NatTrans.mapHomologicalComplex η c).app S.X₃) i ≫
        homologyMap ((G.mapHomologicalComplex c).map φ.τ₃) i := by
  rw [← homologyMap_comp, ← homologyMap_comp,
    (NatTrans.mapHomologicalComplex η c).naturality φ.τ₃]

variable (hS : S.ShortExact) (hT : T.ShortExact)

/-- **Connecting rectangle for an original arrow and a coefficient transformation.**

For \(c(i,j)\),
\(\delta_{F(S)}\,;\,H_j(F_cφ_1)\,;\,H_j(η_{T_1})
 =H_i(η_{S_3})\,;\,H_i(G_cφ_3)\,;\,\delta_{G(T)}\).

Source: derived here.
-/
theorem sequenceCoefficientMap_connecting_rectangle
    (η : F ⟶ G) (φ : S ⟶ T) (i j : I) (hij : c.Rel i j) :
    (exactFunctorShortExact F hS).δ i j hij ≫
        homologyMap ((F.mapHomologicalComplex c).map φ.τ₁) j ≫
          homologyMap ((NatTrans.mapHomologicalComplex η c).app T.X₁) j =
      homologyMap ((NatTrans.mapHomologicalComplex η c).app S.X₃) i ≫
        homologyMap ((G.mapHomologicalComplex c).map φ.τ₃) i ≫
          (exactFunctorShortExact G hT).δ i j hij := by
  calc
    _ = homologyMap ((F.mapHomologicalComplex c).map φ.τ₃) i ≫
        (exactFunctorShortExact F hT).δ i j hij ≫
          homologyMap ((NatTrans.mapHomologicalComplex η c).app T.X₁) j := by
      rw [← Category.assoc,
        δ_naturality (sequenceCoefficientMap F φ)
          (exactFunctorShortExact F hS) (exactFunctorShortExact F hT) i j hij,
        Category.assoc]
    _ = homologyMap ((F.mapHomologicalComplex c).map φ.τ₃) i ≫
        homologyMap ((NatTrans.mapHomologicalComplex η c).app T.X₃) i ≫
          (exactFunctorShortExact G hT).δ i j hij := by
      rw [exactFunctorCoefficientSequenceMap_δ F G hT η i j hij]
    _ = _ := by
      rw [← Category.assoc, sequenceCoefficientMap_homology_last F G η φ i,
        Category.assoc]

/-- **Actual mapped sequence-map composition.**

For original \(S\xrightarrow{φ}T\xrightarrow{ψ}U\),
\(F_c(φ\,;\,ψ)=F_cφ\,;\,F_cψ\) as the actual native maps.

Source: derived here.
-/
theorem sequenceCoefficientMap_comp {U : ShortComplex (HomologicalComplex C c)}
    (φ : S ⟶ T) (ψ : T ⟶ U) :
    sequenceCoefficientMap F (φ ≫ ψ) =
      sequenceCoefficientMap F φ ≫ sequenceCoefficientMap F ψ :=
  (F.mapHomologicalComplex c).mapShortComplex.map_comp φ ψ

end HomologicalComplex.HomologySequence
