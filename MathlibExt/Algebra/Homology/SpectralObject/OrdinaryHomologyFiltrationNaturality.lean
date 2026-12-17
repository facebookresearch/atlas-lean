/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentImageNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.FiniteInfinityOrdinaryHomology

/-!
# Coefficient maps on ordinary homology filtrations

The interval quotient maps of a cochain-diagram transformation commute
with the full-interval comparison. Its spectral image maps consequently
define a filtered morphism whose underlying map is the ordinary homology
map of the actual top-complex component. Identity, composition and the
colimit reader retain those same maps; no invertibility or strictness of
the coefficient transformation is required.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v w

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderBot I] [OrderTop I]
  {F G H : I ⥤ CochainComplex C ℤ}

/-- **Full quotient projection.** With a zero bottom complex, the cokernel projection
followed by the full-interval comparison is the identity of the top complex.

Source: derived here. -/
@[reassoc]
theorem filteredComplexFullIntervalIso_π
    (hF0 : IsZero (F.obj (⊥ : I))) :
    cokernel.π (F.map (stableIntervalFull : (⊥ : I) ⟶ (⊤ : I))) ≫
        (filteredComplexFullIntervalIso F hF0).hom = 𝟙 (F.obj (⊤ : I)) := by
  simp only [filteredComplexFullIntervalIso, Iso.trans_hom, Category.assoc,
    π_comp_cokernelIsoOfEq_hom_assoc, cokernelZeroIsoTarget_hom, cokernel.π_desc]

/-- **Naturality of the full quotient.** An arbitrary diagram transformation induces
the actual upper-endpoint map under the canonical full-interval comparisons.

Source: derived here. -/
@[reassoc]
theorem filteredComplexFullIntervalIso_naturality
    (hF0 : IsZero (F.obj (⊥ : I))) (hG0 : IsZero (G.obj (⊥ : I)))
    (η : F ⟶ G) :
    (intervalQuotientNatTrans η).app
        (mk₁ (stableIntervalFull : (⊥ : I) ⟶ (⊤ : I))) ≫
          (filteredComplexFullIntervalIso G hG0).hom =
      (filteredComplexFullIntervalIso F hF0).hom ≫ η.app (⊤ : I) := by
  apply (cancel_epi
    (cokernel.π (F.map (stableIntervalFull : (⊥ : I) ⟶ (⊤ : I))))).1
  rw [← Category.assoc, intervalQuotientNatTrans_π, Category.assoc,
    filteredComplexFullIntervalIso_π, Category.comp_id,
    ← Category.assoc, filteredComplexFullIntervalIso_π, Category.id_comp]

/-- **Naturality on ordinary homology.** The same full-interval square gives the
ordinary map $H^n(\eta_{\top})$ after applying homology.

Source: derived here. -/
@[reassoc]
theorem filteredComplexAbutmentIso_naturality
    (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : I} (f : i ⟶ j), Mono (G.map f))
    (hF0 : IsZero (F.obj (⊥ : I))) (hG0 : IsZero (G.obj (⊥ : I)))
    (η : F ⟶ G) (n : ℤ) :
    abutmentImageUnderlyingMap (ofMonicComplexDiagramMap hF hG η) n ≫
        (filteredComplexAbutmentIso G hG hG0 n).hom =
      (filteredComplexAbutmentIso F hF hF0 n).hom ≫
        HomologicalComplex.homologyMap (η.app (⊤ : I)) n := by
  let U := HomologicalComplex.homologyFunctor C (.up ℤ) n
  change U.map ((intervalQuotientNatTrans η).app
      (mk₁ (stableIntervalFull : (⊥ : I) ⟶ (⊤ : I)))) ≫
        U.map ((filteredComplexFullIntervalIso G hG0).hom) =
      U.map ((filteredComplexFullIntervalIso F hF0).hom) ≫ U.map (η.app (⊤ : I))
  rw [← U.map_comp, ← U.map_comp, filteredComplexFullIntervalIso_naturality]

/-- **Filtered ordinary homology map.** A transformation of monomorphic diagrams
with zero bottoms induces a filtered morphism on $H^n(F_{\top})\to H^n(G_{\top})$.
Its cut maps are the canonical spectral image maps, and its underlying map is
the ordinary homology map of $\eta_{\top}$.

Source: derived here. -/
def filteredComplexOrdinaryHomologyMap
    (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : I} (f : i ⟶ j), Mono (G.map f))
    (hF0 : IsZero (F.obj (⊥ : I))) (hG0 : IsZero (G.obj (⊥ : I)))
    (η : F ⟶ G) (n : ℤ) :
    filteredComplexOrdinaryHomology F hF hF0 n ⟶
      filteredComplexOrdinaryHomology G hG hG0 n :=
  FilteredObject.homMk (HomologicalComplex.homologyMap (η.app (⊤ : I)) n)
    (fun i => abutmentImageCutMap (ofMonicComplexDiagramMap hF hG η) n i)
    (by
      intro i
      rw [filteredComplexOrdinaryHomology_ι, filteredComplexOrdinaryHomology_ι,
        ← Category.assoc, abutmentImageCutMap_ι, Category.assoc,
        filteredComplexAbutmentIso_naturality])

/-- **Underlying coefficient map.** Forgetting the ordinary homology filtration
retains $H^n(\eta_{\top})$ exactly.

Source: derived here. -/
@[simp]
theorem filteredComplexOrdinaryHomologyMap_hom
    (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : I} (f : i ⟶ j), Mono (G.map f))
    (hF0 : IsZero (F.obj (⊥ : I))) (hG0 : IsZero (G.obj (⊥ : I)))
    (η : F ⟶ G) (n : ℤ) :
    (filteredComplexOrdinaryHomologyMap hF hG hF0 hG0 η n).hom =
      HomologicalComplex.homologyMap (η.app (⊤ : I)) n := rfl

/-- **Cut coefficient map.** At each cut, the filtered coefficient is the actual
image map induced by the interval quotient transformation.

Source: derived here. -/
@[simp]
theorem filteredComplexOrdinaryHomologyMap_app
    (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : I} (f : i ⟶ j), Mono (G.map f))
    (hF0 : IsZero (F.obj (⊥ : I))) (hG0 : IsZero (G.obj (⊥ : I)))
    (η : F ⟶ G) (n : ℤ) (i : I) :
    (filteredComplexOrdinaryHomologyMap hF hG hF0 hG0 η n).natTrans.app i =
      abutmentImageCutMap (ofMonicComplexDiagramMap hF hG η) n i := rfl

/-- **Identity on ordinary filtered homology.** The identity diagram map induces
the identity of the ordinary homology filtration.

Source: derived here. -/
@[simp]
theorem filteredComplexOrdinaryHomologyMap_id
    (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
    (hF0 : IsZero (F.obj (⊥ : I))) (n : ℤ) :
    filteredComplexOrdinaryHomologyMap hF hF hF0 hF0 (𝟙 F) n =
      𝟙 (filteredComplexOrdinaryHomology F hF hF0 n) := by
  apply FilteredObject.hom_ext
  exact (HomologicalComplex.homologyFunctor C (.up ℤ) n).map_id _

/-- **Composition on ordinary filtered homology.** Arbitrary composable diagram
transformations act through their ordinary composite homology maps.

Source: derived here. -/
@[simp]
theorem filteredComplexOrdinaryHomologyMap_comp
    (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : I} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : I} (f : i ⟶ j), Mono (H.map f))
    (hF0 : IsZero (F.obj (⊥ : I))) (hG0 : IsZero (G.obj (⊥ : I)))
    (hH0 : IsZero (H.obj (⊥ : I))) (η : F ⟶ G) (θ : G ⟶ H) (n : ℤ) :
    filteredComplexOrdinaryHomologyMap hF hH hF0 hH0 (η ≫ θ) n =
      filteredComplexOrdinaryHomologyMap hF hG hF0 hG0 η n ≫
        filteredComplexOrdinaryHomologyMap hG hH hG0 hH0 θ n := by
  apply FilteredObject.hom_ext
  exact (HomologicalComplex.homologyFunctor C (.up ℤ) n).map_comp _ _

/-- **Coefficient map on colimits.** The map induced by the cut coefficients on
the inclusion colimit is the same ordinary homology map $H^n(\eta_{\top})$.

Source: derived here. -/
theorem filteredComplexOrdinaryHomologyMap_colimit
    (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : I} (f : i ⟶ j), Mono (G.map f))
    (hF0 : IsZero (F.obj (⊥ : I))) (hG0 : IsZero (G.obj (⊥ : I)))
    (η : F ⟶ G) (n : ℤ) :
    (filteredComplexOrdinaryHomologyIsColimit F hF hF0 n).desc
        { pt := (G.obj (⊤ : I)).homology n
          ι := (filteredComplexOrdinaryHomologyMap hF hG hF0 hG0 η n).natTrans ≫
            (filteredComplexOrdinaryHomology G hG hG0 n).filtration.ι } =
      HomologicalComplex.homologyMap (η.app (⊤ : I)) n :=
  Filtration.fullTopCocone_filteredMap_desc
    (filteredComplexOrdinaryHomologyMap hF hG hF0 hG0 η n)

end CategoryTheory.Abelian.SpectralObject
