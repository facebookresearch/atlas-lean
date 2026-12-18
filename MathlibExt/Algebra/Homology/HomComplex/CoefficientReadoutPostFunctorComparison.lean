/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.NormalizedSingleClassFunctorComposition
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientHomologyReadout
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Actual coefficient readouts after an exact additive target functor

The original normalized class composition law and native exact homology comparison
identify the direct composite coefficient readout with the mapped original readout.
The formula retains the native comparison maps and needs no exactness of the
original coefficient functors or projectivity of their source objects.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local instance : G.PreservesHomology := exactCoefficientPreservesHomology G

private lemma exact_single_comparison_postFunctor (Q : D) (L : CochainComplex D ℤ) (n : ℤ)
    (y : CohomologyClass ((CochainComplex.singleFunctor D 0).obj Q) L n) :
    singleSourceHomologyComparison (G.obj Q) ((G.mapHomologicalComplex (.up ℤ)).obj L) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app Q)
          (CohomologyClass.mapFunctorAddHom G y)) =
      G.map (singleSourceHomologyComparison Q L n y) ≫ ((L.sc n).mapHomologyIso G).inv := by
  have h := coefficientHomologyReadout_comparison G G (𝟙 G) Q L n y
  change (singleSourceHomologyComparison (G.obj Q) ((G.mapHomologicalComplex (.up ℤ)).obj L) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app Q)
        (CohomologyClass.mapFunctorAddHom G y)) ≫
      HomologicalComplex.homologyMap (((𝟙 G).mapHomologicalComplex (.up ℤ)).app L) n) ≫
      ((L.sc n).mapHomologyIso G).hom =
    (𝟙 (G.obj Q)) ≫ G.map (singleSourceHomologyComparison Q L n y) at h
  simp only [NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
    HomologicalComplex.homologyMap_id, Category.comp_id, Category.id_comp] at h
  apply (cancel_mono ((L.sc n).mapHomologyIso G).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h

private lemma native_inverse_homology_comparison {L M : CochainComplex D ℤ}
    (q : L ⟶ M) (n : ℤ) :
    ((L.sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex (.up ℤ)).map q) n =
      G.map (HomologicalComplex.homologyMap q n) ≫ ((M.sc n).mapHomologyIso G).inv := by
  exact (ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor D (.up ℤ) n).map q) G).symm

/-- **The direct composite coefficient readout is the mapped original readout with native comparisons.**
Fix abelian $C,D,E$ with six independent object and Hom worlds, additive
$\Phi,\Psi:C\to D$, native $\tau:\Phi\to\Psi$, and additive exact
$G:D\to E$. For arbitrary original $P$, integer complex $K$,
$n\in\mathbb Z$ and original class $x$, let $c_{G,\Psi K}$ be the native
homology comparison and $m_{\Psi,G}$ the native mapped-complex composition iso.
Then
$r_{\Phi;G,\Psi;G,\tau G}(x)=G(r_\tau(x));c_{G,\Psi K}^{-1};H^n(m_{\Psi,G})$.
The actual normalized class law and inverse homology naturality prove this typed
equation. No exactness of $\Phi$ or $\Psi$, source projectivity, fullness, or
desired comparison equation is assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_postFunctor (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x =
      (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
          ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv) ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n := by
  change singleSourceHomologyComparison ((Φ ⋙ G).obj P)
      (((Φ ⋙ G).mapHomologicalComplex (.up ℤ)).obj K) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex (Φ ⋙ G) (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom (Φ ⋙ G) x)) ≫
      HomologicalComplex.homologyMap
        (((Functor.whiskerRight τ G).mapHomologicalComplex (.up ℤ)).app K) n = _
  rw [← normalizedSingleClass_functor_composition Φ G P K n x]
  change singleSourceHomologyComparison (G.obj (Φ.obj P))
      ((G.mapHomologicalComplex (.up ℤ)).obj ((Φ.mapHomologicalComplex (.up ℤ)).obj K)) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app (Φ.obj P))
        (CohomologyClass.mapFunctorAddHom G
          (CohomologyClass.precompAddHom
            ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Φ x)))) ≫
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex (.up ℤ)).map
        ((τ.mapHomologicalComplex (.up ℤ)).app K)) n =
    (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
      ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv) ≫
        HomologicalComplex.homologyMap
          (𝟙 (((G.mapHomologicalComplex (.up ℤ)).obj
            ((Ψ.mapHomologicalComplex (.up ℤ)).obj K)))) n
  rw [HomologicalComplex.homologyMap_id, Category.comp_id,
    exact_single_comparison_postFunctor, Category.assoc, native_inverse_homology_comparison,
    ← Category.assoc, ← G.map_comp]

/-- **The native inverse comparisons recover the mapped original readout.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact $G$, arbitrary original $P$, integer complex $K$,
$n\in\mathbb Z$ and original $x$, postcomposing the direct composite readout
with $H^n(m_{\Psi,G}^{-1})$ and $c_{G,\Psi K}$ gives $G(r_\tau(x))$.
These are the existing native mapped-complex and homology comparisons, whose
actual inverse equations contract the preceding normalization formula.

Source: derived here. -/
lemma coefficientHomologyReadout_postFunctor_compressed
    (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).inv.app K) n) ≫
      ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).hom =
        G.map (coefficientHomologyReadout Φ Ψ τ P K n x) := by
  let m := Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)
  have hm : m.hom.app K ≫ m.inv.app K =
      𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K)) :=
    (m.app K).hom_inv_id
  have hh : HomologicalComplex.homologyMap (m.hom.app K) n ≫
      HomologicalComplex.homologyMap (m.inv.app K) n =
      𝟙 (((G.mapHomologicalComplex (.up ℤ)).obj
        ((Ψ.mapHomologicalComplex (.up ℤ)).obj K)).homology n) := by
    rw [← HomologicalComplex.homologyMap_comp, hm, HomologicalComplex.homologyMap_id]
  rw [coefficientHomologyReadout_postFunctor]
  change (((G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
      ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv) ≫
      HomologicalComplex.homologyMap (m.hom.app K) n) ≫
      HomologicalComplex.homologyMap (m.inv.app K) n) ≫ _ = _
  rw [Category.assoc (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv)
      (HomologicalComplex.homologyMap (m.hom.app K) n)
      (HomologicalComplex.homologyMap (m.inv.app K) n),
    hh, Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CochainComplex.HomComplex
