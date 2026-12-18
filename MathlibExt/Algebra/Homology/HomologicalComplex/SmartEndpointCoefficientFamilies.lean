/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartEndpointConnectingReadouts

/-!
# Actual smart endpoint homology for coefficient functor families

A category-indexed family of additive coefficient functors acts on an actual
complex by the native mapped-complex natural-transformation maps. Right-exact
families have the upper endpoint homology comparison; left-exact families have
the lower comparison. The original connecting maps become natural transformations
of these coefficient diagrams, and original exact-diagram morphisms commute with
them. The indexing category may be finite, but no finiteness is needed.

Source: native `NatTrans.mapHomologicalComplex` and the proved smart endpoint
coefficient and source squares. No spectral-sequence or convergence record is introduced.
-/

@[expose] public section

universe vC uC vD uD vJ uJ

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {J : Type uJ} [Category.{vJ} J]

/-- **An actual complex under a coefficient functor family.**
For the stated abelian categories and morphism universes, a category
`J : Type uJ` with `Category.{vJ} J`, an actual integer cochain `K`, and given
`F : J ⥤ (C ⥤ D)` with each `F.obj j` additive, the functor has values
\[
  j\longmapsto F_j(K),\qquad a\longmapsto(\operatorname{mapComplex}(F(a)))_K.
\]
All maps are the native mapped-complex coefficient components.

Source: native natural-transformation identity and composition for mapped complexes. -/
def coefficientComplexFamily (K : CochainComplex C ℤ) (F : J ⥤ C ⥤ D)
    [∀ j, (F.obj j).Additive] : J ⥤ CochainComplex D ℤ where
  obj j := ((F.obj j).mapHomologicalComplex (.up ℤ)).obj K
  map a := ((F.map a).mapHomologicalComplex (.up ℤ)).app K
  map_id j := by rw [F.map_id, NatTrans.mapHomologicalComplex_id]; rfl
  map_comp a b := by rw [F.map_comp, NatTrans.mapHomologicalComplex_comp]; rfl

/-- **A given original complex morphism acts on the coefficient family.**
For the same abelian categories, category `J`, additive coefficient family `F`,
and actual integer cochain morphism `φ : K ⟶ L`, the transformation is
\[
  (F\varphi)_j=F_j(\varphi):F_jK\to F_jL.
\]

Source: native mapped-complex naturality of the given coefficient transformations. -/
def coefficientComplexFamilyMap {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (F : J ⥤ C ⥤ D) [∀ j, (F.obj j).Additive] :
    coefficientComplexFamily K F ⟶ coefficientComplexFamily L F where
  app j := ((F.obj j).mapHomologicalComplex (.up ℤ)).map φ
  naturality a := (((F.map a).mapHomologicalComplex (.up ℤ)).naturality φ).symm

/-- **Upper smart endpoint comparison for a given coefficient family.**
For the same abelian categories, category `J`, actual integer cochain `K`,
degree `n`, and given additive right-exact family `F`, the actual natural isomorphism is
\[
  (j\mapsto H^n(F_j\tau_{\le n}K))\cong(j\mapsto F_j(H^nK)).
\]

Source: actual upper endpoint isomorphisms and their noninvertible coefficient square. -/
noncomputable def upperSmartCoefficientFamilyIso (K : CochainComplex C ℤ) (n : ℤ)
    (F : J ⥤ C ⥤ D) [∀ j, (F.obj j).Additive]
    [∀ j, PreservesFiniteColimits (F.obj j)] :
    coefficientComplexFamily (K.truncLE n) F ⋙ homologyFunctor D (.up ℤ) n ≅
      F ⋙ (evaluation C D).obj (K.homology n) :=
  NatIso.ofComponents (fun j ↦ upperSmartEndpointIso K (F.obj j) n)
    (fun a ↦ upperSmartEndpointIso_coefficient K (F.map a) n)

/-- **Lower smart endpoint comparison for a given coefficient family.**
For the same categories, actual integer cochain `K`, degree `n`, and given
additive left-exact family `F`, the actual natural isomorphism is
\[
  (j\mapsto H^n(F_j\tau_{\ge n}K))\cong(j\mapsto F_j(H^nK)).
\]

Source: the actual lower endpoint coefficient square; no cokernel preservation is assumed. -/
noncomputable def lowerSmartCoefficientFamilyIso (K : CochainComplex C ℤ) (n : ℤ)
    (F : J ⥤ C ⥤ D) [∀ j, (F.obj j).Additive]
    [∀ j, PreservesFiniteLimits (F.obj j)] :
    coefficientComplexFamily (K.truncGE n) F ⋙ homologyFunctor D (.up ℤ) n ≅
      F ⋙ (evaluation C D).obj (K.homology n) :=
  NatIso.ofComponents (fun j ↦ lowerSmartEndpointIso K (F.obj j) n)
    (fun a ↦ lowerSmartEndpointIso_coefficient K (F.map a) n)

/-- **Upper connecting readout as an actual coefficient-diagram transformation.**
For the same categories and `J`, actual short exact integer cochain diagram `S`,
given additive right-exact family `F`, and related degrees `i,j`, the components are
\[
  \partial_{F_k}:H^i(F_k\tau_{\le i}S_3)\to H^j(F_k\tau_{\le j}S_1).
\]
They use the original native connecting map and the actual endpoint comparisons.

Source: the proved upper readout coefficient naturality. -/
noncomputable def upperSmartConnectingFamily {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (F : J ⥤ C ⥤ D) [∀ k, (F.obj k).Additive]
    [∀ k, PreservesFiniteColimits (F.obj k)] (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    coefficientComplexFamily (S.X₃.truncLE i) F ⋙ homologyFunctor D (.up ℤ) i ⟶
      coefficientComplexFamily (S.X₁.truncLE j) F ⋙ homologyFunctor D (.up ℤ) j where
  app k := upperSmartConnectingReadout hS (F.obj k) i j hij
  naturality a := upperSmartConnectingReadout_coefficient hS (F.map a) i j hij

/-- **Lower connecting readout as an actual coefficient-diagram transformation.**
For the same categories and `J`, actual short exact integer cochain diagram `S`,
given additive left-exact family `F`, and related degrees `i,j`, the components are
\[
  \partial_{F_k}:H^i(F_k\tau_{\ge i}S_3)\to H^j(F_k\tau_{\ge j}S_1).
\]

Source: actual lower readout coefficient naturality, with the original native maps. -/
noncomputable def lowerSmartConnectingFamily {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (F : J ⥤ C ⥤ D) [∀ k, (F.obj k).Additive]
    [∀ k, PreservesFiniteLimits (F.obj k)] (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    coefficientComplexFamily (S.X₃.truncGE i) F ⋙ homologyFunctor D (.up ℤ) i ⟶
      coefficientComplexFamily (S.X₁.truncGE j) F ⋙ homologyFunctor D (.up ℤ) j where
  app k := lowerSmartConnectingReadout hS (F.obj k) i j hij
  naturality a := lowerSmartConnectingReadout_coefficient hS (F.map a) i j hij

/-- **Original source-diagram square for the upper coefficient family.**
For the same categories, `J`, actual short exact `S,T`, original `φ : S ⟶ T`,
additive right-exact coefficient family `F`, and related `i,j`,
\[
  H^i(F\tau_{\le i}\varphi_3)\,\partial_T
    =\partial_S\,H^j(F\tau_{\le j}\varphi_1)
\]
as transformations of the original `J`-indexed coefficient diagrams.

Source: componentwise actual source naturality of upper connecting readouts. -/
lemma upperSmartConnectingFamily_source {S T : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (F : J ⥤ C ⥤ D)
    [∀ k, (F.obj k).Additive] [∀ k, PreservesFiniteColimits (F.obj k)] (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    whiskerRight (coefficientComplexFamilyMap (truncLEMap φ.τ₃ i) F)
        (homologyFunctor D (.up ℤ) i) ≫ upperSmartConnectingFamily hT F i j hij =
      upperSmartConnectingFamily hS F i j hij ≫
        whiskerRight (coefficientComplexFamilyMap (truncLEMap φ.τ₁ j) F)
          (homologyFunctor D (.up ℤ) j) := by
  apply NatTrans.ext'
  funext k
  exact upperSmartConnectingReadout_source hS hT φ (F.obj k) i j hij

/-- **Original source-diagram square for the lower coefficient family.**
For the same categories, `J`, actual short exact `S,T`, original `φ : S ⟶ T`,
additive left-exact coefficient family `F`, and related `i,j`,
\[
  H^i(F\tau_{\ge i}\varphi_3)\,\partial_T
    =\partial_S\,H^j(F\tau_{\ge j}\varphi_1).
\]

Source: actual lower source squares, evaluated on the given coefficient family. -/
lemma lowerSmartConnectingFamily_source {S T : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (F : J ⥤ C ⥤ D)
    [∀ k, (F.obj k).Additive] [∀ k, PreservesFiniteLimits (F.obj k)] (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    whiskerRight (coefficientComplexFamilyMap (truncGEMap φ.τ₃ i) F)
        (homologyFunctor D (.up ℤ) i) ≫ lowerSmartConnectingFamily hT F i j hij =
      lowerSmartConnectingFamily hS F i j hij ≫
        whiskerRight (coefficientComplexFamilyMap (truncGEMap φ.τ₁ j) F)
          (homologyFunctor D (.up ℤ) j) := by
  apply NatTrans.ext'
  funext k
  exact lowerSmartConnectingReadout_source hS hT φ (F.obj k) i j hij

end CochainComplex
