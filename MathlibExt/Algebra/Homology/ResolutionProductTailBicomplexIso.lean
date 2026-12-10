/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailHomologyFiltration

/-!
# Actual product tails and finite quotients of isomorphic bicomplexes

The native second-coordinate truncation functor maps the original
bicomplex isomorphism. Its actual projection and cutoff maps commute.
The native total maps and opposite functor then identify the original
chosen product totals and every original tail. Native cokernel maps
identify the actual finite quotients and their original projections.
No replacement product model, homology assumption or infinity comparison
is supplied as a premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace HomologicalComplex₂

section NativeTail

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {K L : HomologicalComplex₂ C (.down ℤ) (.down ℤ)}

/-- The actual original bicomplex map under the native resolution-tail functor. -/
def resolutionTailOnMap (φ : K ⟶ L) (a : ℤ) : K.resolutionTail a ⟶ L.resolutionTail a :=
  (((((ComplexShape.embeddingUpIntGE a).op.restrictionFunctor C) ⋙
    ((ComplexShape.embeddingUpIntGE a).op.extendFunctor C)).mapHomologicalComplex
      (.down ℤ))).map φ

/-- The actual tail-map construction retains the original native projection square. -/
@[reassoc]
theorem resolutionTailOnMap_projection (φ : K ⟶ L) (a : ℤ) :
    φ ≫ L.resolutionTailProjection a = K.resolutionTailProjection a ≫ resolutionTailOnMap φ a := by
  apply HomologicalComplex.Hom.ext
  funext q
  exact (HomologicalComplex.πStupidTrunc_naturality (φ.f q)
    (ComplexShape.embeddingUpIntGE a).op).symm

/-- Every actual cutoff square commutes, by cancellation of the
original epic native truncation projection. -/
@[reassoc]
theorem resolutionTailOnMap_cut (φ : K ⟶ L) (a b : ℤ) (hab : a ≤ b) :
    resolutionTailOnMap φ a ≫ L.resolutionTailMap a b hab =
      K.resolutionTailMap a b hab ≫ resolutionTailOnMap φ b := by
  apply (cancel_epi (K.resolutionTailProjection a)).mp
  calc
    _ = (φ ≫ L.resolutionTailProjection a) ≫ L.resolutionTailMap a b hab := by
      rw [← Category.assoc, ← resolutionTailOnMap_projection]
    _ = φ ≫ L.resolutionTailProjection b := by
      rw [Category.assoc, L.resolutionTailProjection_map]
    _ = K.resolutionTailProjection b ≫ resolutionTailOnMap φ b :=
      resolutionTailOnMap_projection φ b
    _ = _ := by rw [← K.resolutionTailProjection_map a b hab, Category.assoc]

/-- Native second-coordinate truncation retains an actual bicomplex isomorphism. -/
def resolutionTailIso (e : K ≅ L) (a : ℤ) : K.resolutionTail a ≅ L.resolutionTail a :=
  (((((ComplexShape.embeddingUpIntGE a).op.restrictionFunctor C) ⋙
    ((ComplexShape.embeddingUpIntGE a).op.extendFunctor C)).mapHomologicalComplex
      (.down ℤ))).mapIso e

variable [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)]

/-- The actual chosen native totals are isomorphic by the original
total maps and their composition laws. No global total functor is required. -/
def nativeTotalIso (e : K ≅ L) : K.total (.down ℤ) ≅ L.total (.down ℤ) where
  hom := total.map e.hom (.down ℤ)
  inv := total.map e.inv (.down ℤ)
  hom_inv_id := by rw [← total.map_comp, e.hom_inv_id, total.map_id]
  inv_hom_id := by rw [← total.map_comp, e.inv_hom_id, total.map_id]

end NativeTail

section ProductTail

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {K L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)]

/-- An actual bicomplex isomorphism identifies the original chosen
product totals through the native opposite total maps. -/
def dualResolutionTotalIso (e : K ≅ L) : K.dualResolutionTotal ≅ L.dualResolutionTotal :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).mapIso (nativeTotalIso e).symm.op

/-- The same actual isomorphism identifies every original chosen product tail. -/
def dualResolutionTailIso (e : K ≅ L) (a : ℤ) :
    K.dualResolutionTail a ≅ L.dualResolutionTail a := by
  letI := K.hasTotal_resolutionTail a
  letI := L.hasTotal_resolutionTail a
  exact (HomologicalComplex.unopFunctor D (.down ℤ)).mapIso
    (nativeTotalIso (resolutionTailIso e a)).symm.op

/-- Every original nested-tail inclusion commutes under the actual
chosen-total comparisons. The opposite direction uses the original inverse
bicomplex map, not an inverse-limit or homology premise. -/
@[reassoc]
theorem dualResolutionTailIso_cut (e : K ≅ L) (a b : ℤ) (hab : a ≤ b) :
    K.dualResolutionTailMap a b hab ≫ (dualResolutionTailIso e a).hom =
      (dualResolutionTailIso e b).hom ≫ L.dualResolutionTailMap a b hab := by
  letI := K.hasTotal_resolutionTail a
  letI := K.hasTotal_resolutionTail b
  letI := L.hasTotal_resolutionTail a
  letI := L.hasTotal_resolutionTail b
  have h := resolutionTailOnMap_cut e.inv a b hab
  have ht : total.map (resolutionTailOnMap e.inv a) (.down ℤ) ≫
      total.map (K.resolutionTailMap a b hab) (.down ℤ) =
    total.map (L.resolutionTailMap a b hab) (.down ℤ) ≫
      total.map (resolutionTailOnMap e.inv b) (.down ℤ) := by
    rw [← total.map_comp, h, total.map_comp]
  simpa only [dualResolutionTailMap, dualResolutionTailIso, nativeTotalIso,
    resolutionTailIso, resolutionTailOnMap, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.symm_hom, Iso.op_hom, op_comp, CategoryTheory.Functor.map_comp] using
      congrArg (fun f => (HomologicalComplex.unopFunctor D (.down ℤ)).map f.op) ht

/-- The actual tail-to-total inclusion also retains its original square. -/
@[reassoc]
theorem dualResolutionTailIso_inclusion (e : K ≅ L) (a : ℤ) :
    K.dualResolutionTailInclusion a ≫ (dualResolutionTotalIso e).hom =
      (dualResolutionTailIso e a).hom ≫ L.dualResolutionTailInclusion a := by
  letI := K.hasTotal_resolutionTail a
  letI := L.hasTotal_resolutionTail a
  have h := resolutionTailOnMap_projection e.inv a
  have ht : total.map e.inv (.down ℤ) ≫ total.map (K.resolutionTailProjection a) (.down ℤ) =
      total.map (L.resolutionTailProjection a) (.down ℤ) ≫
        total.map (resolutionTailOnMap e.inv a) (.down ℤ) := by
    rw [← total.map_comp, h, total.map_comp]
  simpa only [dualResolutionTailInclusion, dualResolutionTotalIso, dualResolutionTailIso,
    nativeTotalIso, resolutionTailIso, resolutionTailOnMap, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.symm_hom, Iso.op_hom, op_comp, CategoryTheory.Functor.map_comp] using
      congrArg (fun f => (HomologicalComplex.unopFunctor D (.down ℤ)).map f.op) ht

/-- The actual finite quotients are identified by the native cokernel
map of the two original tail isomorphisms and their proved square. -/
def dualResolutionFiniteTailQuotientIso (e : K ≅ L) (p r : ℤ) (hr : 0 ≤ r) :
    K.dualResolutionFiniteTailQuotient p r hr ≅ L.dualResolutionFiniteTailQuotient p r hr :=
  cokernel.mapIso (K.dualResolutionTailMap p (p + r) (by omega))
    (L.dualResolutionTailMap p (p + r) (by omega))
    (dualResolutionTailIso e (p + r)) (dualResolutionTailIso e p)
    (dualResolutionTailIso_cut e p (p + r) (by omega))

/-- The actual finite-quotient isomorphism retains the original
projection from the same upper product tail. -/
@[reassoc]
theorem dualResolutionFiniteTailQuotientIso_π (e : K ≅ L) (p r : ℤ) (hr : 0 ≤ r) :
    cokernel.π (K.dualResolutionTailMap p (p + r) (by omega)) ≫
      (dualResolutionFiniteTailQuotientIso e p r hr).hom =
    (dualResolutionTailIso e p).hom ≫ cokernel.π (L.dualResolutionTailMap p (p + r) (by omega)) := by
  simp only [dualResolutionFiniteTailQuotientIso, cokernel.mapIso_hom,
    cokernel.map, cokernel.π_desc]

/-- The original finite-to-first quotient map retains the actual
quotient projection. This is its native cokernel definition. -/
@[reassoc]
theorem dualResolutionFiniteQuotientToFirstLayer_π (p r : ℤ) (hr : 1 ≤ r) :
    cokernel.π (K.dualResolutionTailMap p (p + r) (by omega)) ≫
      K.dualResolutionFiniteQuotientToFirstLayer p r hr =
    cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega)) := by
  simp only [dualResolutionFiniteQuotientToFirstLayer, cokernel.map, cokernel.π_desc,
    Category.id_comp]

/-- Every actual finite-to-first quotient projection commutes with
the comparisons. Equality is proved on the original epic cokernel projection. -/
@[reassoc]
theorem dualResolutionFiniteTailQuotientIso_toFirst (e : K ≅ L)
    (p r : ℤ) (hr : 1 ≤ r) :
    K.dualResolutionFiniteQuotientToFirstLayer p r hr ≫
      (dualResolutionFiniteTailQuotientIso e p 1 (by omega)).hom =
    (dualResolutionFiniteTailQuotientIso e p r (by omega)).hom ≫
      L.dualResolutionFiniteQuotientToFirstLayer p r hr := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailMap p (p + r) (by omega)))).mp
  rw [← Category.assoc, dualResolutionFiniteQuotientToFirstLayer_π,
    dualResolutionFiniteTailQuotientIso_π, ← Category.assoc,
    dualResolutionFiniteTailQuotientIso_π, Category.assoc,
    dualResolutionFiniteQuotientToFirstLayer_π]

/-- The same square holds on actual finite-quotient cohomology, by
the native homology functor on the original chain maps. -/
@[reassoc]
theorem dualResolutionFiniteTailQuotientIso_homology_toFirst (e : K ≅ L)
    (p r n : ℤ) (hr : 1 ≤ r) :
    homologyMap (K.dualResolutionFiniteQuotientToFirstLayer p r hr) n ≫
      ((HomologicalComplex.homologyFunctor D (.up ℤ) n).mapIso
        (dualResolutionFiniteTailQuotientIso e p 1 (by omega))).hom =
    ((HomologicalComplex.homologyFunctor D (.up ℤ) n).mapIso
      (dualResolutionFiniteTailQuotientIso e p r (by omega))).hom ≫
        homologyMap (L.dualResolutionFiniteQuotientToFirstLayer p r hr) n := by
  change (HomologicalComplex.homologyFunctor D (.up ℤ) n).map _ ≫
      (HomologicalComplex.homologyFunctor D (.up ℤ) n).map _ =
    (HomologicalComplex.homologyFunctor D (.up ℤ) n).map _ ≫
      (HomologicalComplex.homologyFunctor D (.up ℤ) n).map _
  rw [← CategoryTheory.Functor.map_comp, dualResolutionFiniteTailQuotientIso_toFirst,
    CategoryTheory.Functor.map_comp]

end ProductTail

end HomologicalComplex₂
