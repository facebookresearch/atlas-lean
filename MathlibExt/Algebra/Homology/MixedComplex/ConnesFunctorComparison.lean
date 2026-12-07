/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.MapFunctor
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesFunctoriality
public import MathlibExt.Algebra.Homology.TotalComplexMap
public import MathlibExt.Algebra.Homology.TotalComplexDownNat

/-!
# Functor comparison for the canonical Connes total

An additive functor preserving finite colimits commutes with the finite-diagonal
Connes total. The comparison is built from the existing characterized Connes
bicomplex maps and the native finite-total comparison. It retains the original
cell identifications, differential signs, and maps of mixed complexes.

Naturality also allows a transformation between the coefficient functors. No
preservation of homology, exactness of tensoring, or output isomorphism is input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex₂

universe u v u' v'

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

namespace ConnesDoubleData

/-- The canonical isomorphism between two characterized Connes models of the
same mixed complex uses the existing model map of its identity. -/
def identityIso {M : MixedComplex C} (K L : ConnesDoubleData M) : K.K ≅ L.K where
  hom := K.map L (𝟙 M)
  inv := L.map K (𝟙 M)
  hom_inv_id := by rw [map_comp, Category.id_comp, map_id]
  inv_hom_id := by rw [map_comp, Category.id_comp, map_id]

/-- A supported original-term generator of the actual finite Connes total. -/
def totalGenerator {M : MixedComplex C} (K : ConnesDoubleData M)
    (p q : ℕ) (h : p ≤ q) :
    M.underlying.X (q - p) ⟶ (K.K.total (.down ℕ)).X (p + q) :=
  (K.objIso p q h).inv ≫ K.K.ιTotal (.down ℕ) p q (p + q) rfl

/-- Characterized maps retain every supported original-term generator. -/
@[reassoc]
theorem totalGenerator_map {M N : MixedComplex C}
    (K : ConnesDoubleData M) (L : ConnesDoubleData N) (f : M ⟶ N)
    (p q : ℕ) (h : p ≤ q) :
    K.totalGenerator p q h ≫ (total.map (K.map L f) (.down ℕ)).f (p + q) =
      f.underlying.f (q - p) ≫ L.totalGenerator p q h := by
  have he : (K.objIso p q h).inv ≫ ((K.map L f).f p).f q =
      f.underlying.f (q - p) ≫ (L.objIso p q h).inv := by
    apply (cancel_mono (L.objIso p q h).hom).1
    rw [Category.assoc, ← K.map_spec L f p q h]
    simp only [← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  dsimp only [totalGenerator]
  rw [Category.assoc, ιTotal_map, ← Category.assoc, he, Category.assoc]

end ConnesDoubleData

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

/-- Applying the coefficient functor to the original Connes cells gives a
characterized model of the mapped mixed complex. -/
def mappedConnesDoubleData (M : MixedComplex C) :
    ConnesDoubleData (F.mapMixedComplex.obj M) where
  K := mapBicomplex F M.connesBicomplex
  objIso p q h := F.mapIso (M.connesDoubleData.objIso p q h)
  isZero p q h := F.map_isZero (M.connesDoubleData.isZero p q h)
  vertical_spec p q h h' := by
    simpa only [Functor.map_comp, Functor.map_zsmul, eqToHom_map] using
      congrArg F.map (M.connesDoubleData.vertical_spec p q h h')
  horizontal_spec p q h h' := by
    simpa only [Functor.map_comp, eqToHom_map] using
      congrArg F.map (M.connesDoubleData.horizontal_spec p q h h')

/-- The coefficientwise total and the Connes total of the mapped mixed
complex are identified by two earned comparisons. -/
def mapConnesTotalIso (M : MixedComplex C) :
    (F.mapHomologicalComplex (.down ℕ)).obj M.connesTotal ≅
      (F.mapMixedComplex.obj M).connesTotal :=
  functorTotalIso F M.connesBicomplex ≪≫
    total.mapIso (ConnesDoubleData.identityIso (mappedConnesDoubleData F M)
      (F.mapMixedComplex.obj M).connesDoubleData) (.down ℕ)

/-- The comparison forwards the mapped original-term generator to the
canonical original-term generator of the tensor mixed complex. -/
@[reassoc]
theorem mapConnesTotalIso_generator (M : MixedComplex C)
    (p q : ℕ) (h : p ≤ q) :
    F.map (M.connesDoubleData.totalGenerator p q h) ≫
        (mapConnesTotalIso F M).hom.f (p + q) =
      (F.mapMixedComplex.obj M).connesDoubleData.totalGenerator p q h := by
  let K := mappedConnesDoubleData F M
  let L := (F.mapMixedComplex.obj M).connesDoubleData
  have hi : F.map (M.connesDoubleData.totalGenerator p q h) ≫
      (functorTotalIso F M.connesBicomplex).hom.f (p + q) =
        K.totalGenerator p q h := by
    dsimp only [ConnesDoubleData.totalGenerator, K, mappedConnesDoubleData]
    rw [Functor.map_comp, Category.assoc]
    exact congrArg (fun b => F.map (M.connesDoubleData.objIso p q h).inv ≫ b)
      (map_ιTotal_functorTotalIsoComponent_hom F M.connesBicomplex p q (p + q) rfl)
  dsimp only [mapConnesTotalIso, Iso.trans_hom, HomologicalComplex.comp_f,
    total.mapIso, ConnesDoubleData.identityIso]
  rw [← Category.assoc, hi, ConnesDoubleData.totalGenerator_map]
  simp only [MixedComplex.id_underlying, HomologicalComplex.id_f, Category.id_comp]

/-- Mapped supported generators determine a morphism from the coefficientwise
Connes total. Unsupported cells are zero before and after applying the functor. -/
theorem mapConnesTotal_hom_ext (M : MixedComplex C) {L : ChainComplex D ℕ}
    {a b : (F.mapHomologicalComplex (.down ℕ)).obj M.connesTotal ⟶ L}
    (h : ∀ p q (hpq : p ≤ q),
      F.map (M.connesDoubleData.totalGenerator p q hpq) ≫ a.f (p + q) =
        F.map (M.connesDoubleData.totalGenerator p q hpq) ≫ b.f (p + q)) : a = b := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (cancel_epi (functorTotalIso F M.connesBicomplex).inv.f n).1
  apply total.hom_ext
  intro p q hn
  subst n
  have hi : (mapBicomplex F M.connesBicomplex).ιTotal (.down ℕ) p q (p + q) rfl ≫
      (functorTotalIso F M.connesBicomplex).inv.f (p + q) =
        F.map (M.connesBicomplex.ιTotal (.down ℕ) p q (p + q) rfl) := by
    apply (cancel_mono (functorTotalIso F M.connesBicomplex).hom.f (p + q)).1
    have he := congrArg (fun b => b.f (p + q))
      (functorTotalIso F M.connesBicomplex).inv_hom_id
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at he
    simpa only [Category.assoc, he, Category.comp_id] using
      (map_ιTotal_functorTotalIsoComponent_hom F M.connesBicomplex p q (p + q) rfl).symm
  rw [← Category.assoc, hi, Category.assoc, ← Category.assoc, hi, Category.assoc]
  by_cases hpq : p ≤ q
  · apply (cancel_epi (F.mapIso (M.connesDoubleData.objIso p q hpq)).inv).1
    simpa only [ConnesDoubleData.totalGenerator, Functor.map_comp, Category.assoc] using
      h p q hpq
  · exact (F.map_isZero (M.connesDoubleData.isZero p q (by omega))).eq_of_src _ _

/-- A plain mixed map acts on the same supported generators of the canonical total. -/
@[reassoc]
theorem connesTotalGenerator_map {M N : MixedComplex C} (a : M ⟶ N)
    (p q : ℕ) (h : p ≤ q) :
    M.connesDoubleData.totalGenerator p q h ≫
        ((connesTotalFunctor (C := C)).map a).f (p + q) =
      a.underlying.f (q - p) ≫ N.connesDoubleData.totalGenerator p q h := by
  simpa only [connesTotalFunctor, ConnesDoubleData.map_connesDoubleData] using
    ConnesDoubleData.totalGenerator_map M.connesDoubleData N.connesDoubleData a p q h

variable (G : C ⥤ D) [G.Additive] [PreservesFiniteColimits G]

/-- The total comparison is natural simultaneously in an actual mixed map
and a transformation of the coefficient functors. -/
@[reassoc]
theorem mapConnesTotalIso_naturality (τ : F ⟶ G)
    {M N : MixedComplex C} (a : M ⟶ N) :
    (τ.mapHomologicalComplex (.down ℕ)).app M.connesTotal ≫
        (G.mapHomologicalComplex (.down ℕ)).map ((connesTotalFunctor (C := C)).map a) ≫
          (mapConnesTotalIso G N).hom =
      (mapConnesTotalIso F M).hom ≫
        (connesTotalFunctor (C := D)).map
          (τ.mapMixedComplex.app M ≫ G.mapMixedComplex.map a) := by
  apply mapConnesTotal_hom_ext F M
  intro p q h
  change F.map (M.connesDoubleData.totalGenerator p q h) ≫
        τ.app (M.connesTotal.X (p + q)) ≫
        G.map (((connesTotalFunctor (C := C)).map a).f (p + q)) ≫
        (mapConnesTotalIso G N).hom.f (p + q) = _
  rw [← Category.assoc, τ.naturality, Category.assoc, ← G.map_comp,
    connesTotalGenerator_map, G.map_comp, Category.assoc,
    mapConnesTotalIso_generator]
  rw [← Category.assoc, mapConnesTotalIso_generator, connesTotalGenerator_map]
  rfl

end MixedComplex
