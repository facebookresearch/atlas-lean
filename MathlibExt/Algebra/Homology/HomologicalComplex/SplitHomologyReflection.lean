/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Faithful functor reflection for split complexes

The represented homology comparison of a split source complex supplies
local homology-preservation data for an additive functor. Faithfulness
then reflects the zero homology map. In a balanced source category it
also reflects quasi-isomorphisms, without global preservation hypotheses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD w

open CategoryTheory

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}

/-- The earned local comparison reflects the zero homology map under a faithful functor. -/
theorem Splitting.homologyMap_map_eq_zero_iff
    (s : Splitting K) (t : Splitting L) (f : K ⟶ L)
    (F : C ⥤ D) [F.Additive] [F.Faithful] (i : ι)
    [K.HasHomology i] [L.HasHomology i] :
    letI := s.hasHomology_map F i
    letI := t.hasHomology_map F i
    homologyMap ((F.mapHomologicalComplex c).map f) i = 0 ↔
      homologyMap f i = 0 := by
  letI := s.hasHomology_map F i
  letI := t.hasHomology_map F i
  have hn := s.mapHomologyIso_naturality t f F i
  constructor
  · intro hf
    have hF : F.map (homologyMap f i) = 0 := by
      apply (cancel_epi (s.mapHomologyIso F i).hom).1
      simpa only [hf, zero_comp, comp_zero] using hn.symm
    apply F.map_injective
    simpa only [F.map_zero] using hF
  · intro hf
    apply (cancel_mono (t.mapHomologyIso F i).hom).1
    simpa only [hf, F.map_zero, comp_zero, zero_comp] using hn

variable [Balanced C]

/-- A faithful functor reflects quasi-isomorphisms using only the split local certificates. -/
theorem Splitting.quasiIsoAt_map_iff_of_faithful
    (s : Splitting K) (t : Splitting L) (f : K ⟶ L)
    (F : C ⥤ D) [F.Additive] [F.Faithful] (i : ι)
    [K.HasHomology i] [L.HasHomology i] :
    letI := s.hasHomology_map F i
    letI := t.hasHomology_map F i
    QuasiIsoAt ((F.mapHomologicalComplex c).map f) i ↔ QuasiIsoAt f i := by
  letI := s.hasHomology_map F i
  letI := t.hasHomology_map F i
  letI := s.preservesLeftHomologyOf F i
  letI := t.preservesLeftHomologyOf F i
  simpa only [quasiIsoAt_iff] using
    CategoryTheory.ShortComplex.quasiIso_map_iff_of_preservesLeftHomology F
      ((shortComplexFunctor C c i).map f)

/-- The same reflection holds in every degree on the original split complexes. -/
theorem Splitting.quasiIso_map_iff_of_faithful
    (s : Splitting K) (t : Splitting L) (f : K ⟶ L)
    (F : C ⥤ D) [F.Additive] [F.Faithful]
    [∀ i, K.HasHomology i] [∀ i, L.HasHomology i] :
    letI : ∀ i, ((F.mapHomologicalComplex c).obj K).HasHomology i :=
      fun i => s.hasHomology_map F i
    letI : ∀ i, ((F.mapHomologicalComplex c).obj L).HasHomology i :=
      fun i => t.hasHomology_map F i
    QuasiIso ((F.mapHomologicalComplex c).map f) ↔ QuasiIso f := by
  letI : ∀ i, ((F.mapHomologicalComplex c).obj K).HasHomology i :=
    fun i => s.hasHomology_map F i
  letI : ∀ i, ((F.mapHomologicalComplex c).obj L).HasHomology i :=
    fun i => t.hasHomology_map F i
  simp only [quasiIso_iff, Splitting.quasiIsoAt_map_iff_of_faithful s t f F]

end HomologicalComplex
