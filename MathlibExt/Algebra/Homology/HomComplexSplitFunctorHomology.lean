/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexLinearFunctor
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyReflection
public import MathlibExt.Algebra.Homology.HomologicalComplex.ProjectiveSplitting
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Faithful functor readers of split native Hom-complex maps

The existing linear Hom-complex map admits local homology reflection under
an additive faithful functor on its cochain-module category. Actual source
splittings earn the required certificates. Projective images and homology
provide a caller that constructs these splittings from the original complexes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u u' uD v vD w

open CategoryTheory HomologicalComplex

namespace CochainComplex

variable (R : Type w) [Ring R]
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear R V]
  {W : Type u'} [Category.{v} W] [Preadditive W] [Linear R W]
  {C A : CochainComplex V ℤ}
  (Φ : V ⥤ W) [Φ.Additive] [Φ.Linear R]
  {D : Type uD} [Category.{vD} D] [Preadditive D]

local notation "K" => linearHomComplex R C A
local notation "L" => linearHomComplex R
  ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
  ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)

/-- Local split certificates reflect the zero native homology map under a faithful reader. -/
theorem linearHomComplexMapFunctor_homologyMap_map_eq_zero_iff
    (s : Splitting K) (t : Splitting L)
    (H : ModuleCat.{v} R ⥤ D) [H.Additive] [H.Faithful] (n : ℤ) :
    letI := s.hasHomology_map H n
    letI := t.hasHomology_map H n
    homologyMap ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (linearHomComplexMapFunctor R Φ)) n = 0 ↔
        homologyMap (linearHomComplexMapFunctor R Φ) n = 0 :=
  s.homologyMap_map_eq_zero_iff t (linearHomComplexMapFunctor R Φ) H n

/-- Faithful reading detects a native quasi-isomorphism in the original chosen degree. -/
theorem linearHomComplexMapFunctor_quasiIsoAt_map_iff_of_splitting
    (s : Splitting K) (t : Splitting L)
    (H : ModuleCat.{v} R ⥤ D) [H.Additive] [H.Faithful] (n : ℤ) :
    letI := s.hasHomology_map H n
    letI := t.hasHomology_map H n
    QuasiIsoAt ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (linearHomComplexMapFunctor R Φ)) n ↔
        QuasiIsoAt (linearHomComplexMapFunctor R Φ) n :=
  s.quasiIsoAt_map_iff_of_faithful t (linearHomComplexMapFunctor R Φ) H n

/-- Faithful reading detects the whole native quasi-isomorphism on split Hom complexes. -/
theorem linearHomComplexMapFunctor_quasiIso_map_iff_of_splitting
    (s : Splitting K) (t : Splitting L)
    (H : ModuleCat.{v} R ⥤ D) [H.Additive] [H.Faithful] :
    letI : ∀ n, ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).HasHomology n :=
      fun n => s.hasHomology_map H n
    letI : ∀ n, ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).HasHomology n :=
      fun n => t.hasHomology_map H n
    QuasiIso ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (linearHomComplexMapFunctor R Φ)) ↔
        QuasiIso (linearHomComplexMapFunctor R Φ) :=
  s.quasiIso_map_iff_of_faithful t (linearHomComplexMapFunctor R Φ) H

/-- Projective images and homology earn both original splittings for the native reader. -/
theorem linearHomComplexMapFunctor_quasiIsoAt_map_iff_of_projective
    (hIK : ∀ n : ℤ, Projective
      (Abelian.image (K.d n ((ComplexShape.up ℤ).next n))))
    (hHK : ∀ n : ℤ, Projective (K.homology n))
    (hIL : ∀ n : ℤ, Projective
      (Abelian.image (L.d n ((ComplexShape.up ℤ).next n))))
    (hHL : ∀ n : ℤ, Projective (L.homology n))
    (H : ModuleCat.{v} R ⥤ D) [H.Additive] [H.Faithful] (n : ℤ) :
    let s := Splitting.ofProjectiveImagesAndHomology K hIK hHK
    let t := Splitting.ofProjectiveImagesAndHomology L hIL hHL
    letI := s.hasHomology_map H n
    letI := t.hasHomology_map H n
    QuasiIsoAt ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (linearHomComplexMapFunctor R Φ)) n ↔
        QuasiIsoAt (linearHomComplexMapFunctor R Φ) n := by
  let s := Splitting.ofProjectiveImagesAndHomology K hIK hHK
  let t := Splitting.ofProjectiveImagesAndHomology L hIL hHL
  letI := s.hasHomology_map H n
  letI := t.hasHomology_map H n
  exact linearHomComplexMapFunctor_quasiIsoAt_map_iff_of_splitting R Φ s t H n

end CochainComplex
