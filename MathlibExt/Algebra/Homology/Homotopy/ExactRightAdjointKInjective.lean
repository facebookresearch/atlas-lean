/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Exact left adjoints and K-injective transport

For an additive adjunction U ⊣ V between abelian categories, left exactness
of U makes it exact because a left adjoint preserves colimits. Transpose a
map from an acyclic complex into V(I) using the mapped counit. K-injectivity
of I makes this transpose null-homotopic; mapping that homotopy through V
and precomposing by the original unit makes the original map null-homotopic.
The complexes may be unbounded, and both category worlds are independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {U : C ⥤ D} {V : D ⥤ C} [U.Additive] [V.Additive]
  (adj : U ⊣ V) [PreservesFiniteLimits U]

include adj in
/-- An additive right adjoint to an exact left adjoint preserves K-injective
integer cochain complexes, using the original adjunction unit and counit. -/
theorem isKInjective_mapCochainComplex (I : CochainComplex D ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective ((V.mapHomologicalComplex (.up ℤ)).obj I) := by
  letI : U.IsLeftAdjoint := adj.isLeftAdjoint
  letI : PreservesFiniteColimits U := inferInstance
  constructor
  intro K f hK
  let εI : (U.mapHomologicalComplex (.up ℤ)).obj
      ((V.mapHomologicalComplex (.up ℤ)).obj I) ⟶ I :=
    (adj.counit.mapHomologicalComplex (.up ℤ)).app I
  let g : (U.mapHomologicalComplex (.up ℤ)).obj K ⟶ I :=
    (U.mapHomologicalComplex (.up ℤ)).map f ≫ εI
  have hUK : ((U.mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
    intro n
    change ((K.sc n).map U).Exact
    exact (hK n).map U
  let h := CochainComplex.IsKInjective.homotopyZero g hUK
  let ηK : K ⟶ (V.mapHomologicalComplex (.up ℤ)).obj
      ((U.mapHomologicalComplex (.up ℤ)).obj K) :=
    (adj.unit.mapHomologicalComplex (.up ℤ)).app K
  have hf : ηK ≫ (V.mapHomologicalComplex (.up ℤ)).map g = f := by
    apply HomologicalComplex.hom_ext
    intro n
    change adj.unit.app (K.X n) ≫
      V.map (U.map (f.f n) ≫ adj.counit.app (I.X n)) = f.f n
    exact (adj.homEquiv (K.X n) (I.X n)).apply_symm_apply (f.f n)
  exact ⟨by simpa only [hf, Functor.map_zero, comp_zero] using
    (V.mapHomotopy h).compLeft ηK⟩

end CategoryTheory.Adjunction
