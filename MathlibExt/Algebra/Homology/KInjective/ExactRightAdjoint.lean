/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# K-injective transport by an exact right adjoint

The exact left adjoint sends an acyclic test complex to an acyclic
complex. Transposition, a native zero homotopy, and the actual adjunction
unit then give a zero homotopy after the right adjoint. Exactness of the
right adjoint is a separate condition used for preservation of model
quasi-isomorphisms; it is not inferred from right-adjoint status.

The category object and morphism universes are independent. No bound on
the original complex and no scalar-ring flatness hypothesis is used.
-/

@[expose] public noncomputable section

universe uC vC uD vD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : D ⥤ C} {R : C ⥤ D} [R.Additive] (adj : L ⊣ R)

local instance : L.Additive := adj.left_adjoint_additive

private def kInjectiveTransportUnit (K : CochainComplex D ℤ) :
    K ⟶ (R.mapHomologicalComplex (.up ℤ)).obj
      ((L.mapHomologicalComplex (.up ℤ)).obj K) where
  f i := adj.unit.app (K.X i)
  comm' i j _ := by
    change adj.unit.app (K.X i) ≫ R.map (L.map (K.d i j)) =
      K.d i j ≫ adj.unit.app (K.X j)
    exact (adj.unit.naturality (K.d i j)).symm

private def kInjectiveTransportCounit (J : CochainComplex C ℤ) :
    (L.mapHomologicalComplex (.up ℤ)).obj
      ((R.mapHomologicalComplex (.up ℤ)).obj J) ⟶ J where
  f i := adj.counit.app (J.X i)
  comm' i j _ := by
    change adj.counit.app (J.X i) ≫ J.d i j =
      L.map (R.map (J.d i j)) ≫ adj.counit.app (J.X j)
    exact (adj.counit.naturality (J.d i j)).symm

private def kInjectiveTransportTranspose
    {K : CochainComplex D ℤ} {J : CochainComplex C ℤ}
    (f : K ⟶ (R.mapHomologicalComplex (.up ℤ)).obj J) :
    (L.mapHomologicalComplex (.up ℤ)).obj K ⟶ J :=
  (L.mapHomologicalComplex (.up ℤ)).map f ≫ kInjectiveTransportCounit adj J

private theorem kInjectiveTransport_recover
    {K : CochainComplex D ℤ} {J : CochainComplex C ℤ}
    (f : K ⟶ (R.mapHomologicalComplex (.up ℤ)).obj J) :
    kInjectiveTransportUnit adj K ≫
        (R.mapHomologicalComplex (.up ℤ)).map (kInjectiveTransportTranspose adj f) = f := by
  apply HomologicalComplex.hom_ext
  intro i
  change adj.unit.app (K.X i) ≫
      R.map (L.map (f.f i) ≫ adj.counit.app (J.X i)) = f.f i
  rw [R.map_comp, ← Category.assoc, ← adj.unit.naturality (f.f i), Category.assoc,
    adj.right_triangle_components, Category.comp_id]

private theorem exactLeftAdjoint_map_acyclic
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (K : CochainComplex D ℤ) (hK : K.Acyclic) :
    ((L.mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  intro i
  change ((K.sc i).map L).Exact
  exact ShortComplex.Exact.map (hK i) L

/-- An additive right adjoint to an exact left adjoint preserves the
native K-injective condition on arbitrary integer cochain complexes.
The original test map is recovered from the actual unit and counit. -/
theorem isKInjective_map_of_exact_leftAdjoint
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (J : CochainComplex C ℤ) [J.IsKInjective] :
    ((R.mapHomologicalComplex (.up ℤ)).obj J).IsKInjective := by
  refine ⟨?_⟩
  intro K f hK
  let g := kInjectiveTransportTranspose adj f
  have hLK : ((L.mapHomologicalComplex (.up ℤ)).obj K).Acyclic :=
    exactLeftAdjoint_map_acyclic adj K hK
  let h := CochainComplex.IsKInjective.homotopyZero g hLK
  have hR := (R.mapHomotopy h).compLeft (kInjectiveTransportUnit adj K)
  refine ⟨(Homotopy.ofEq (kInjectiveTransport_recover adj f).symm).trans ?_⟩
  simpa only [Functor.map_zero, comp_zero] using hR

end CategoryTheory.Adjunction
