/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FlatTensorFunctor
public import MathlibExt.Algebra.Homology.TotalComplexExact
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Monoidal

/-!
# Exactness of tensoring by nonnegative flat complexes

The native tensor bicomplex of a short exact complex sequence is short
exact in each bidegree when the second complex has flat terms. Exact
finite-fiber totalization then proves short exactness of the actual
chain tensor sequence. The tensor product and signs are the canonical
module and nonnegative chain structures.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace HomologicalComplex

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "Bi" => HomologicalComplex₂ MC (ComplexShape.down ℕ) (ComplexShape.down ℕ)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- The native tensor bicomplex functor with the second complex fixed. -/
def tensorBicomplexRight (L : Ch) : Ch ⥤ Bi :=
  ((curriedTensor MC).mapBifunctorHomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).flip.obj L

/-- The native fixed-complex tensor bicomplex preserves zero morphisms. -/
instance tensorBicomplexRight_preservesZeroMorphisms (L : Ch) :
    (tensorBicomplexRight L).PreservesZeroMorphisms where
  map_zero K K' := by
    apply HomologicalComplex.hom_ext
    intro p
    apply HomologicalComplex.hom_ext
    intro q
    change (0 : K.X p ⟶ K'.X p) ▷ L.X q = 0
    exact zero_whiskerRight _

/-- Flat second-factor terms make the actual tensor bicomplex sequence short exact. -/
theorem tensorBicomplexRight_map_shortExact
    (S : ShortComplex Ch) (hS : S.ShortExact) (L : Ch)
    (hL : ∀ n : ℕ, Module.Flat R (L.X n)) :
    (S.map (tensorBicomplexRight L)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro p
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  change ((S.map (HomologicalComplex.eval MC (ComplexShape.down ℕ) p)).map
    (tensorRight (L.X q))).ShortExact
  letI : Module.Flat R (L.X q) := hL q
  letI : PreservesFiniteLimits (tensorRight (L.X q)) :=
    ModuleCat.universeTensorRight_preservesFiniteLimits (L.X q)
  have hp := hS.map_of_exact (HomologicalComplex.eval MC (ComplexShape.down ℕ) p)
  exact hp.map_of_exact (tensorRight (L.X q))

/-- Totalizing the native tensor bicomplex gives the canonical right chain tensor functor. -/
def tensorBicomplexRightTotalIso (L : Ch) :
    tensorBicomplexRight L ⋙
        HomologicalComplex₂.totalFunctor MC (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) (ComplexShape.down ℕ) ≅ tensorRight L :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro K K' f
    simp only [Category.comp_id, Category.id_comp]
    change HomologicalComplex₂.total.map
        ((((curriedTensor MC).mapBifunctorHomologicalComplex
          (ComplexShape.down ℕ) (ComplexShape.down ℕ)).map f).app L)
        (ComplexShape.down ℕ) =
      mapBifunctorMap f (𝟙 L) (curriedTensor MC) (ComplexShape.down ℕ)
    simp only [mapBifunctorMap, Functor.map_id, Category.comp_id])

/-- Tensoring with a nonnegative flat complex preserves the actual short exact sequence. -/
theorem tensorRight_map_shortExact_of_flat_terms
    (S : ShortComplex Ch) (hS : S.ShortExact) (L : Ch)
    (hL : ∀ n : ℕ, Module.Flat R (L.X n)) :
    (S.map (tensorRight L)).ShortExact := by
  have hBi := tensorBicomplexRight_map_shortExact S hS L hL
  have hTot := HomologicalComplex₂.totalFunctor_map_shortExact
    (S.map (tensorBicomplexRight L)) hBi
  exact ShortComplex.shortExact_of_iso
    (S.mapNatIso (tensorBicomplexRightTotalIso L)) hTot

end HomologicalComplex
