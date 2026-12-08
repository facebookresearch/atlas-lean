/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.KoszulBraidingCategory

/-!
# The canonical homology functor is lax Koszul braided

The existing cycle tensorator respects the existing signed chain
interchange. With the scoped canonical Koszul braidings, that identity
is precisely the native lax braided functor axiom. The functor retains
its original unit and tensorator; no invertibility is required here.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

universe u v

namespace HomologicalComplex.GradedHomology

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "H" => homologyFunctor (V := MC)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- The native lax braided structure is earned by the canonical tensorator interchange law. -/
def koszulLaxBraided : H.LaxBraided where
  toLaxMonoidal := laxMonoidal
  braided K L := tensorator_braiding K L

/-- The braided structure uses the original cycle tensorator. -/
theorem koszulLaxBraided_μ (K L : ChainComplex MC ℕ) :
    (koszulLaxBraided (R := R)).toLaxMonoidal.μ K L = tensorator K L := rfl

/-- Its unit is the original native homology unit comparison. -/
theorem koszulLaxBraided_ε :
    (koszulLaxBraided (R := R)).toLaxMonoidal.ε = unitMap (V := MC) := rfl

end HomologicalComplex.GradedHomology
