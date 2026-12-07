/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.GradedHomology.FlatKunneth
public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ProjectiveFlatKunneth
public import MathlibExt.CategoryTheory.GradedObject.FlatTensorComponents

/-!
# Earned projective-flat Künneth certificates

The canonical tensorator transfers native homology flatness to the tensor
complex, while the actual degree coproducts transfer term flatness.
Applying the general comparison again earns the square and triple
isomorphisms used by homology coalgebras. The coefficient input retains
only projective actual terms and flat native homology; the comparison
certificate is constructed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace HomologicalComplex.GradedHomology.FlatKunneth

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "H" => GradedHomology.homologyFunctor (V := MC)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- The actual tensor degree object is flat when both coefficient families are flat. -/
theorem tensor_terms_flat (K L : Ch)
    (hK : ∀ n : ℕ, Module.Flat R (K.X n))
    (hL : ∀ n : ℕ, Module.Flat R (L.X n)) (n : ℕ) :
    Module.Flat R ((K ⊗ L).X n) := by
  change Module.Flat R ((K.X ⊗ L.X) n)
  exact GradedObject.tensor_component_flat K.X L.X hK hL n

/-- The earned actual comparison transfers flat homology to the tensor complex. -/
theorem tensor_homology_flat (K L : Ch)
    (hK : ∀ n : ℕ, Module.Flat R (K.X n))
    (hHK : ∀ n : ℕ, Module.Flat R (K.homology n))
    (hL : ∀ n : ℕ, Module.Flat R (L.X n))
    (hHL : ∀ n : ℕ, Module.Flat R (L.homology n)) (n : ℕ) :
    Module.Flat R ((K ⊗ L).homology n) := by
  letI : IsIso (GradedHomology.tensorator K L n) :=
    tensorator_component_isIso_of_flat K L hK hHK hL hHL n
  letI : Module.Flat R ((H.obj K ⊗ H.obj L) n) :=
    GradedObject.tensor_component_flat (H.obj K) (H.obj L) hHK hHL n
  exact Module.Flat.of_linearEquiv (asIso (GradedHomology.tensorator K L n)).symm.toLinearEquiv

end HomologicalComplex.GradedHomology.FlatKunneth

namespace HomologicalComplex.HomologyCoalgebra.ProjectiveFlat

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- Projective actual terms and flat native homology earn both required canonical tensorators. -/
def comparisonData (K : Ch) (hP : ∀ n : ℕ, Projective (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n)) : Kunneth.Data K := by
  let hX : ∀ n : ℕ, Module.Flat R (K.X n) := terms_flat_of_projective K hP
  refine
    { square := GradedHomology.FlatKunneth.tensorator_isIso_of_flat K K hX hH hX hH
      triple := ?_ }
  have hXX : ∀ n : ℕ, Module.Flat R ((K ⊗ K).X n) :=
    GradedHomology.FlatKunneth.tensor_terms_flat K K hX hX
  have hHH : ∀ n : ℕ, Module.Flat R ((K ⊗ K).homology n) :=
    GradedHomology.FlatKunneth.tensor_homology_flat K K hX hH hX hH
  exact GradedHomology.FlatKunneth.tensorator_isIso_of_flat K (K ⊗ K) hX hH hXX hHH

/-- The coefficient certificate contains the original hypotheses and the comparisons they earn. -/
def ofProjectiveTermsFlatHomology (K : Ch) (hP : ∀ n : ℕ, Projective (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n)) : Data R K where
  projective := hP
  flat := hH
  comparison := comparisonData R K hP hH

end HomologicalComplex.HomologyCoalgebra.ProjectiveFlat
