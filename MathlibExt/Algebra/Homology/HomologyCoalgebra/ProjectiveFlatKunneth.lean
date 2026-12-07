/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.Kunneth
public import MathlibExt.Algebra.Category.ModuleCat.UniverseTensorExactness
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.Flat.Basic

/-!
# Projective and flat coefficient certificates for homology coalgebras

For a nonnegative module complex over a commutative ring, a
projective-flat Künneth certificate retains projectivity of the chain
objects, flatness of the homology modules, and the invertibility of
the actual canonical square and triple tensorators. These hypotheses
remain visible in the coefficient API that constructs its homology
coalgebra and its induced maps.

The scalar and module-carrier universes are independent. The ambient
tensor unit, closed structure and chain signs are the canonical
universe module structures.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace HomologicalComplex.HomologyCoalgebra.ProjectiveFlat

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "Gr" => GradedObject ℕ MC

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- The full coefficient hypotheses and actual canonical comparisons of a Künneth certificate. -/
structure Data (K : Ch) : Prop where
  /-- Each chain object is projective in its actual module category. -/
  projective : ∀ n : ℕ, Projective (K.X n)
  /-- Every native homology module is flat over the ground commutative ring. -/
  flat : ∀ n : ℕ, Module.Flat R (K.homology n)
  /-- The actual canonical square and triple homology tensorators are invertible. -/
  comparison : Kunneth.Data K

variable (K : Ch) [ComonObj K] (k : Data R K)

/-- The graded homology coalgebra retains the complete projective-flat comparison certificate. -/
def coalgebra : Comon Gr := Kunneth.homologyCoalgebra K k.comparison

/-- The actual degreewise carrier of the projective-flat homology coalgebra. -/
@[simp] theorem coalgebra_X (n : ℕ) : (coalgebra R K k).X n = K.homology n := rfl

/-- The actual coproduct obtained from the chain coproduct and canonical Künneth comparison. -/
def comul : (coalgebra R K k).X ⟶ (coalgebra R K k).X ⊗ (coalgebra R K k).X :=
  Kunneth.comul K k.comparison

/-- The actual counit obtained from the chain counit and canonical homology unit comparison. -/
def counit : (coalgebra R K k).X ⟶ 𝟙_ Gr := Kunneth.counit K k.comparison

/-- The coproduct retains the original chain map under the actual tensorator. -/
theorem comul_tensorator : comul R K k ≫ GradedHomology.tensorator K K =
    GradedHomology.homologyFunctor.map (ComonObj.comul (X := K)) :=
  Kunneth.comul_tensorator K k.comparison

/-- The counit retains the original chain counit under the canonical unit map. -/
theorem counit_unitMap : counit R K k ≫ GradedHomology.unitMap (V := MC) =
    GradedHomology.homologyFunctor.map (ComonObj.counit (X := K)) :=
  Kunneth.counit_unitMap K k.comparison

/-- The left counit law is derived for the actual projective-flat homology coalgebra. -/
theorem counit_comul : comul R K k ≫ (counit R K k ⊗ₘ 𝟙 (coalgebra R K k).X) =
    (λ_ (coalgebra R K k).X).inv := Kunneth.counit_comul K k.comparison

/-- The right counit law retains all coefficient hypotheses in its source certificate. -/
theorem comul_counit : comul R K k ≫ (𝟙 (coalgebra R K k).X ⊗ₘ counit R K k) =
    (ρ_ (coalgebra R K k).X).inv := Kunneth.comul_counit K k.comparison

/-- The source coalgebra and actual Künneth comparisons prove coassociativity. -/
theorem comul_assoc :
    comul R K k ≫ (comul R K k ⊗ₘ 𝟙 (coalgebra R K k).X) ≫
        (α_ (coalgebra R K k).X (coalgebra R K k).X (coalgebra R K k).X).hom =
      comul R K k ≫ (𝟙 (coalgebra R K k).X ⊗ₘ comul R K k) :=
  Kunneth.comul_assoc K k.comparison

section Morphisms

variable {K L : Ch} [ComonObj K] [ComonObj L] (k : Data R K) (l : Data R L)
  (f : K ⟶ L) [IsComonHom f]

/-- The native homology map receives a source coalgebra map with both full certificates retained. -/
def map : coalgebra R K k ⟶ coalgebra R L l := Kunneth.homologyMap k.comparison l.comparison f

/-- Forgetting the map yields the actual native homology map in each degree. -/
@[simp] theorem map_hom (n : ℕ) : (map R k l f).hom n = HomologicalComplex.homologyMap f n := rfl

/-- The actual induced homology map satisfies the counit compatibility law. -/
theorem map_counit : (map R k l f).hom ≫ counit R L l = counit R K k :=
  Kunneth.homologyMap_counit k.comparison l.comparison f

/-- The actual induced homology map satisfies the coproduct compatibility law. -/
theorem map_comul : (map R k l f).hom ≫ comul R L l =
    comul R K k ≫ ((map R k l f).hom ⊗ₘ (map R k l f).hom) :=
  Kunneth.homologyMap_comul k.comparison l.comparison f

end Morphisms

end HomologicalComplex.HomologyCoalgebra.ProjectiveFlat
