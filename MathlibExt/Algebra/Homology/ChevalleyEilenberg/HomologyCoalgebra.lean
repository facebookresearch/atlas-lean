/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraNaturality
public import MathlibExt.Algebra.Homology.HomologyCoalgebra.Kunneth
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraTransportFunctor

/-!
# The CE coalgebra on graded homology

The source is the canonical CE chain coalgebra. Its coproduct and
counit induce the homology coalgebra through the actual canonical
cycle tensorator. Square and triple Künneth certificates are explicit.
Every Lie map preserving those certificates induces a native
comonoid morphism on homology. The construction adds no characteristic,
freeness or flatness conclusion to the CE complex itself.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace ChevalleyEilenberg.HomologyTransport

variable (R : Type u) [CommRing R]

local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "Gr" => GradedObject ℕ MC

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

variable (L : Type v) [LieRing L] [LieAlgebra R L]

local notation "C" => (canonicalChainData R L).complex
local instance sourceComon : ComonObj C := nativeComonObj R L

/-- The canonical Künneth comparison data for the CE tensor square and right triple. -/
abbrev Data := HomologicalComplex.HomologyCoalgebra.Kunneth.Data C

/-- The graded CE homology coalgebra is constructed from the canonical chain coalgebra. -/
def coalgebra (k : Data R L) : Comon Gr :=
  HomologicalComplex.HomologyCoalgebra.Kunneth.homologyCoalgebra C k

/-- The actual carrier of the CE homology coalgebra is degreewise native homology. -/
@[simp] theorem coalgebra_X (k : Data R L) (n : ℕ) :
    (coalgebra R L k).X n = C.homology n := rfl

/-- The CE homology coproduct uses the actual canonical tensor comparison. -/
def comul (k : Data R L) : (coalgebra R L k).X ⟶
    (coalgebra R L k).X ⊗ (coalgebra R L k).X :=
  HomologicalComplex.HomologyCoalgebra.Kunneth.comul C k

/-- The CE homology counit uses the canonical single-unit homology comparison. -/
def counit (k : Data R L) : (coalgebra R L k).X ⟶ 𝟙_ Gr :=
  HomologicalComplex.HomologyCoalgebra.Kunneth.counit C k

/-- Composing the CE homology coproduct with the tensorator recovers the native coproduct map. -/
theorem comul_tensorator (k : Data R L) :
    comul R L k ≫ HomologicalComplex.GradedHomology.tensorator C C =
      (HomologicalComplex.GradedHomology.homologyFunctor (V := MC)).map
        (nativeComplexComul R L) :=
  HomologicalComplex.HomologyCoalgebra.Kunneth.comul_tensorator C k

/-- Composing the CE homology counit with the unit map recovers the native chain counit image. -/
theorem counit_unitMap (k : Data R L) :
    counit R L k ≫ HomologicalComplex.GradedHomology.unitMap (V := MC) =
      (HomologicalComplex.GradedHomology.homologyFunctor (V := MC)).map
        (nativeComplexCounit R L) :=
  HomologicalComplex.HomologyCoalgebra.Kunneth.counit_unitMap C k

/-- The left counit law for CE homology is derived from the source native coalgebra. -/
theorem counit_comul (k : Data R L) :
    comul R L k ≫ (counit R L k ⊗ₘ 𝟙 (coalgebra R L k).X) =
      (λ_ (coalgebra R L k).X).inv :=
  HomologicalComplex.HomologyCoalgebra.Kunneth.counit_comul C k

/-- The right counit law for the actual CE homology coalgebra. -/
theorem comul_counit (k : Data R L) :
    comul R L k ≫ (𝟙 (coalgebra R L k).X ⊗ₘ counit R L k) =
      (ρ_ (coalgebra R L k).X).inv :=
  HomologicalComplex.HomologyCoalgebra.Kunneth.comul_counit C k

/-- Coassociativity of CE homology uses the actual source law and triple Künneth comparison. -/
theorem comul_assoc (k : Data R L) :
    comul R L k ≫ (comul R L k ⊗ₘ 𝟙 (coalgebra R L k).X) ≫
        (α_ (coalgebra R L k).X (coalgebra R L k).X (coalgebra R L k).X).hom =
      comul R L k ≫ (𝟙 (coalgebra R L k).X ⊗ₘ comul R L k) :=
  HomologicalComplex.HomologyCoalgebra.Kunneth.comul_assoc C k

section LieMaps

variable {L L' L'' : Type v} [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']

/-- A Lie map gives the native degreewise homology map as a morphism of the constructed coalgebras. -/
def map (k : Data R L) (k' : Data R L') (f : L →ₗ⁅R⁆ L') :
    coalgebra R L k ⟶ coalgebra R L' k' := by
  letI : ComonObj (canonicalChainData R L).complex := nativeComonObj R L
  letI : ComonObj (canonicalChainData R L').complex := nativeComonObj R L'
  letI : IsComonHom (nativeComplexMap R L f) := nativeComplexMapIsComonHom R L f
  exact HomologicalComplex.HomologyCoalgebra.Kunneth.homologyMap k k' (nativeComplexMap R L f)

/-- The coalgebra homology map has the existing native homology map in each degree. -/
@[simp] theorem map_hom (k : Data R L) (k' : Data R L') (f : L →ₗ⁅R⁆ L') (n : ℕ) :
    (map R k k' f).hom n = HomologicalComplex.homologyMap (nativeComplexMap R L f) n := rfl

/-- Identity Lie maps induce identity maps of the actual CE homology coalgebra. -/
@[simp] theorem map_id (k : Data R L) :
    map R k k (LieHom.id : L →ₗ⁅R⁆ L) = 𝟙 (coalgebra R L k) := by
  apply Comon.ext
  change (HomologicalComplex.GradedHomology.homologyFunctor (V := MC)).map
    (nativeComplexMap R L LieHom.id) = 𝟙 _
  rw [nativeComplexMap_id, Functor.map_id]

/-- The CE homology coalgebra maps compose in the order of their Lie maps. -/
theorem map_comp (k : Data R L) (k' : Data R L') (k'' : Data R L'')
    (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'') :
    map R k k' f ≫ map R k' k'' g = map R k k'' (g.comp f) := by
  apply Comon.ext
  change (HomologicalComplex.GradedHomology.homologyFunctor (V := MC)).map
      (nativeComplexMap R L f) ≫
    (HomologicalComplex.GradedHomology.homologyFunctor (V := MC)).map
      (nativeComplexMap R L' g) = _
  rw [← Functor.map_comp, nativeComplexMap_comp]
  rfl

end LieMaps

end ChevalleyEilenberg.HomologyTransport
