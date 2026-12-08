/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalVerticalSingleNormalization
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Actual vertical truncation maps for small étale abelian sheaves

The coefficient category is arbitrary abelian sheaves on the original
small étale site, in the common scheme/coefficient universe. The existing
canonical total right-derived global-sections functor is used verbatim.
The input has an actual lower cohomological bound and an integer retained
degree. All target and single-sheaf comparisons come from the native
bounded injective model and preserved cycles kernel.

The displayed equalities concern the actual derived projection,
single-sheaf map, units and coefficient/complex maps. They use no
quasi-coherent or structure-sheaf condition, target projectivity or affine
acyclicity. Equality with a spectral-sequence edge is a separate open
comparison; no spectral sequence is imported here.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace AlgebraicGeometry.Scheme.DerivedSections

universe u w vR vAb

variable (X : Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

local instance smallEtaleΓ_leftExact : PreservesFiniteLimits Γ := by
  letI : PreservesLimitsOfSize.{0, 0} Γ :=
    (constantSheafΓAdj X.smallEtaleTopology Ab).rightAdjoint_preservesLimits
  infer_instance

/-- The literal image of `K → τ≥n K` under the actual canonical derived-sections functor. -/
def smallEtaleCanonicalTruncationHomologyMap (K : CochainComplex Sh ℤ) (n : ℤ) :
    (H n).obj (RΓ.obj (DerivedCategory.Q.obj K)) ⟶
      (H n).obj (RΓ.obj (DerivedCategory.Q.obj (K.truncGE n))) :=
  Γ.canonicalBoundedTruncationHomologyMap K n

/-- The actual vertical map, with the target comparison earned from the first retained degree. -/
def smallEtaleCanonicalVerticalTruncationMap (K : CochainComplex Sh ℤ) (b n : ℤ) [K.IsGE b] :
    (H n).obj (RΓ.obj (DerivedCategory.Q.obj K)) ⟶ Γ.obj (K.homology n) :=
  Γ.canonicalBoundedVerticalTruncationMap K b n

/-- The actual single-sheaf comparison in canonical derived cohomology. -/
def smallEtaleCanonicalSingleHomologyIso (A : Sh) (n : ℤ) :
    (H n).obj (RΓ.obj ((DerivedCategory.singleFunctor Sh n).obj A)) ≅ Γ.obj A :=
  Γ.canonicalDerivedSingleHomologyIso A n

/-- The actual derived single-sheaf-to-lower-truncation map and its earned first-degree isomorphism. -/
def smallEtaleCanonicalSingleToTruncationHomologyIso (K : CochainComplex Sh ℤ) (n : ℤ) :
    (H n).obj (RΓ.obj ((DerivedCategory.singleFunctor Sh n).obj (K.homology n))) ≅
      (H n).obj (RΓ.obj (DerivedCategory.Q.obj (K.truncGE n))) :=
  Γ.canonicalDerivedSingleToLowerTruncationHomologyIso K n

/-- This is the requested equality of actual projection, inverse single-sheaf map and coefficient comparison. -/
theorem smallEtaleCanonicalVerticalTruncationMap_single_formula
    (K : CochainComplex Sh ℤ) (b n : ℤ) [K.IsGE b] :
    smallEtaleCanonicalVerticalTruncationMap X K b n =
      smallEtaleCanonicalTruncationHomologyMap X K n ≫
        (smallEtaleCanonicalSingleToTruncationHomologyIso X K n).inv ≫
          (smallEtaleCanonicalSingleHomologyIso X (K.homology n) n).hom :=
  Γ.canonicalBoundedVerticalTruncationMap_native_single_formula K b n

/-- Naturality retains the actual derived and cohomology-sheaf morphisms. -/
theorem smallEtaleCanonicalVerticalTruncationMap_naturality
    {K L : CochainComplex Sh ℤ} (f : K ⟶ L) (b c n : ℤ) [K.IsGE b] [L.IsGE c] :
    (H n).map (RΓ.map (DerivedCategory.Q.map f)) ≫ smallEtaleCanonicalVerticalTruncationMap X L c n =
      smallEtaleCanonicalVerticalTruncationMap X K b n ≫ Γ.map (homologyMap f n) :=
  Γ.canonicalBoundedVerticalTruncationMap_naturality f b c n

theorem smallEtaleCanonicalVerticalTruncationMap_lowerBound_independent
    (K : CochainComplex Sh ℤ) (b c n : ℤ) [K.IsGE b] [K.IsGE c] :
    smallEtaleCanonicalVerticalTruncationMap X K b n = smallEtaleCanonicalVerticalTruncationMap X K c n :=
  Γ.canonicalBoundedVerticalTruncationMap_lowerBound_independent K b c n

/-- The actual original coefficient unit into the canonical cohomology of a cochain single sheaf. -/
def smallEtaleCanonicalCochainSingleUnit (A : Sh) (n : ℤ) :
    Γ.obj A ⟶ (H n).obj (RΓ.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor Sh n).obj A))) :=
  Γ.canonicalBoundedSingleUnit A n

/-- On a single sheaf, the vertical map and original cohomology chart recover the actual coefficient section. -/
theorem smallEtaleCanonicalCochainSingleUnit_vertical (A : Sh) (n : ℤ) :
    smallEtaleCanonicalCochainSingleUnit X A n ≫
        smallEtaleCanonicalVerticalTruncationMap X ((CochainComplex.singleFunctor Sh n).obj A) n n ≫
          Γ.map (singleObjHomologySelfIso (ComplexShape.up ℤ) n A).hom = 𝟙 (Γ.obj A) := by
  rw [smallEtaleCanonicalVerticalTruncationMap, Γ.canonicalBoundedVerticalTruncationMap_firstDegree]
  exact Γ.canonicalBoundedSingleUnit_comp_comparison A n

/-- A genuine coefficient morphism is computed after the same actual single-sheaf unit and vertical comparison. -/
theorem smallEtaleCanonicalCochainSingleUnit_coefficient
    (n : ℤ) {A B : Sh} (f : A ⟶ B) :
    smallEtaleCanonicalCochainSingleUnit X A n ≫
        (H n).map (RΓ.map (DerivedCategory.Q.map ((CochainComplex.singleFunctor Sh n).map f))) ≫
          smallEtaleCanonicalVerticalTruncationMap X ((CochainComplex.singleFunctor Sh n).obj B) n n ≫
            Γ.map (singleObjHomologySelfIso (ComplexShape.up ℤ) n B).hom = Γ.map f := by
  rw [smallEtaleCanonicalVerticalTruncationMap, Γ.canonicalBoundedVerticalTruncationMap_firstDegree]
  exact Γ.canonicalBoundedSingleUnit_map_comparison n f

end AlgebraicGeometry.Scheme.DerivedSections
