/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleVerticalTruncationMap
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalBoundedPlusCoefficientComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-!
# Actual terminal sections and bounded derived global sections on the small étale site

The étale object is the identity morphism of the original scheme. Its
terminal property is proved from the literal structure morphisms in the
small étale category. The native global-sections cone is limiting, and
its projection at this object gives the actual natural isomorphism from
global sections to sections over the scheme.

The bounded derived comparison maps this coefficient isomorphism on the
actual bounded injective model. It compares canonical total derived
global sections with the native bounded right-derived functor of
terminal-object sections, and retains the original native derived units.
This is the bounded target used for abelian-sheaf hypercohomology in
Stacks Project Tag 015A. A comparison with a spectral-sequence edge is
not asserted here.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace AlgebraicGeometry.Scheme.DerivedSections

universe u w vR vAb

variable (X : Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "HP" => DerivedCategory.Plus.homologyFunctor Ab
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)

/-- The actual object `X → X` of the original small étale category. -/
def smallEtaleIdentityObject : X.Etale := Scheme.Etale.mk (𝟙 X)

/-- Every étale object has exactly its structure morphism to the identity object. -/
def smallEtaleIdentityObject_isTerminal : IsTerminal (smallEtaleIdentityObject X) := by
  refine IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk U.hom (by
      change U.hom ≫ 𝟙 X = U.hom
      exact Category.comp_id _)) ?_
  intro U f
  apply MorphismProperty.Over.Hom.ext
  have h := MorphismProperty.Over.w f
  change f.left ≫ 𝟙 X = U.hom at h
  simpa only [Category.comp_id] using h

local notation "Σ" => (sheafSections X.smallEtaleTopology Ab).obj (op (smallEtaleIdentityObject X))

/-- The native limiting global-sections cone is evaluated at the actual terminal étale object. -/
def smallEtaleGlobalSectionsIdentityComponentIso (A : Sh) :
    Γ.obj A ≅ A.obj.obj (op (smallEtaleIdentityObject X)) :=
  A.isLimitConeΓ.conePointUniqueUpToIso
    (limitOfDiagramInitial (smallEtaleIdentityObject_isTerminal X).op A.obj)

@[simp]
theorem smallEtaleGlobalSectionsIdentityComponentIso_hom (A : Sh) :
    (smallEtaleGlobalSectionsIdentityComponentIso X A).hom =
      A.ΓRes (op (smallEtaleIdentityObject X)) := rfl

/-- The actual projection from global sections is natural in the abelian sheaf. -/
def smallEtaleGlobalSectionsIdentityIso : Γ ≅ Σ :=
  NatIso.ofComponents (smallEtaleGlobalSectionsIdentityComponentIso X) (fun f => by
    simp only [smallEtaleGlobalSectionsIdentityComponentIso_hom]
    exact Sheaf.ΓRes_naturality f (op (smallEtaleIdentityObject X)))

/-- The terminal comparison retains every component of the actual limiting global-sections cone. -/
theorem smallEtaleGlobalSectionsIdentityIso_limit_characteristic (A : Sh) (U : X.Etale) :
    (smallEtaleGlobalSectionsIdentityIso X).hom.app A ≫
        A.obj.map ((smallEtaleIdentityObject_isTerminal X).from U).op = A.ΓRes (op U) := by
  change A.ΓRes (op (smallEtaleIdentityObject X)) ≫
    A.obj.map ((smallEtaleIdentityObject_isTerminal X).from U).op = A.ΓRes (op U)
  exact A.ΓRes_map ((smallEtaleIdentityObject_isTerminal X).from U).op

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

local instance terminalΓ_leftExact : PreservesFiniteLimits Γ := by
  letI : PreservesLimitsOfSize.{0, 0} Γ :=
    (constantSheafΓAdj X.smallEtaleTopology Ab).rightAdjoint_preservesLimits
  infer_instance

local instance terminalSections_leftExact : PreservesFiniteLimits Σ := by
  letI : PreservesLimitsOfSize.{0, 0} Σ :=
    (constantSheafAdj X.smallEtaleTopology Ab
      (smallEtaleIdentityObject_isTerminal X)).rightAdjoint_preservesLimits
  infer_instance

/-- Canonical total derived global sections compare to the actual native bounded terminal-sections target. -/
def smallEtaleCanonicalToTerminalSectionsPlusIso
    (K : CochainComplex Sh ℤ) (b n : ℤ) [K.IsGE b] :
    (H n).obj (RΓ.obj (DerivedCategory.Q.obj K)) ≅
      (HP n).obj (Σ.rightDerivedFunctorPlus.obj (Functor.boundedComplexDerivedPlus K b)) :=
  Γ.canonicalBoundedToPlusCoefficientIso Σ (smallEtaleGlobalSectionsIdentityIso X) K b n

/-- Complex naturality uses the original derived maps on both actual targets. -/
theorem smallEtaleCanonicalToTerminalSectionsPlusIso_naturality
    {K L : CochainComplex Sh ℤ} (f : K ⟶ L) (b c n : ℤ) [K.IsGE b] [L.IsGE c] :
    (H n).map (RΓ.map (DerivedCategory.Q.map f)) ≫
        (smallEtaleCanonicalToTerminalSectionsPlusIso X L c n).hom =
      (smallEtaleCanonicalToTerminalSectionsPlusIso X K b n).hom ≫
        (HP n).map (Σ.rightDerivedFunctorPlus.map (Functor.boundedComplexDerivedPlusMap f b c)) :=
  Γ.canonicalBoundedToPlusCoefficientIso_naturality Σ (smallEtaleGlobalSectionsIdentityIso X) f b c n

/-- The actual coefficient projection and bounded native derived unit are retained. -/
theorem smallEtaleCanonicalToTerminalSectionsPlusIso_unit
    (K : CochainComplex Sh ℤ) (b n : ℤ) [K.IsGE b] :
    Γ.canonicalCochainCohomologyUnit K n ≫
        (smallEtaleCanonicalToTerminalSectionsPlusIso X K b n).hom =
      homologyMap (((smallEtaleGlobalSectionsIdentityIso X).hom.mapHomologicalComplex
          (ComplexShape.up ℤ)).app K) n ≫
        Σ.rightDerivedFunctorPlusBoundedComplexCohomologyUnit K b n :=
  Γ.canonicalBoundedToPlusCoefficientIso_unit Σ (smallEtaleGlobalSectionsIdentityIso X) K b n

/-- On a native bounded cochain object, the comparison retains the literal native homotopy-derived unit. -/
theorem smallEtaleCanonicalToTerminalSectionsPlusIso_native_unit
    (K : CochainComplex.Plus Sh) (b n : ℤ) [K.obj.IsGE b] :
    Γ.canonicalCochainCohomologyUnit K.obj n ≫
        (smallEtaleCanonicalToTerminalSectionsPlusIso X K.obj b n).hom =
      homologyMap (((smallEtaleGlobalSectionsIdentityIso X).hom.mapHomologicalComplex
          (ComplexShape.up ℤ)).app K.obj) n ≫
        Σ.rightDerivedFunctorPlusNativeCohomologyUnit K n :=
  Γ.canonicalBoundedToPlusCoefficientIso_native_unit Σ (smallEtaleGlobalSectionsIdentityIso X) K b n

/-- The vertical map read at the actual bounded terminal-sections target. -/
def smallEtaleTerminalSectionsVerticalMap
    (K : CochainComplex Sh ℤ) (b n : ℤ) [K.IsGE b] :
    (HP n).obj (Σ.rightDerivedFunctorPlus.obj (Functor.boundedComplexDerivedPlus K b)) ⟶
      Γ.obj (K.homology n) :=
  (smallEtaleCanonicalToTerminalSectionsPlusIso X K b n).inv ≫
    smallEtaleCanonicalVerticalTruncationMap X K b n

/-- After the earned comparison, this is the literal canonical truncation map. -/
theorem smallEtaleTerminalSectionsVerticalMap_canonical_transport
    (K : CochainComplex Sh ℤ) (b n : ℤ) [K.IsGE b] :
    (smallEtaleCanonicalToTerminalSectionsPlusIso X K b n).hom ≫
        smallEtaleTerminalSectionsVerticalMap X K b n =
      smallEtaleCanonicalVerticalTruncationMap X K b n := by
  simp only [smallEtaleTerminalSectionsVerticalMap, Iso.hom_inv_id_assoc]

/-- The same actual single-sheaf inverse formula now has the bounded terminal-sections source. -/
theorem smallEtaleTerminalSectionsVerticalMap_single_formula
    (K : CochainComplex Sh ℤ) (b n : ℤ) [K.IsGE b] :
    smallEtaleTerminalSectionsVerticalMap X K b n =
      (smallEtaleCanonicalToTerminalSectionsPlusIso X K b n).inv ≫
        smallEtaleCanonicalTruncationHomologyMap X K n ≫
          (smallEtaleCanonicalSingleToTruncationHomologyIso X K n).inv ≫
            (smallEtaleCanonicalSingleHomologyIso X (K.homology n) n).hom := by
  rw [smallEtaleTerminalSectionsVerticalMap, smallEtaleCanonicalVerticalTruncationMap_single_formula]
  simp only [Category.assoc]

end AlgebraicGeometry.Scheme.DerivedSections
