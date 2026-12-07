/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsTruncationInfinityMaps

/-!
# Negation and the limiting truncation maps for small étale sections

For abelian sheaves on an arbitrary scheme's small étale site, these
clients use the lower and upper smart-truncation morphisms under bounded
right-derived global sections. Their cohomology maps are the corresponding
limiting-page factors. Negation commutes with those factors through the
original truncated input map.

The degree-two and degree-three clients retain the literal truncation
projection or inclusion. The vertical readouts also retain the inverse
single-sheaf comparison and the ordinary degree-zero sections comparison.
The lower bound is explicit; none of these clauses assumes that the
cohomology groups are nonzero or that global sections are exact.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.DerivedSections

namespace SmallEtaleTruncationInfinityNegationTests

variable (X : AlgebraicGeometry.Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

local instance globalSectionsPreservesFiniteLimits : PreservesFiniteLimits Γ := by
  letI : PreservesLimitsOfSize.{0, 0} Γ :=
    (constantSheafΓAdj X.smallEtaleTopology Ab).rightAdjoint_preservesLimits
  infer_instance

/-- The lower-truncated negation is the map occurring in the actual infinity square. -/
theorem negationLowerInfinityFactorClient
    (K : DerivedCategory.Plus Sh) (b n : ℤ) [K.IsGE b] :
    -(𝟙 _) ≫ smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K b n =
      smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K b n ≫ -(𝟙 _) := by
  simpa only [Functor.map_neg, Functor.map_id] using
    smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor_naturality.{u, w}
      X (-(𝟙 K)) b n

/-- The upper-truncated negation is likewise the original map of the horizontal factor. -/
theorem negationUpperInfinityFactorClient
    (K : DerivedCategory.Plus Sh) [K.IsGE 0] (n : ℕ) :
    -(𝟙 _) ≫ smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X n K =
      smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X n K ≫ -(𝟙 _) := by
  simpa only [Functor.map_neg, Functor.map_id] using
    smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor_naturality.{u, w}
      X n (-(𝟙 K))

/-- In degree two the literal lower projection gives the same negation-compatible factor. -/
theorem lowerProjectionDegreeTwoClient
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] :
    -(𝟙 _) ≫ (DerivedCategory.Plus.homologyFunctor Ab 2).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGEπ 2).app K)) =
      smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K b 2 ≫ -(𝟙 _) := by
  rw [smallEtaleDerivedSectionsTruncGEHomologyMap_eq_infinityFactor.{u, w} X K b 2]
  exact negationLowerInfinityFactorClient.{u, w} X K b 2

/-- The same degree-three equation uses the lower projection at cut three. -/
theorem lowerProjectionDegreeThreeClient
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] :
    -(𝟙 _) ≫ (DerivedCategory.Plus.homologyFunctor Ab 3).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGEπ 3).app K)) =
      smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K b 3 ≫ -(𝟙 _) := by
  rw [smallEtaleDerivedSectionsTruncGEHomologyMap_eq_infinityFactor.{u, w} X K b 3]
  exact negationLowerInfinityFactorClient.{u, w} X K b 3

/-- The degree-two vertical readout retains both single-sheaf and ordinary-section maps. -/
theorem normalizedVerticalDegreeTwoClient
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] :
    (DerivedCategory.Plus.homologyFunctor Ab 2).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGEπ 2).app K)) ≫
      (smallEtaleSingleToTruncGEHomologyIso.{u, w} X 2 K).inv ≫
      (smallEtaleSingleDerivedHomologyIso.{u, w} X 2).hom.app
        ((DerivedCategory.Plus.homologyFunctor Sh 2).obj K) =
      smallEtaleDerivedSectionsVerticalIntegerInfinityEdge.{u, w} X K b 2 := by
  exact smallEtaleDerivedSectionsVerticalTruncation_normalized_eq_integerInfinityEdge.{u, w}
    X K b 2

/-- The degree-three vertical readout uses the same unit-normalized integer axis. -/
theorem normalizedVerticalDegreeThreeClient
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] :
    (DerivedCategory.Plus.homologyFunctor Ab 3).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGEπ 3).app K)) ≫
      (smallEtaleSingleToTruncGEHomologyIso.{u, w} X 3 K).inv ≫
      (smallEtaleSingleDerivedHomologyIso.{u, w} X 3).hom.app
        ((DerivedCategory.Plus.homologyFunctor Sh 3).obj K) =
      smallEtaleDerivedSectionsVerticalIntegerInfinityEdge.{u, w} X K b 3 := by
  exact smallEtaleDerivedSectionsVerticalTruncation_normalized_eq_integerInfinityEdge.{u, w}
    X K b 3

/-- The degree-two upper inclusion uses the same truncated negation and horizontal factor. -/
theorem upperInclusionDegreeTwoClient
    (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor Ab 2).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncLE 0).map
          (-(𝟙 K)))) ≫
      (DerivedCategory.Plus.homologyFunctor Ab 2).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncLEι 0).app K)) =
      smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X 2 K ≫
        (DerivedCategory.Plus.homologyFunctor Ab 2).map
          (Γ.rightDerivedFunctorPlus.map (-(𝟙 K))) := by
  rw [smallEtaleDerivedSectionsTruncLEHomologyMap_eq_infinityFactor.{u, w} X 2 K]
  exact smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor_naturality.{u, w} X 2 (-(𝟙 K))

/-- The degree-three upper inclusion keeps the same cut zero and degree-three readout. -/
theorem upperInclusionDegreeThreeClient
    (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor Ab 3).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncLE 0).map
          (-(𝟙 K)))) ≫
      (DerivedCategory.Plus.homologyFunctor Ab 3).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncLEι 0).app K)) =
      smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X 3 K ≫
        (DerivedCategory.Plus.homologyFunctor Ab 3).map
          (Γ.rightDerivedFunctorPlus.map (-(𝟙 K))) := by
  rw [smallEtaleDerivedSectionsTruncLEHomologyMap_eq_infinityFactor.{u, w} X 3 K]
  exact smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor_naturality.{u, w} X 3 (-(𝟙 K))

/-- The page-two map induced by negation uses the same degree-zero sections axis. -/
theorem verticalAxisNegationClient (K : DerivedCategory.Plus Sh) (n : ℤ) :
    (Γ.rightDerivedFunctorPlusSpectralSequencePageMap (-(𝟙 K)) 2 le_rfl).f (0, n) ≫
        (smallEtaleDerivedSectionsVerticalIntegerAxisIso.{u, w} X K n).hom =
      -(smallEtaleDerivedSectionsVerticalIntegerAxisIso.{u, w} X K n).hom := by
  simpa only [Functor.map_neg, Functor.map_id, Preadditive.comp_neg, Category.comp_id] using
    smallEtaleDerivedSectionsVerticalIntegerAxisIso_naturality.{u, w} X (-(𝟙 K)) n

end SmallEtaleTruncationInfinityNegationTests
