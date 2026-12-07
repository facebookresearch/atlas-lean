/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.TruncationMaps
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsSpectralSequenceEdges
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Smart truncation maps and infinity edges for small étale derived sections

For abelian sheaves on the small étale site of a scheme, the canonical
bounded-below right-derived global-sections functor sends the smart upper
inclusion and lower projection to the maps identified below. The vertical
formulas apply on every lower-bound domain and in every integer degree.
The horizontal formulas use connective inputs and nonnegative degrees.
Both use the existing right-derived truncation spectral sequence and its
native page maps, inverse-page limit and restriction-kernel filtration.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})
local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

local instance : PreservesFiniteLimits Γ := by
  letI : PreservesLimitsOfSize.{0, 0} Γ :=
    (constantSheafΓAdj X.smallEtaleTopology Ab).rightAdjoint_preservesLimits
  infer_instance

/-- The integer-degree vertical axis comparison for abelian small étale sheaves,
using the actual degree-zero derived-unit normalization. -/
abbrev smallEtaleDerivedSectionsVerticalIntegerAxisIso
    (K : DerivedCategory.Plus Sh) (n : ℤ) :=
  Γ.rightDerivedFunctorPlusVerticalIntegerAxisIso K n

/-- The vertical infinity edge on a specified lower-bound domain. -/
abbrev smallEtaleDerivedSectionsVerticalIntegerInfinityEdge
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor Ab n).obj (Γ.rightDerivedFunctorPlus.obj K) ⟶
      Γ.obj ((DerivedCategory.Plus.homologyFunctor Sh n).obj K) :=
  Γ.rightDerivedFunctorPlusVerticalIntegerInfinityEdge K b n

/-- The infinity factor whose target is derived cohomology of the actual lower truncation. -/
abbrev smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor Ab n).obj (Γ.rightDerivedFunctorPlus.obj K) ⟶
      (DerivedCategory.Plus.homologyFunctor Ab n).obj
        (Γ.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.TStructure.t.truncGE n).obj K)) :=
  Γ.rightDerivedFunctorPlusTruncGEHomologyInfinityFactor K b n

/-- The infinity factor whose source is derived cohomology of the actual upper truncation. -/
abbrev smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor
    (n : ℕ) (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).obj
        (Γ.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.TStructure.t.truncLE 0).obj K)) ⟶
      (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).obj (Γ.rightDerivedFunctorPlus.obj K) :=
  Γ.rightDerivedFunctorPlusTruncLEHomologyInfinityFactor n K

/-- The actual lower-truncation projection under derived global sections
equals the same native infinity factor on every bounded-below input. -/
theorem smallEtaleDerivedSectionsTruncGEHomologyMap_eq_infinityFactor
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor Ab n).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGEπ n).app K)) =
      smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K b n :=
  Γ.rightDerivedFunctorPlusTruncGEHomologyMap_eq_infinityFactor K b n

/-- The actual upper-truncation inclusion under derived global sections
equals its horizontal infinity factor on connective inputs. -/
theorem smallEtaleDerivedSectionsTruncLEHomologyMap_eq_infinityFactor
    (n : ℕ) (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncLEι 0).app K)) =
      smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X n K :=
  Γ.rightDerivedFunctorPlusTruncLEHomologyMap_eq_infinityFactor n K

/-- The original map to the global sections of the cohomology sheaf is
the integer-degree infinity edge for the same complex and any of its lower bounds. -/
theorem smallEtaleDerivedSectionsVerticalEdge_eq_integerInfinityEdge
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] (n : ℤ) :
    smallEtaleDerivedSectionsVerticalEdge.{u, w} X n K =
      smallEtaleDerivedSectionsVerticalIntegerInfinityEdge.{u, w} X K b n :=
  (Γ.rightDerivedFunctorPlusVerticalIntegerInfinityEdge_eq_verticalEdge K b n).symm

/-- The lower projection followed by the inverse single-to-truncation comparison
and the ordinary sections comparison is the same integer-degree infinity edge. -/
theorem smallEtaleDerivedSectionsVerticalTruncation_normalized_eq_integerInfinityEdge
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor Ab n).map
        ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X n).app K) ≫
      (smallEtaleSingleToTruncGEHomologyIso.{u, w} X n K).inv ≫
      (smallEtaleSingleDerivedHomologyIso.{u, w} X n).hom.app
        ((DerivedCategory.Plus.homologyFunctor Sh n).obj K) =
      smallEtaleDerivedSectionsVerticalIntegerInfinityEdge.{u, w} X K b n := by
  rw [← smallEtaleDerivedSectionsVerticalEdge_eq.{u, w} X n K]
  exact smallEtaleDerivedSectionsVerticalEdge_eq_integerInfinityEdge.{u, w} X K b n

/-- The integer-degree vertical axis preserves the same sequence's native page-two map. -/
@[reassoc]
theorem smallEtaleDerivedSectionsVerticalIntegerAxisIso_naturality
    {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) (n : ℤ) :
    (Γ.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (0, n) ≫
        (smallEtaleDerivedSectionsVerticalIntegerAxisIso.{u, w} X L n).hom =
      (smallEtaleDerivedSectionsVerticalIntegerAxisIso.{u, w} X K n).hom ≫
        Γ.map ((DerivedCategory.Plus.homologyFunctor Sh n).map f) :=
  Γ.rightDerivedFunctorPlusVerticalIntegerAxisIso_naturality f n

/-- The vertical infinity edge is natural in the original derived sheaf morphism. -/
@[reassoc]
theorem smallEtaleDerivedSectionsVerticalIntegerInfinityEdge_naturality
    {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) (b n : ℤ) [K.IsGE b] [L.IsGE b] :
    (DerivedCategory.Plus.homologyFunctor Ab n).map (Γ.rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsVerticalIntegerInfinityEdge.{u, w} X L b n =
      smallEtaleDerivedSectionsVerticalIntegerInfinityEdge.{u, w} X K b n ≫
        Γ.map ((DerivedCategory.Plus.homologyFunctor Sh n).map f) :=
  Γ.rightDerivedFunctorPlusVerticalIntegerInfinityEdge_naturality f b n

/-- The lower-truncation infinity factor commutes with the actual lower-truncated input map. -/
@[reassoc]
theorem smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor_naturality
    {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) (b n : ℤ) [K.IsGE b] [L.IsGE b] :
    (DerivedCategory.Plus.homologyFunctor Ab n).map (Γ.rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X L b n =
      smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K b n ≫
        (DerivedCategory.Plus.homologyFunctor Ab n).map
          (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGE n).map f)) :=
  Γ.rightDerivedFunctorPlusTruncGEHomologyInfinityFactor_naturality f b n

/-- The upper-truncation infinity factor commutes with the actual upper-truncated input map. -/
@[reassoc]
theorem smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor_naturality
    (n : ℕ) {K L : DerivedCategory.Plus Sh} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncLE 0).map f)) ≫
        smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X n L =
      smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X n K ≫
        (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).map (Γ.rightDerivedFunctorPlus.map f) :=
  Γ.rightDerivedFunctorPlusTruncLEHomologyInfinityFactor_naturality n f

end AlgebraicGeometry.Scheme.DerivedSections
