/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsTruncationInfinityMaps

/-!
# Degree-two and degree-three truncation maps for abelian small étale sheaves

The examples use the canonical right-derived global-sections functor of
the whole abelian-sheaf category on an arbitrary scheme's small étale site.
The lower-truncation examples allow lower bound `-2` and use the actual
inverse single-to-truncation comparison. The upper-truncation examples
use connective inputs. Naturality is tested on original derived sheaf maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory
open AlgebraicGeometry.Scheme.DerivedSections

namespace SmallEtaleDerivedSectionsTruncationInfinityMapsTests

variable (X : AlgebraicGeometry.Scheme.{u})
local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

example (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor Ab 2).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncLEι 0).app K)) =
      smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X 2 K :=
  smallEtaleDerivedSectionsTruncLEHomologyMap_eq_infinityFactor.{u, w} X 2 K

example (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor Ab 3).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncLEι 0).app K)) =
      smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X 3 K :=
  smallEtaleDerivedSectionsTruncLEHomologyMap_eq_infinityFactor.{u, w} X 3 K

example (K : DerivedCategory.Plus Sh) [K.IsGE (-2)] :
    (DerivedCategory.Plus.homologyFunctor Ab 2).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGEπ 2).app K)) =
      smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K (-2) 2 :=
  smallEtaleDerivedSectionsTruncGEHomologyMap_eq_infinityFactor.{u, w} X K (-2) 2

example (K : DerivedCategory.Plus Sh) [K.IsGE (-2)] :
    (DerivedCategory.Plus.homologyFunctor Ab 3).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGEπ 3).app K)) =
      smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K (-2) 3 :=
  smallEtaleDerivedSectionsTruncGEHomologyMap_eq_infinityFactor.{u, w} X K (-2) 3

example (K : DerivedCategory.Plus Sh) [K.IsGE (-2)] :
    (DerivedCategory.Plus.homologyFunctor Ab 2).map
        ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 2).app K) ≫
      (smallEtaleSingleToTruncGEHomologyIso.{u, w} X 2 K).inv ≫
      (smallEtaleSingleDerivedHomologyIso.{u, w} X 2).hom.app
        ((DerivedCategory.Plus.homologyFunctor Sh 2).obj K) =
      smallEtaleDerivedSectionsVerticalIntegerInfinityEdge.{u, w} X K (-2) 2 :=
  smallEtaleDerivedSectionsVerticalTruncation_normalized_eq_integerInfinityEdge.{u, w}
    X K (-2) 2

example {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) :
    (Γ.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (0, (3 : ℤ)) ≫
        (smallEtaleDerivedSectionsVerticalIntegerAxisIso.{u, w} X L 3).hom =
      (smallEtaleDerivedSectionsVerticalIntegerAxisIso.{u, w} X K 3).hom ≫
        Γ.map ((DerivedCategory.Plus.homologyFunctor Sh 3).map f) :=
  smallEtaleDerivedSectionsVerticalIntegerAxisIso_naturality.{u, w} X f 3

example {K L : DerivedCategory.Plus Sh} [K.IsGE (-2)] [L.IsGE (-2)] (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor Ab 3).map (Γ.rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X L (-2) 3 =
      smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K (-2) 3 ≫
        (DerivedCategory.Plus.homologyFunctor Ab 3).map
          (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGE 3).map f)) :=
  smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor_naturality.{u, w} X f (-2) 3

example {K L : DerivedCategory.Plus Sh} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor Ab 2).map
        (Γ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncLE 0).map f)) ≫
        smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X 2 L =
      smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X 2 K ≫
        (DerivedCategory.Plus.homologyFunctor Ab 2).map (Γ.rightDerivedFunctorPlus.map f) :=
  smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor_naturality.{u, w} X 2 f

example {K L : DerivedCategory.Plus Sh} [K.IsGE (-3)] [L.IsGE (-3)] (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor Ab 2).map (Γ.rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsVerticalIntegerInfinityEdge.{u, w} X L (-3) 2 =
      smallEtaleDerivedSectionsVerticalIntegerInfinityEdge.{u, w} X K (-3) 2 ≫
        Γ.map ((DerivedCategory.Plus.homologyFunctor Sh 2).map f) :=
  smallEtaleDerivedSectionsVerticalIntegerInfinityEdge_naturality.{u, w} X f (-3) 2

end SmallEtaleDerivedSectionsTruncationInfinityMapsTests
