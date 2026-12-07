/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusVerticalTruncation
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleCoefficientSections
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Lower truncation for derived sections on the small étale site

The coefficients are abelian sheaves on the small étale site of an arbitrary scheme.
The global-sections functor has the canonical bounded-below right derived functor.
Its lower-truncation map is the image of the actual standard truncation projection,
and the single-sheaf comparison uses the canonical derived shift data.
-/

@[expose] public section

noncomputable section

universe u w vR vAb

open CategoryTheory

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

local instance globalSectionsPreservesFiniteLimits : PreservesFiniteLimits Γ := by
  letI : PreservesLimitsOfSize.{0, 0} Γ :=
    (constantSheafΓAdj X.smallEtaleTopology Ab).rightAdjoint_preservesLimits
  infer_instance

/-- Derived global sections of `K` map to derived global sections of `τ≥n K` through
the actual lower-truncation projection on the same abelian-sheaf derived category. -/
abbrev smallEtaleDerivedSectionsVerticalTruncation (n : ℤ) :
    Γ.rightDerivedFunctorPlus ⟶ Γ.rightDerivedFunctorPlusTruncGE n :=
  Γ.rightDerivedFunctorPlusVerticalTruncation n

/-- The small étale derived-sections truncation maps commute with every input map. -/
@[reassoc]
theorem smallEtaleDerivedSectionsVerticalTruncation_naturality (n : ℤ)
    {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) :
    Γ.rightDerivedFunctorPlus.map f ≫
        (smallEtaleDerivedSectionsVerticalTruncation.{u, w} X n).app L =
      (smallEtaleDerivedSectionsVerticalTruncation.{u, w} X n).app K ≫
        Γ.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := Sh)).truncGE n).map f) :=
  Γ.rightDerivedFunctorPlusVerticalTruncation_naturality n f

/-- Apply cohomology in degree `q` to the actual small étale lower-truncation map. -/
abbrev smallEtaleDerivedSectionsVerticalTruncationHomology (n q : ℤ) :
    Γ.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab q ⟶
      Γ.rightDerivedFunctorPlusTruncGE n ⋙ DerivedCategory.Plus.homologyFunctor Ab q :=
  Γ.rightDerivedFunctorPlusVerticalTruncationHomology n q

/-- Derived global sections retain the lower cohomological bound of the input complex. -/
theorem smallEtaleDerivedSectionsPlus_isGE (K : DerivedCategory.Plus Sh) (n : ℤ) [K.IsGE n] :
    (Γ.rightDerivedFunctorPlus.obj K).IsGE n :=
  Γ.rightDerivedFunctorPlus_obj_isGE K n

/-- A single abelian sheaf in degree `n` has degree-`n` derived-section cohomology
naturally identified with degree-zero derived-section cohomology of the sheaf in degree zero. -/
abbrev smallEtaleSingleDerivedHomologyIsoZero (n : ℤ) :
    Γ.rightDerivedFunctorPlusSingleHomology n ≅ Γ.rightDerivedFunctorPlusSingleHomology 0 :=
  Γ.rightDerivedFunctorPlusSingleHomologyIsoZero n

/-- The actual inverse-ready degree-`n` comparison from the single cohomology sheaf
to the good lower truncation of the same derived sheaf complex. -/
abbrev smallEtaleSingleToTruncGEHomologyIso (n : ℤ) (K : DerivedCategory.Plus Sh) :
    (Γ.rightDerivedFunctorPlusSingleHomology n).obj
        ((DerivedCategory.Plus.homologyFunctor Sh n).obj K) ≅
      (DerivedCategory.Plus.homologyFunctor Ab n).obj
        (Γ.rightDerivedFunctorPlus.obj
          (((DerivedCategory.Plus.TStructure.t (C := Sh)).truncGE n).obj K)) :=
  Γ.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K

/-- Apply the actual lower-truncation map and then the inverse of the actual single-sheaf
comparison. The ordinary degree-zero global-sections identification is a subsequent map. -/
abbrev smallEtaleDerivedSectionsVerticalEdgeToSingle (n : ℤ) (K : DerivedCategory.Plus Sh) :
    (DerivedCategory.Plus.homologyFunctor Ab n).obj (Γ.rightDerivedFunctorPlus.obj K) ⟶
      (Γ.rightDerivedFunctorPlusSingleHomology n).obj
        ((DerivedCategory.Plus.homologyFunctor Sh n).obj K) :=
  Γ.rightDerivedFunctorPlusVerticalEdgeToSingle n K

/-- The actual inverse comparison cancels back to the cohomology of the original
small étale truncation projection. -/
@[reassoc]
theorem smallEtaleDerivedSectionsVerticalEdgeToSingle_comp (n : ℤ) (K : DerivedCategory.Plus Sh) :
    smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X n K ≫
        (smallEtaleSingleToTruncGEHomologyIso.{u, w} X n K).hom =
      (DerivedCategory.Plus.homologyFunctor Ab n).map
        ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X n).app K) :=
  Γ.rightDerivedFunctorPlusVerticalEdgeToSingle_comp n K

/-- The actual inverse-comparison construction is natural in the derived sheaf complex. -/
@[reassoc]
theorem smallEtaleDerivedSectionsVerticalEdgeToSingle_naturality
    (n : ℤ) {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor Ab n).map (Γ.rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X n L =
      smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X n K ≫
        (Γ.rightDerivedFunctorPlusSingleHomology n).map
          ((DerivedCategory.Plus.homologyFunctor Sh n).map f) :=
  Γ.rightDerivedFunctorPlusVerticalEdgeToSingle_naturality n f

/-- The degree-`n` derived sections of a single abelian sheaf in degree `n` are its
ordinary global sections, through the actual degree-zero right-derived identification. -/
abbrev smallEtaleSingleDerivedHomologyIso (n : ℤ) :
    Γ.rightDerivedFunctorPlusSingleHomology n ≅ Γ :=
  Γ.rightDerivedFunctorPlusSingleHomologyIsoSelf n

/-- The actual vertical truncation construction
`H^n(R⁺Γ(K)) ⟶ Γ(H^n(K))` on bounded-below abelian small étale sheaf complexes. -/
abbrev smallEtaleDerivedSectionsVerticalEdge (n : ℤ) (K : DerivedCategory.Plus Sh) :
    (DerivedCategory.Plus.homologyFunctor Ab n).obj (Γ.rightDerivedFunctorPlus.obj K) ⟶
      Γ.obj ((DerivedCategory.Plus.homologyFunctor Sh n).obj K) :=
  Γ.rightDerivedFunctorPlusVerticalEdge n K

/-- The actual map is the lower-truncation projection, the inverse of the earned
single-to-truncation cohomology comparison, and the ordinary global-sections comparison. -/
theorem smallEtaleDerivedSectionsVerticalEdge_eq (n : ℤ) (K : DerivedCategory.Plus Sh) :
    smallEtaleDerivedSectionsVerticalEdge.{u, w} X n K =
      (DerivedCategory.Plus.homologyFunctor Ab n).map
          ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X n).app K) ≫
        (smallEtaleSingleToTruncGEHomologyIso.{u, w} X n K).inv ≫
          (smallEtaleSingleDerivedHomologyIso.{u, w} X n).hom.app
            ((DerivedCategory.Plus.homologyFunctor Sh n).obj K) :=
  Γ.rightDerivedFunctorPlusVerticalEdge_eq n K

/-- Naturality of the actual map to the global sections of the cohomology sheaf. -/
@[reassoc]
theorem smallEtaleDerivedSectionsVerticalEdge_naturality
    (n : ℤ) {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor Ab n).map (Γ.rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsVerticalEdge.{u, w} X n L =
      smallEtaleDerivedSectionsVerticalEdge.{u, w} X n K ≫
        Γ.map ((DerivedCategory.Plus.homologyFunctor Sh n).map f) :=
  Γ.rightDerivedFunctorPlusVerticalEdge_naturality n f

end AlgebraicGeometry.Scheme.DerivedSections
