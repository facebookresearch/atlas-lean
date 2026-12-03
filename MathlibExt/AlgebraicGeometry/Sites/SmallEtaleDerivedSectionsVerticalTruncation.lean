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

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})


variable [HasDerivedCategory.{vR} (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )]
    [HasDerivedCategory.{vAb} (AddCommGrpCat.{max u w}) ]

local instance globalSectionsPreservesFiniteLimits : PreservesFiniteLimits (Sheaf.Γ
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) ) := by
  letI : PreservesLimitsOfSize.{0, 0} (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})) :=
    (constantSheafΓAdj X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightAdjoint_preservesLimits
  infer_instance

/-- Derived global sections of `K` map to derived global sections of `τ≥n K` through
the actual lower-truncation projection on the same abelian-sheaf derived category. -/
abbrev smallEtaleDerivedSectionsVerticalTruncation (n : ℤ) :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus ⟶ (Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlusTruncGE n :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
      ).rightDerivedFunctorPlusVerticalTruncation n

/-- The small étale derived-sections truncation maps commute with every input map. -/
@[reassoc]
theorem smallEtaleDerivedSectionsVerticalTruncation_naturality (n : ℤ)
    {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )} (f : K ⟶
        L) :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map f ≫
        (smallEtaleDerivedSectionsVerticalTruncation.{u, w} X n).app L =
      (smallEtaleDerivedSectionsVerticalTruncation.{u, w} X n).app K ≫
        (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := (Sheaf X.smallEtaleTopology
              (AddCommGrpCat.{max u w}) ))).truncGE n).map f) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
      ).rightDerivedFunctorPlusVerticalTruncation_naturality n f

/-- Apply cohomology in degree `q` to the actual small étale lower-truncation map. -/
abbrev smallEtaleDerivedSectionsVerticalTruncationHomology (n q : ℤ) :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) q ⟶
      (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlusTruncGE n ⋙
          DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) q :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
      ).rightDerivedFunctorPlusVerticalTruncationHomology n q

/-- Derived global sections retain the lower cohomological bound of the input complex. -/
theorem smallEtaleDerivedSectionsPlus_isGE (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology
    (AddCommGrpCat.{max u w}) )) (n : ℤ) [K.IsGE n] :
    ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus.obj K).IsGE
        n :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus_obj_isGE K n

/-- A single abelian sheaf in degree `n` has degree-`n` derived-section cohomology
naturally identified with degree-zero derived-section cohomology of the sheaf in degree zero. -/
abbrev smallEtaleSingleDerivedHomologyIsoZero (n : ℤ) :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
        ).rightDerivedFunctorPlusSingleHomology n ≅ (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlusSingleHomology 0 :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
      ).rightDerivedFunctorPlusSingleHomologyIsoZero n

/-- The actual inverse-ready degree-`n` comparison from the single cohomology sheaf
to the good lower truncation of the same derived sheaf complex. -/
abbrev smallEtaleSingleToTruncGEHomologyIso (n : ℤ) (K : DerivedCategory.Plus (Sheaf
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) )) :
    ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
        ).rightDerivedFunctorPlusSingleHomology n).obj
        ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
            (AddCommGrpCat.{max u w}) ) n).obj K) ≅
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) n).obj
        ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.obj
          (((DerivedCategory.Plus.TStructure.t (C := (Sheaf X.smallEtaleTopology
              (AddCommGrpCat.{max u w}) ))).truncGE n).obj K)) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
      ).rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K

/-- Apply the actual lower-truncation map and then the inverse of the actual single-sheaf
comparison. The ordinary degree-zero global-sections identification is a subsequent map. -/
abbrev smallEtaleDerivedSectionsVerticalEdgeToSingle (n : ℤ) (K : DerivedCategory.Plus (Sheaf
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) )) :
    (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) n).obj ((Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus.obj K) ⟶
      ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
          ).rightDerivedFunctorPlusSingleHomology n).obj
        ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
            (AddCommGrpCat.{max u w}) ) n).obj K) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
      ).rightDerivedFunctorPlusVerticalEdgeToSingle n K

/-- The actual inverse comparison cancels back to the cohomology of the original
small étale truncation projection. -/
@[reassoc]
theorem smallEtaleDerivedSectionsVerticalEdgeToSingle_comp (n : ℤ) (K : DerivedCategory.Plus
    (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )) :
    smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X n K ≫
        (smallEtaleSingleToTruncGEHomologyIso.{u, w} X n K).hom =
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) n).map
        ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X n).app K) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
      ).rightDerivedFunctorPlusVerticalEdgeToSingle_comp n K

/-- The actual inverse-comparison construction is natural in the derived sheaf complex. -/
@[reassoc]
theorem smallEtaleDerivedSectionsVerticalEdgeToSingle_naturality
    (n : ℤ) {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )}
        (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) n).map ((Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X n L =
      smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X n K ≫
        ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
            ).rightDerivedFunctorPlusSingleHomology n).map
          ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
              (AddCommGrpCat.{max u w}) ) n).map f) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
      ).rightDerivedFunctorPlusVerticalEdgeToSingle_naturality n f

/-- The degree-`n` derived sections of a single abelian sheaf in degree `n` are its
ordinary global sections, through the actual degree-zero right-derived identification. -/
abbrev smallEtaleSingleDerivedHomologyIso (n : ℤ) :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
        ).rightDerivedFunctorPlusSingleHomology n ≅ (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w}) ) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
      ).rightDerivedFunctorPlusSingleHomologyIsoSelf n

/-- The actual vertical truncation construction
`H^n(R⁺Γ(K)) ⟶ Γ(H^n(K))` on bounded-below abelian small étale sheaf complexes. -/
abbrev smallEtaleDerivedSectionsVerticalEdge (n : ℤ) (K : DerivedCategory.Plus (Sheaf
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) )) :
    (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) n).obj ((Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus.obj K) ⟶
      (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).obj
          ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
          (AddCommGrpCat.{max u w}) ) n).obj K) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdge n K

/-- The actual map is the lower-truncation projection, the inverse of the earned
single-to-truncation cohomology comparison, and the ordinary global-sections comparison. -/
theorem smallEtaleDerivedSectionsVerticalEdge_eq (n : ℤ) (K : DerivedCategory.Plus (Sheaf
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) )) :
    smallEtaleDerivedSectionsVerticalEdge.{u, w} X n K =
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) n).map
          ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X n).app K) ≫
        (smallEtaleSingleToTruncGEHomologyIso.{u, w} X n K).inv ≫
          (smallEtaleSingleDerivedHomologyIso.{u, w} X n).hom.app
            ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
                (AddCommGrpCat.{max u w}) ) n).obj K) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlusVerticalEdge_eq
      n K

/-- Naturality of the actual map to the global sections of the cohomology sheaf. -/
@[reassoc]
theorem smallEtaleDerivedSectionsVerticalEdge_naturality
    (n : ℤ) {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )}
        (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) n).map ((Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsVerticalEdge.{u, w} X n L =
      smallEtaleDerivedSectionsVerticalEdge.{u, w} X n K ≫
        (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).map
            ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
            (AddCommGrpCat.{max u w}) ) n).map f) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
      ).rightDerivedFunctorPlusVerticalEdge_naturality n f

end AlgebraicGeometry.Scheme.DerivedSections
