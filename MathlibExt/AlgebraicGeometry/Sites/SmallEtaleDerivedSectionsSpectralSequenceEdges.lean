/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.Edges
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsHorizontalTruncation

/-!
# The small étale truncation maps and their native spectral-sequence edges

For connective bounded-below complexes of abelian sheaves on the small étale site,
both canonical truncation morphisms are the axes of the same native right-derived
truncation spectral sequence. The vertical axis uses the actual derived-unit
normalization in outer degree zero. All maps are natural for the native page map.
-/

@[expose] public noncomputable section

universe u w vR vAb

open CategoryTheory

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})
local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- The actual connective total identification for derived small étale sections. -/
abbrev smallEtaleDerivedSectionsConnectiveTotalIso
    (K : DerivedCategory.Plus Sh) [K.IsGE 0] (n : ℤ) :=
  Γ.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n

/-- The vertical axis of the same small étale sequence, explicitly normalized by
the actual derived unit in outer degree zero. -/
abbrev smallEtaleDerivedSectionsVerticalAxisIso
    (K : DerivedCategory.Plus Sh) [K.IsGE 0] (n : ℕ) :=
  Γ.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso K n

/-- The actual horizontal truncation morphism is the native sequence's horizontal edge. -/
theorem smallEtaleDerivedSectionsHorizontalEdge_eq_spectralSequenceEdge
    (n : ℕ) (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    smallEtaleDerivedSectionsHorizontalEdge.{u, w} X n K =
      (Γ.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).inv ≫
        (Γ.rightDerivedFunctorPlusSpectralObject K).fiveTermHorizontalEdge n ≫
          (smallEtaleDerivedSectionsConnectiveTotalIso.{u, w} X K n).hom :=
  Γ.rightDerivedFunctorPlusHorizontalEdge_eq_spectralSequenceEdge n K

/-- The actual vertical truncation morphism is the same native sequence's vertical edge,
under its explicitly unit-normalized axis identification. -/
theorem smallEtaleDerivedSectionsVerticalEdge_eq_spectralSequenceEdge
    (n : ℕ) (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    smallEtaleDerivedSectionsVerticalEdge.{u, w} X n K =
      (smallEtaleDerivedSectionsConnectiveTotalIso.{u, w} X K n).inv ≫
        (Γ.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalEdge n ≫
          (smallEtaleDerivedSectionsVerticalAxisIso.{u, w} X K n).hom :=
  Γ.rightDerivedFunctorPlusVerticalEdge_eq_spectralSequenceEdge n K

/-- The actual horizontal edge square for the native small étale page map. -/
@[reassoc]
theorem smallEtaleDerivedSectionsSpectralSequenceHorizontalEdge_naturality
    (n : ℕ) {K L : DerivedCategory.Plus Sh} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (Γ.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f ((n : ℤ), 0) ≫
        (Γ.rightDerivedFunctorPlusSpectralObject L).fiveTermHorizontalEdge n ≫
          (smallEtaleDerivedSectionsConnectiveTotalIso.{u, w} X L n).hom =
      (Γ.rightDerivedFunctorPlusSpectralObject K).fiveTermHorizontalEdge n ≫
        (smallEtaleDerivedSectionsConnectiveTotalIso.{u, w} X K n).hom ≫
          (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).map (Γ.rightDerivedFunctorPlus.map f) :=
  Γ.rightDerivedFunctorPlusSpectralSequenceHorizontalEdge_naturality n f

/-- The actual vertical edge square for the same native small étale page map. -/
@[reassoc]
theorem smallEtaleDerivedSectionsSpectralSequenceVerticalEdge_naturality
    (n : ℕ) {K L : DerivedCategory.Plus Sh} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).map (Γ.rightDerivedFunctorPlus.map f) ≫
        (smallEtaleDerivedSectionsConnectiveTotalIso.{u, w} X L n).inv ≫
          (Γ.rightDerivedFunctorPlusSpectralObject L).cohomologicalVerticalEdge n =
      (smallEtaleDerivedSectionsConnectiveTotalIso.{u, w} X K n).inv ≫
        (Γ.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalEdge n ≫
          (Γ.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (0, (n : ℤ)) :=
  Γ.rightDerivedFunctorPlusSpectralSequenceVerticalEdge_naturality n f

end AlgebraicGeometry.Scheme.DerivedSections
