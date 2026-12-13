/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ConnectingDiagramsColimits
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactVanishing
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Canonical ordinary derived colimit comparison and connecting maps

The native colimit comparison for R^nF is natural in diagrams and additive
coefficients, and retains the original degree-zero unit equation. It is an
actual morphism for general F; no preservation of colimits by R^nF is assumed.

For an exact source-colimit shape, the existing native short exact colimit
cocone gives the original connecting square for this same comparison. In
degree zero, left exactness and preservation of the specified colimits by F
earn an isomorphism through the native R^0F reader. For an exact F, positive
degrees are zero, so preservation of those colimits is earned directly.
This proves the full comparison Iso when F is exact and preserves the shape.
No injective-image or right-derived functor on the diagram category is used.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [HasColimitsOfShape J C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasColimitsOfShape J D]

/-- The canonical R^nF colimit comparison is a natural transformation of
actual diagram functors, with native colimit.post as each component. -/
def rightDerivedColimitComparison (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (whiskeringRight J C D).obj (F.rightDerived n) ⋙ colim ⟶
      colim ⋙ F.rightDerived n where
  app X := colimit.post X (F.rightDerived n)
  naturality {X Y} σ := (colimit.map_post σ (F.rightDerived n)).symm

/-- Each original injection is mapped by the same ordinary derived functor. -/
@[reassoc]
theorem rightDerivedColimitComparison_ι (F : C ⥤ D) [F.Additive] (n : ℕ)
    (X : J ⥤ C) (j : J) :
    colimit.ι (X ⋙ F.rightDerived n) j ≫ (rightDerivedColimitComparison F n).app X =
      (F.rightDerived n).map (colimit.ι X j) :=
  colimit.ι_post X (F.rightDerived n) j

private theorem colimitPost_target_naturality (T U : C ⥤ D) (τ : T ⟶ U)
    (X : J ⥤ C) :
    colim.map (whiskerLeft X τ) ≫ colimit.post X U =
      colimit.post X T ≫ τ.app (colimit X) := by
  apply colimit.hom_ext
  intro j
  rw [← Category.assoc, colimit.ι_map, Category.assoc, colimit.ι_post,
    ← Category.assoc, colimit.ι_post]
  exact (τ.naturality (colimit.ι X j)).symm

/-- The comparison retains the original derived coefficient transformation
at every diagram, without requiring it to be invertible. -/
@[reassoc]
theorem rightDerivedColimitComparison_coefficient_naturality
    (F F' : C ⥤ D) [F.Additive] [F'.Additive] (α : F ⟶ F') (n : ℕ) :
    whiskerRight ((whiskeringRight J C D).map (NatTrans.rightDerived α n)) colim ≫
        rightDerivedColimitComparison F' n =
      rightDerivedColimitComparison F n ≫
        whiskerLeft colim (NatTrans.rightDerived α n) := by
  apply NatTrans.ext
  funext X
  exact colimitPost_target_naturality (F.rightDerived n) (F'.rightDerived n)
    (NatTrans.rightDerived α n) X

/-- The original unit commutes with the native comparison in degree zero. -/
@[reassoc]
theorem rightDerivedColimitComparison_original_unit (F : C ⥤ D) [F.Additive]
    (X : J ⥤ C) :
    colim.map (whiskerLeft X F.toRightDerivedZero) ≫
        (rightDerivedColimitComparison F 0).app X =
      colimit.post X F ≫ F.toRightDerivedZero.app (colimit X) :=
  colimitPost_target_naturality F (F.rightDerived 0) F.toRightDerivedZero X

section Connecting

variable [HasExactColimitsOfShape J C]

/-- The source endpoint of the original connecting comparison is exactly
the native R^qF colimit comparison on the original third-component diagram. -/
theorem rightDerivedConnectingColimitToInput_left (F : C ⥤ D) [F.Additive] (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    (F.rightDerivedConnectingColimitToInput q S).left =
      (rightDerivedColimitComparison F q).app
        (S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃) := rfl

/-- The target endpoint retains the same first-component diagram and q+1. -/
theorem rightDerivedConnectingColimitToInput_right (F : C ⥤ D) [F.Additive] (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    (F.rightDerivedConnectingColimitToInput q S).right =
      (rightDerivedColimitComparison F (q + 1)).app
        (S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁) := rfl

/-- The native connecting morphism of the actual short exact input colimit
commutes with the same canonical comparison, even when it is not an Iso. -/
@[reassoc]
theorem rightDerivedColimitComparison_connecting (F : C ⥤ D) [F.Additive] (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    (rightDerivedColimitComparison F q).app
        (S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃) ≫
        (Functor.rightDerivedConnecting F q).app
          (ShortComplex.ShortExactSequences.colimitSequence S) =
      colim.map (whiskerLeft S (Functor.rightDerivedConnecting F q)) ≫
        (rightDerivedColimitComparison F (q + 1)).app
          (S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁) := by
  rw [← rightDerivedConnectingColimitToInput_left, ← rightDerivedConnectingColimitToInput_right]
  exact Arrow.w (F.rightDerivedConnectingColimitToInput q S)

end Connecting

section ExactFunctor

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- In degree zero, the actual left-exact reader transfers preservation of
the specified colimits by F to its original zeroth-derived comparison. -/
theorem rightDerivedColimitComparison_zero_isIso [PreservesFiniteLimits F]
    [PreservesColimitsOfShape J F] (X : J ⥤ C) :
    IsIso ((rightDerivedColimitComparison F 0).app X) := by
  letI : PreservesColimitsOfShape J (F.rightDerived 0) :=
    preservesColimitsOfShape_of_natIso F.rightDerivedZeroIsoSelf.symm
  change IsIso (colimit.post X (F.rightDerived 0))
  infer_instance

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Positive ordinary derived degrees of an exact F yield actual zero
colimit source and target, so their canonical comparison is invertible. -/
theorem rightDerivedColimitComparison_pos_isIso (n : ℕ) (hn : 0 < n)
    (X : J ⥤ C) : IsIso ((rightDerivedColimitComparison F n).app X) := by
  have hs : IsZero (colimit (X ⋙ F.rightDerived n)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply colimit.hom_ext
    intro j
    exact (F.rightDerived_vanishesAbove_zero_of_exact n hn (X.obj j)).eq_of_src _ _
  have ht : IsZero ((F.rightDerived n).obj (colimit X)) :=
    F.rightDerived_vanishesAbove_zero_of_exact n hn (colimit X)
  exact hs.isIso ht ((rightDerivedColimitComparison F n).app X)

/-- An exact F preserving J-colimits has the original canonical comparison
invertible in every degree, through the reader and earned positive vanishing. -/
theorem rightDerivedColimitComparison_isIso [PreservesColimitsOfShape J F]
    (n : ℕ) (X : J ⥤ C) : IsIso ((rightDerivedColimitComparison F n).app X) := by
  cases n with
  | zero => exact rightDerivedColimitComparison_zero_isIso F X
  | succ n => exact rightDerivedColimitComparison_pos_isIso F (n + 1) (by omega) X

/-- Preservation of J-colimits by each R^nF is earned from the comparison
under exactness of F; it is not supplied as an output-preservation assumption. -/
theorem preservesColimitsOfShape_rightDerived_of_exact [PreservesColimitsOfShape J F]
    (n : ℕ) : PreservesColimitsOfShape J (F.rightDerived n) where
  preservesColimit {X} := by
    letI : IsIso (colimit.post X (F.rightDerived n)) :=
      rightDerivedColimitComparison_isIso F n X
    exact preservesColimit_of_isIso_post (G := F.rightDerived n) (F := X)

/-- For an exact J-colimit-preserving F, the actual connecting comparison
becomes an Iso by its two proved canonical endpoint comparisons. -/
theorem rightDerivedConnectingColimitToInput_isIso [HasExactColimitsOfShape J C]
    [PreservesColimitsOfShape J F] (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    IsIso (F.rightDerivedConnectingColimitToInput q S) := by
  letI : IsIso (F.rightDerivedConnectingColimitToInput q S).left := by
    rw [rightDerivedConnectingColimitToInput_left]
    exact rightDerivedColimitComparison_isIso F q _
  letI : IsIso (F.rightDerivedConnectingColimitToInput q S).right := by
    rw [rightDerivedConnectingColimitToInput_right]
    exact rightDerivedColimitComparison_isIso F (q + 1) _
  exact Arrow.isIso_of_isIso_left_of_isIso_right (F.rightDerivedConnectingColimitToInput q S)

end ExactFunctor

end CategoryTheory.Functor
