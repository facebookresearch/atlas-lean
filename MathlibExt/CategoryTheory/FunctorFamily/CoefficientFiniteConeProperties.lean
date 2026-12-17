/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureRetractSourceReindexing

/-!
# Morphism properties on preserved finite cones and cocones

Let \(F,G:C\to D\) be functors and \(\alpha:F\Rightarrow G\) a natural
coefficient transformation. If both functors preserve a source limit and a
morphism property \(P\) is stable under limits of its shape, the component at
the source limit has \(P\) whenever every diagram component has \(P\).
The dual statement applies to preserved colimits.

For finite discrete shapes these give the product and coproduct cases. An
actual source retract then transfers the property to its coefficient component
when \(P\) is stable under arrow retracts. All original coefficient maps and
naturality squares are retained.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD

namespace CategoryTheory.NatTrans

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {F G : C ⥤ D}

/-- **A property at a preserved limit.** Let \(C,D,J\) be categories,
\(F,G:C\to D\) functors, and \(\alpha:F\Rightarrow G\) natural. Suppose
a cone \(c\) over \(B:J\to C\) is limiting, both functors preserve that limit,
and \(P\) is stable under \(J\)-shaped limits. If every \(\alpha_{B(j)}\) has
\(P\), the actual component \(\alpha_{c.\mathrm{pt}}\) has \(P\).

Source: derived here. -/
theorem property_app_of_isLimit (P : MorphismProperty D)
    [P.IsStableUnderLimitsOfShape J] (α : F ⟶ G) (B : J ⥤ C)
    (c : Cone B) (hc : IsLimit c)
    [PreservesLimit B F] [PreservesLimit B G]
    (hα : ∀ j : J, P (α.app (B.obj j))) : P (α.app c.pt) := by
  have hcomponents : P.functorCategory J (Functor.whiskerLeft B α) := by
    intro j
    exact hα j
  exact MorphismProperty.IsStableUnderLimitsOfShape.condition
    (W := P) (J := J) (B ⋙ F) (B ⋙ G) (F.mapCone c) (G.mapCone c)
    (isLimitOfPreserves F hc) (isLimitOfPreserves G hc)
    (Functor.whiskerLeft B α) hcomponents (α.app c.pt)
    (fun j => (α.naturality (c.π.app j)).symm)

/-- **A property at a preserved colimit.** Let \(C,D,J\) be categories,
\(F,G:C\to D\) functors, and \(\alpha:F\Rightarrow G\) natural. Suppose
a cocone \(c\) over \(B:J\to C\) is colimiting, both functors preserve it,
and \(P\) is stable under \(J\)-shaped colimits. If all \(\alpha_{B(j)}\) have
\(P\), then \(\alpha_{c.\mathrm{pt}}\) has \(P\), using the actual cocone maps.

Source: derived here. -/
theorem property_app_of_isColimit (P : MorphismProperty D)
    [P.IsStableUnderColimitsOfShape J] (α : F ⟶ G) (B : J ⥤ C)
    (c : Cocone B) (hc : IsColimit c)
    [PreservesColimit B F] [PreservesColimit B G]
    (hα : ∀ j : J, P (α.app (B.obj j))) : P (α.app c.pt) := by
  have hcomponents : P.functorCategory J (Functor.whiskerLeft B α) := by
    intro j
    exact hα j
  exact MorphismProperty.IsStableUnderColimitsOfShape.condition
    (W := P) (J := J) (B ⋙ F) (B ⋙ G) (F.mapCocone c) (G.mapCocone c)
    (isColimitOfPreserves F hc) (isColimitOfPreserves G hc)
    (Functor.whiskerLeft B α) hcomponents (α.app c.pt)
    (fun j => α.naturality (c.ι.app j))

/-- **An actual retract of a preserved limit inherits the property.** For
functors \(F,G:C\to D\), a natural coefficient transformation \(\alpha\),
and a preserved limiting cone \(c\) over \(B:J\to C\), let \(X\) be an actual
retract of \(c.\mathrm{pt}\). If \(P\) is stable under \(J\)-limits and arrow
retracts and every diagram component has \(P\), the actual \(\alpha_X\) has \(P\).

Source: derived here. -/
theorem property_app_of_retract_isLimit (P : MorphismProperty D)
    [P.IsStableUnderLimitsOfShape J] [P.IsStableUnderRetracts]
    (α : F ⟶ G) (B : J ⥤ C) (c : Cone B) (hc : IsLimit c)
    [PreservesLimit B F] [PreservesLimit B G] {X : C}
    (h : Retract X c.pt) (hα : ∀ j : J, P (α.app (B.obj j))) : P (α.app X) :=
  P.of_retract (α.retractArrowApp h) (property_app_of_isLimit P α B c hc hα)

/-- **An actual retract of a preserved colimit inherits the property.** For
functors \(F,G:C\to D\), a natural coefficient transformation \(\alpha\),
and a preserved colimiting cocone \(c\) over \(B:J\to C\), let \(X\) be an actual
retract of \(c.\mathrm{pt}\). Stability of \(P\) under \(J\)-colimits and arrow
retracts transfers all diagram component properties to the actual \(\alpha_X\).

Source: derived here. -/
theorem property_app_of_retract_isColimit (P : MorphismProperty D)
    [P.IsStableUnderColimitsOfShape J] [P.IsStableUnderRetracts]
    (α : F ⟶ G) (B : J ⥤ C) (c : Cocone B) (hc : IsColimit c)
    [PreservesColimit B F] [PreservesColimit B G] {X : C}
    (h : Retract X c.pt) (hα : ∀ j : J, P (α.app (B.obj j))) : P (α.app X) :=
  P.of_retract (α.retractArrowApp h) (property_app_of_isColimit P α B c hc hα)

end CategoryTheory.NatTrans
