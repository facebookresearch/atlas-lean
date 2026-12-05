/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentFiberLimits

/-!
# Pullbacks and equalizers of pointed tangent fibers

A pullback square or equalizer fork of generalized points that is limiting on both components
induces a pullback square or equalizer fork on its chosen tangent fibers. The input squares
may change both parameter and target, and only the displayed fibers require pullbacks.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.PointedTangent

open Category Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : C} [Closed D] (zero : 𝟙_ C ⟶ D)

section Pullback

variable {P X Y Z : Arrow C} {f : X ⟶ Z} {g : Y ⟶ Z} {a : P ⟶ X} {b : P ⟶ Y}
  [HasPullback ((projection zero).app P.right) P.hom]
  [HasPullback ((projection zero).app X.right) X.hom]
  [HasPullback ((projection zero).app Y.right) Y.hom]
  [HasPullback ((projection zero).app Z.right) Z.hom]

/-- A commutative square of generalized points which is a pullback on both parameters and
ambient objects is a pullback on tangent fibers. With a chosen pullback of the two induced
fiber maps, `IsPullback.isoPullback` gives the comparison, with both projection laws. -/
theorem fiberIsPullback (h : a ≫ f = b ≫ g)
    (hs : IsPullback a.left b.left f.left g.left)
    (hm : IsPullback a.right b.right f.right g.right) :
    IsPullback (fiberSquareMap zero a) (fiberSquareMap zero b)
      (fiberSquareMap zero f) (fiberSquareMap zero g) := by
  let stage (j : WalkingCospan) : HasPullback ((projection zero).app ((cospan f g).obj j).right)
      ((cospan f g).obj j).hom := by
    rcases j with (_ | ⟨⟨⟩⟩) <;> assumption
  let c := PullbackCone.mk a b h
  have vertex : HasPullback ((projection zero).app c.pt.right) c.pt.hom :=
    ‹HasPullback ((projection zero).app P.right) P.hom›
  have hcl : IsLimit (Arrow.leftFunc.mapCone c) :=
    (isLimitMapConePullbackConeEquiv Arrow.leftFunc h).symm hs.isLimit
  have hcr : IsLimit (Arrow.rightFunc.mapCone c) :=
    (isLimitMapConePullbackConeEquiv Arrow.rightFunc h).symm hm.isLimit
  exact IsPullback.of_isLimit_cone (fiberLimitConeIsLimit zero (cospan f g) c hcl hcr)

end Pullback

section Equalizer

variable {P X Y : Arrow C} {f g : X ⟶ Y} {a : P ⟶ X}
  [HasPullback ((projection zero).app P.right) P.hom]
  [HasPullback ((projection zero).app X.right) X.hom]
  [HasPullback ((projection zero).app Y.right) Y.hom]

/-- Taking tangent fibers sends a commutative fork of generalized points to a fork whose
leg is the square map of the original fork leg. -/
abbrev fiberEqualizerFork (h : a ≫ f = a ≫ g) :
    Fork (fiberSquareMap zero f) (fiberSquareMap zero g) :=
  Fork.ofι (fiberSquareMap zero a) (by
    have hl : a.left ≫ f.left = a.left ≫ g.left := congrArg CommaMorphism.left h
    have hr : a.right ≫ f.right = a.right ≫ g.right := congrArg CommaMorphism.right h
    simp only [fiberSquareMap, fiberMap_comp, hl, hr])

/-- A fork of generalized points which is limiting on both parameters and ambient objects
induces a limiting fork on tangent fibers. -/
def fiberEqualizerForkIsLimit (h : a ≫ f = a ≫ g)
    (hs : IsLimit (Fork.ofι a.left (congrArg CommaMorphism.left h)))
    (hm : IsLimit (Fork.ofι a.right (congrArg CommaMorphism.right h))) :
    IsLimit (fiberEqualizerFork zero h) := by
  letI (j : WalkingParallelPair) :
      HasPullback ((projection zero).app ((parallelPair f g).obj j).right)
        ((parallelPair f g).obj j).hom := by
    cases j <;> assumption
  let c := Fork.ofι a h
  have vertex : HasPullback ((projection zero).app c.pt.right) c.pt.hom :=
    ‹HasPullback ((projection zero).app P.right) P.hom›
  have hcl : IsLimit (Arrow.leftFunc.mapCone c) :=
    (isLimitMapConeForkEquiv Arrow.leftFunc h).symm hs
  have hcr : IsLimit (Arrow.rightFunc.mapCone c) :=
    (isLimitMapConeForkEquiv Arrow.rightFunc h).symm hm
  let F := fiberDiagram zero (parallelPair f g)
  let n := diagramIsoParallelPair F
  let hc := fiberLimitConeIsLimit zero (parallelPair f g) c hcl hcr
  refine IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv n _).2 hc) ?_
  exact Fork.ext (Iso.refl _) (by
    change 𝟙 _ ≫ fiberSquareMap zero a = fiberSquareMap zero a ≫ 𝟙 _
    simp)

/-- The comparison with the chosen equalizer of the two induced tangent-fiber maps. -/
def fiberEqualizerIso (h : a ≫ f = a ≫ g)
    (hs : IsLimit (Fork.ofι a.left (congrArg CommaMorphism.left h)))
    (hm : IsLimit (Fork.ofι a.right (congrArg CommaMorphism.right h)))
    [HasEqualizer (fiberSquareMap zero f) (fiberSquareMap zero g)] :
    fiber zero P.hom ≅ equalizer (fiberSquareMap zero f) (fiberSquareMap zero g) :=
  (fiberEqualizerForkIsLimit zero h hs hm).conePointUniqueUpToIso (limit.isLimit _)

/-- The forward comparison followed by the chosen equalizer leg is the original fiber map. -/
@[reassoc (attr := simp)]
theorem fiberEqualizerIso_hom_ι (h : a ≫ f = a ≫ g)
    (hs : IsLimit (Fork.ofι a.left (congrArg CommaMorphism.left h)))
    (hm : IsLimit (Fork.ofι a.right (congrArg CommaMorphism.right h)))
    [HasEqualizer (fiberSquareMap zero f) (fiberSquareMap zero g)] :
    (fiberEqualizerIso zero h hs hm).hom ≫ equalizer.ι _ _ = fiberSquareMap zero a :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- The inverse comparison followed by the fiber fork leg is the chosen equalizer leg. -/
@[reassoc (attr := simp)]
theorem fiberEqualizerIso_inv_ι (h : a ≫ f = a ≫ g)
    (hs : IsLimit (Fork.ofι a.left (congrArg CommaMorphism.left h)))
    (hm : IsLimit (Fork.ofι a.right (congrArg CommaMorphism.right h)))
    [HasEqualizer (fiberSquareMap zero f) (fiberSquareMap zero g)] :
    (fiberEqualizerIso zero h hs hm).inv ≫ fiberSquareMap zero a = equalizer.ι _ _ :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

end Equalizer

end CategoryTheory.PointedTangent
