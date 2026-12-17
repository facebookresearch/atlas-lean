/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.Matching
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Relative matching maps of simplicial morphisms

For `f : X ⟶ Y`, the relative matching object in degree `n` is
`Y[n] ×_(MₙY) MₙX`; the canonical map from `X[n]` is the relative matching map.

This file exposes only the primitive pullback construction and its two characteristic equations.
Functoriality, Reedy morphism classes, and model structures belong to later layers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]
variable {X Y : SimplicialObject C} (f : X ⟶ Y) (n : ℕ)

section Objectwise

variable [HasLimit (matchingDiagram X n)] [HasLimit (matchingDiagram Y n)]

variable [HasPullback (limit.lift (matchingDiagram Y n) (matchingCone Y n))
  (limMap ((matchingDiagramFunctor n).map f))]

/-- **Relative matching object with two diagram limits.** Let $f : X \to Y$ be a morphism of
simplicial objects in a category, and let $n \ge 0$.
Suppose the diagrams of restrictions to the proper nonempty faces of the $n$-simplex have limits
$M_n X$ and $M_n Y$ for $X$ and $Y$, respectively. The two maps into $M_n Y$ are the canonical
matching map $Y_n \to M_n Y$ and the map $M_n X \to M_n Y$ induced on limits by $f$.
If their pullback exists, the relative matching object is $Y_n \times_{M_n Y} M_n X$. -/
noncomputable abbrev relativeMatchingObjectOfHasLimits : C :=
  pullback (limit.lift (matchingDiagram Y n) (matchingCone Y n))
    (limMap ((matchingDiagramFunctor n).map f))

set_option backward.isDefEq.respectTransparency false in
/-- **Relative matching map with two diagram limits.** Let $f : X \to Y$ be a morphism of
simplicial objects in a category, and let $n \ge 0$.
Suppose the diagrams of restrictions to the proper nonempty faces of the $n$-simplex have limits
$M_n X$ and $M_n Y$ for $X$ and $Y$, respectively. Suppose also that the canonical matching map
$Y_n \to M_n Y$ and the map $M_n X \to M_n Y$ induced by $f$ have a pullback. The relative matching
map $X_n \to Y_n \times_{M_n Y} M_n X$ is induced by the degree-$n$ component $f_n : X_n \to Y_n$
and the matching map $X_n \to M_n X$ given by restriction to the proper nonempty faces. -/
noncomputable def relativeMatchingMapOfHasLimits :
    X.obj (op ⦋n⦌) ⟶ relativeMatchingObjectOfHasLimits f n :=
  pullback.lift (f.app (op ⦋n⦌)) (limit.lift (matchingDiagram X n) (matchingCone X n)) (by
    apply limit.hom_ext
    intro a
    simp only [Category.assoc, limit.lift_π, limit.lift_π_assoc, limMap_π,
      matchingDiagramFunctor_map_app]
    exact (f.naturality a.obj.hom).symm)

/-- **Relative matching projection to the target degree.** Let $f : X \to Y$ be a morphism of
simplicial objects in a category, and let $n \ge 0$.
Suppose the diagrams of restrictions to the proper nonempty faces of the $n$-simplex have limits
$M_n X$ and $M_n Y$ for $X$ and $Y$, respectively. Suppose the canonical matching map
$Y_n \to M_n Y$ and the map $M_n X \to M_n Y$ induced by $f$ have a pullback
$Y_n \times_{M_n Y} M_n X$. Let $r : X_n \to Y_n \times_{M_n Y} M_n X$ be the relative matching
map induced by the degree-$n$ component $f_n : X_n \to Y_n$ and the canonical matching map
$X_n \to M_n X$. If $\pi_Y$ is the projection of the pullback to $Y_n$, then $\pi_Y \circ r = f_n$. -/
@[reassoc (attr := simp)]
theorem relativeMatchingMapOfHasLimits_fst :
    relativeMatchingMapOfHasLimits f n ≫
        pullback.fst (limit.lift (matchingDiagram Y n) (matchingCone Y n))
          (limMap ((matchingDiagramFunctor n).map f)) =
      f.app (op ⦋n⦌) := by
  apply pullback.lift_fst

/-- **Relative matching projection to the source matching limit.** Let $f : X \to Y$ be a morphism
of simplicial objects in a category, and let $n \ge 0$.
Suppose the diagrams of restrictions to the proper nonempty faces of the $n$-simplex have limits
$M_n X$ and $M_n Y$ for $X$ and $Y$, respectively. Suppose the canonical matching map
$Y_n \to M_n Y$ and the map $M_n X \to M_n Y$ induced by $f$ have a pullback
$Y_n \times_{M_n Y} M_n X$. Write $\mu_X : X_n \to M_n X$ for the canonical matching map. Let
$r : X_n \to Y_n \times_{M_n Y} M_n X$ be the relative matching map induced by the degree-$n$
component $f_n : X_n \to Y_n$ and $\mu_X$. If $\pi_M$ is the projection of the pullback to $M_n X$,
then $\pi_M \circ r = \mu_X$. -/
@[reassoc (attr := simp)]
theorem relativeMatchingMapOfHasLimits_snd :
    relativeMatchingMapOfHasLimits f n ≫
        pullback.snd (limit.lift (matchingDiagram Y n) (matchingCone Y n))
          (limMap ((matchingDiagramFunctor n).map f)) =
      limit.lift (matchingDiagram X n) (matchingCone X n) := by
  apply pullback.lift_snd

end Objectwise

variable [HasLimitsOfShape (matchingIndex n) C]
variable [HasPullback (matchingMap Y n) ((matchingObjectFunctor n).map f)]

/-- The pullback `Y[n] ×_(MₙY) MₙX` underlying the relative matching map. -/
noncomputable abbrev relativeMatchingObject : C :=
  pullback (matchingMap Y n) ((matchingObjectFunctor n).map f)

/-- The relative matching map `X[n] ⟶ Y[n] ×_(MₙY) MₙX`. -/
noncomputable def relativeMatchingMap :
    X.obj (op ⦋n⦌) ⟶ relativeMatchingObject f n := by
  letI : HasPullback (limit.lift (matchingDiagram Y n) (matchingCone Y n))
      (limMap ((matchingDiagramFunctor n).map f)) :=
    ‹HasPullback (matchingMap Y n) ((matchingObjectFunctor n).map f)›
  exact relativeMatchingMapOfHasLimits f n

/-- The first projection of the relative matching map is the component of `f`. -/
@[reassoc (attr := simp)]
theorem relativeMatchingMap_fst :
    relativeMatchingMap f n ≫
        pullback.fst (matchingMap Y n) ((matchingObjectFunctor n).map f) =
      f.app (op ⦋n⦌) :=
  pullback.lift_fst (f.app (op ⦋n⦌)) (matchingMap X n) (matchingMap_naturality n f)

/-- The second projection of the relative matching map is the matching map of `X`. -/
@[reassoc (attr := simp)]
theorem relativeMatchingMap_snd :
    relativeMatchingMap f n ≫
        pullback.snd (matchingMap Y n) ((matchingObjectFunctor n).map f) =
      matchingMap X n :=
  pullback.lift_snd (f.app (op ⦋n⦌)) (matchingMap X n) (matchingMap_naturality n f)

end CategoryTheory.SimplicialObject
