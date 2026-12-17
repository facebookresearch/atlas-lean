/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackIdHomotopic

/-!
# Tests for the global NC pullback along the identity

Use the identity homotopy directly, symmetrically, and together with the composition homotopy to
show that pulling back along `f ≫ 𝟙 Y` is homotopic to pulling back along `f`.
-/

namespace MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackIdHomotopic

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackCompHomotopic
open WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

universe u

variable {k : Type u} [CommRing k]
variable {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q} {p : ℕ}
  {NC : NegativeCyclicDiagram D.functor (p : ℤ)}

example {X : Prestack k} (G : GlobalNCModel D p NC X) :
    Nonempty (Homotopy (ncPullback (𝟙 X) G G) (𝟙 (ncComplex G))) :=
  ncPullback_id_homotopic G

example {X : Prestack k} (G : GlobalNCModel D p NC X) :
    Nonempty (Homotopy (𝟙 (ncComplex G)) (ncPullback (𝟙 X) G G)) := by
  obtain ⟨H⟩ := ncPullback_id_homotopic G
  exact ⟨H.symm⟩

example {X Y : Prestack k} (f : X ⟶ Y) (GX : GlobalNCModel D p NC X)
    (GY : GlobalNCModel D p NC Y) :
    Nonempty (Homotopy (ncPullback (f ≫ 𝟙 Y) GY GX) (ncPullback f GY GX)) := by
  obtain ⟨H1⟩ := ncPullback_comp_homotopic f (𝟙 Y) GX GY GY
  obtain ⟨H2⟩ := ncPullback_id_homotopic GY
  have H3 := H2.compRight (ncPullback f GY GX)
  rw [Category.id_comp] at H3
  exact ⟨H1.trans H3⟩

end MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackIdHomotopic
