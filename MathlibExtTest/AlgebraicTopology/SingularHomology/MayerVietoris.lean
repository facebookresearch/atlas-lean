/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.MayerVietoris

/-! # Signs, the degree-zero endpoint, and naturality for singular Mayer–Vietoris -/

open AlgebraicTopology AlgebraicTopology.OrderedTwoSetCover CategoryTheory Limits

universe u

variable (G : AddCommGrpCat.{u})

-- The right projection of the intersection injection is minus the induced chain map.
example (U : OrderedTwoSetCover.{u}) :
    let F := (singularChainComplexFunctor.{u} AddCommGrpCat.{u}).obj G
    (singularMayerVietorisChainSequence G U).f ≫
        (biprod.snd : F.obj (leftFunctor.obj U) ⊞ F.obj (rightFunctor.obj U) ⟶ _) =
      -(F.map (interToRight.app U)) :=
  biprod.lift_snd _ _

-- Open sets need not be connected or nonempty.
example (X : TopCat.{u}) {A B : Set X} (ha : IsOpen A) (hb : IsOpen B)
    (hu : A ∪ B = Set.univ) :
    let H := (singularHomologyFunctor.{u} AddCommGrpCat.{u} 0).obj G
    Function.Surjective (biprod.desc (H.map (TopCat.subspaceIncl A))
      (H.map (TopCat.subspaceIncl B))) := by
  let U : OrderedTwoSetCover := ⟨X, A, B, by rw [ha.interior_eq, hb.interior_eq, hu]⟩
  exact (singularMayerVietoris_exact G U 0).2

-- Naturality includes the boundary from H₁ of the union to H₀ of the intersection.
example {U V : OrderedTwoSetCover.{u}} (f : U ⟶ V) :
    let H := fun n : ℕ => (singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj G
    (H 1).map f.f ≫ singularMayerVietorisBoundary G V 0 =
      singularMayerVietorisBoundary G U 0 ≫ (H 0).map (interFunctor.map f) :=
  (singularMayerVietorisBoundary_naturality G f 0).symm
