/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.FirstEvaluation
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Data.ZMod.Basic

/-! # First-cohomology evaluation with torsion coefficients and disconnected spaces -/

open AlgebraicTopology CategoryTheory Limits Opposite

private noncomputable abbrev cochains (X : TopCat.{0}) (G : AddCommGrpCat.{0}) :=
  ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
    ((HomologicalComplex.linearHomCochainComplexFunctor ℤ AddCommGrpCat G).obj
      (op (singularIntegralChainFunctor.obj X)))

-- The circle has exactly two first cohomology classes with coefficients in ℤ/2.
example : Nat.card ((cochains (TopCat.sphere 1) (AddCommGrpCat.of (ZMod 2))).homology 1) = 2 := by
  let G := AddCommGrpCat.of (ZMod 2)
  let e := singularFirstCohomologyEvaluationIso (TopCat.sphere 1) G
  let d := sphereHomologyDiagonalIso singularIntegralCoefficients 1 (by decide)
  let v := e.addCommGroupIsoToAddEquiv.toEquiv |>.trans (d.homCongr (Iso.refl G))
    |>.trans ConcreteCategory.homEquiv |>.trans (uliftZMultiplesHom G).symm
  exact (Nat.card_congr v).trans (by simp [G])

-- The two-point space has zero first cohomology, without any path-connectedness hypothesis.
example (G : AddCommGrpCat.{0}) : IsZero ((cochains (TopCat.of Bool) G).homology 1) := by
  let X := TopCat.of Bool
  have hz : IsZero (singularIntegralHomology 1 X) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ singularIntegralCoefficients
      (TopCat.of Bool) (by decide)
  apply IsZero.of_iso _ (singularFirstCohomologyEvaluationIso X G)
  rw [IsZero.iff_id_eq_zero]
  apply AddCommGrpCat.ext
  intro f
  exact hz.eq_zero_of_src f

-- Coefficient reduction after a pullback evaluates by applying that same reduction to the value.
example {X Y : TopCat.{0}} (f : X ⟶ Y) (a : (cochains Y (AddCommGrpCat.of ℤ)).homology 1) :
    let u : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 5) :=
      AddCommGrpCat.ofHom (Int.castAddHom (ZMod 5))
    let F := HomologicalComplex.linearHomCochainComplexBifunctor ℤ AddCommGrpCat
    let U := (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)
    let b := U.map ((F.obj _).map (singularIntegralChainFunctor.map f).op ≫
      (F.map u).app (op (singularIntegralChainFunctor.obj X)))
    ∀ z, ((singularFirstCohomologyEvaluationIso X _).hom (HomologicalComplex.homologyMap b 1 a)) z =
      u (((singularFirstCohomologyEvaluationIso Y _).hom a)
        ((singularIntegralHomologyFunctor 1).map f z)) := by
  intro u F U b z
  exact ConcreteCategory.congr_hom (singularFirstCohomologyEvaluationIso_naturality f u a) z
