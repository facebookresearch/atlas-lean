/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.FiniteType
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups
import Mathlib.GroupTheory.FiniteAbelian.Basic

noncomputable section

open CategoryTheory Limits AddCommGrpCat AlgebraicTopology Opposite
open AlgebraicTopology.FiniteTypeCohomology

private def freePart {A B : Type} [AddCommGroup A] [AddCommGroup B] [IsAddTorsionFree B]
    (e : A ≃+ B) : (A ⧸ AddCommGroup.torsion A) ≃+ B := by
  have : IsAddTorsionFree A := Function.Injective.isAddTorsionFree e.toAddMonoidHom e.injective
  exact (QuotientAddGroup.quotientAddEquivOfEq
    (AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mp this)).trans
    ((QuotientAddGroup.quotientBot (G := A)).trans e)

-- The degree-zero statement retains both components, not just the reduced class of S⁰.
example : (singularCohomologyFunctor (of ℤ) 0).obj (op (TopCat.sphere 0)) ≃+ ℤ × ℤ := by
  let X := TopCat.sphere.{0} 0
  let e : singularIntegralHomology 0 X ≃+ ℤ × ℤ :=
    let i := sphereZeroH0Iso.{0} singularIntegralCoefficients.{0} ≪≫ biprodIsoProd _ _
    i.addCommGroupIsoToAddEquiv.trans (AddEquiv.ulift.prodCongr AddEquiv.ulift)
  let _ : Module.Finite ℤ (singularIntegralHomology 0 X) :=
    Module.Finite.equiv e.symm.toIntLinearEquiv
  exact (decompositionZero X).trans (freePart e)

-- Both homology groups of the circle in degrees zero and one are infinite cyclic.
-- Only the free group in degree one survives in H¹.
example : (singularCohomologyFunctor (of ℤ) 1).obj (op (TopCat.sphere 1)) ≃+ ℤ := by
  let X := TopCat.sphere.{0} 1
  let e₀ : singularIntegralHomology 0 X ≃+ ℤ :=
    let i := spherePositiveH0Iso.{0} singularIntegralCoefficients.{0} 1 (by decide)
    i.addCommGroupIsoToAddEquiv.trans AddEquiv.ulift
  let e₁ : singularIntegralHomology 1 X ≃+ ℤ :=
    let i := sphereHomologyDiagonalIso singularIntegralCoefficients 1 (by decide)
    i.addCommGroupIsoToAddEquiv.trans AddEquiv.ulift
  let _ : Module.Finite ℤ (singularIntegralHomology 1 X) :=
    Module.Finite.equiv e₁.symm.toIntLinearEquiv
  let _ : Module.Finite ℤ (singularIntegralHomology 0 X) :=
    Module.Finite.equiv e₀.symm.toIntLinearEquiv
  let _ : IsAddTorsionFree (singularIntegralHomology 0 X) :=
    Function.Injective.isAddTorsionFree e₀.toAddMonoidHom e₀.injective
  let t := AddCommGroup.torsion (singularIntegralHomology 0 X)
  have ht : t = ⊥ := AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mp inferInstance
  let et := AddEquiv.addSubgroupCongr ht
  exact (decomposition X 0).trans (((freePart e₁).prodCongr et).trans AddEquiv.prodUnique)
