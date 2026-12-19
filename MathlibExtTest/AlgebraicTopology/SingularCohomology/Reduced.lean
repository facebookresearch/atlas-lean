/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.Reduced
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Data.ZMod.Basic

/-! # Tests for reduced singular cohomology in low degrees -/

open AlgebraicTopology CategoryTheory Limits Opposite HomologicalComplex

-- On two discrete points the difference of the two values survives, including torsion.
example :
    let X := TopCat.of Bool
    let G := AddCommGrpCat.of (ZMod 5)
    let L := (homCochainComplexFunctor _ G).obj (op (singularIntegralChainFunctor.obj X))
    Nat.card (L.homology 0) = 25 ∧ Nat.card ((reducedSingularCochains G X).homology 1) = 5 := by
  intro X G L
  let e : ZerothHomotopy X ≃ Bool :=
    { toFun := ZerothHomotopy.lift id (fun _ _ p => by
        simpa only [id_eq, p.source, p.target] using
          TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1)
      invFun := ZerothHomotopy.mk
      left_inv := fun q => by induction q; rfl
      right_inv := fun _ => rfl }
  let diff : (ZerothHomotopy X → G) →+ G := AddMonoidHom.mk'
    (fun v => v (.mk true) - v (.mk false)) (fun _ _ => by simp only [Pi.add_apply]; abel)
  have hs : Function.Surjective diff := by
    intro g
    exact ⟨fun q => if e q then g else 0, sub_zero g⟩
  have hk : (Pi.constAddMonoidHom (ZerothHomotopy X) G).range = diff.ker := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact sub_self g
    · intro h
      change f (.mk true) - f (.mk false) = 0 at h
      refine ⟨f (.mk false), funext fun q => ?_⟩
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
      cases x
      · rfl
      · exact (sub_eq_zero.mp h).symm
  let q := (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective diff hs)
  constructor
  · have eqv := (singularCohomologyZeroIsoComponents G X).addCommGroupIsoToAddEquiv.toEquiv.trans
      (Equiv.arrowCongr e (Equiv.refl G))
    exact (Nat.card_congr eqv).trans (by norm_num [Nat.card_fun, G])
  · exact (Nat.card_congr ((reducedSingularCohomologyZeroIso G X).addCommGroupIsoToAddEquiv.trans
      q).toEquiv).trans (by simp [G])

-- Adding a constant at all points changes the cocycle but not its reduced class.
example (G : AddCommGrpCat.{0}) (X : TopCat.{0}) :
    let A := reducedSingularCochains G X
    let S := A.sc' 0 1 2
    let cls := S.abCyclesIso.inv ≫ S.homologyπ ≫ (A.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv
    ∀ (c : S.g.hom.ker) (θ : singularIntegralCoefficients ⟶ G),
      cls (c + S.abToCycles θ) = cls c := by
  intro A S cls c θ
  let e := singularZeroCocyclesEquivComponents G X
  apply (reducedSingularCohomologyZeroIso G X).addCommGroupIsoToAddEquiv.injective
  change (reducedSingularCohomologyZeroIso G X).hom (cls _) =
    (reducedSingularCohomologyZeroIso G X).hom (cls c)
  rw [reducedSingularCohomologyZeroIso_class, reducedSingularCohomologyZeroIso_class]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨θ (ULift.up 1), ?_⟩
  change _ = e (c + S.abToCycles θ) - e c
  rw [map_add, add_sub_cancel_left]
  exact (singularZeroCocyclesEquivComponents_boundary G X θ).symm

-- For every path-connected space, even with arbitrary abelian coefficients, the constants exhaust
-- the ordinary zero-cocycles. This does not assume the space is contractible.
example (G : AddCommGrpCat.{0}) (X : TopCat.{0}) [PathConnectedSpace X] :
    IsZero ((reducedSingularCochains G X).homology 1) := by
  apply IsZero.of_iso _ (reducedSingularCohomologyZeroIso G X)
  rw [IsZero.iff_id_eq_zero]
  apply AddCommGrpCat.ext
  intro a
  let C := (Pi.constAddMonoidHom (ZerothHomotopy X) G).range
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective C a
  apply (QuotientAddGroup.eq_zero_iff f).mpr
  let x := Classical.arbitrary X
  exact ⟨f (.mk x), funext fun q => congrArg f (Subsingleton.elim _ q)⟩

-- For the empty space there are no zero-simplices. Topological degree zero vanishes, while degree
-- minus one is the coefficient group; the shifted implementation keeps these degrees distinct.
example (G : AddCommGrpCat.{0}) :
    let A := reducedSingularCochains G (TopCat.of Empty)
    IsZero (A.homology 1) ∧ Nonempty (A.homology 0 ≅ G) := by
  intro A
  constructor
  · apply IsZero.of_iso _ (reducedSingularCohomologyZeroIso G (TopCat.of Empty))
    rw [IsZero.iff_id_eq_zero]
    apply AddCommGrpCat.ext
    intro a
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    apply (QuotientAddGroup.eq_zero_iff f).mpr
    refine ⟨0, funext fun q => ?_⟩
    obtain ⟨x, _⟩ := ZerothHomotopy.mk_surjective q
    exact x.elim
  · have hd : A.d 0 1 = 0 := by
      apply AddCommGrpCat.ext
      intro θ
      apply (TopCat.toSSet.obj (TopCat.of Empty)).chainComplex_hom_ext
      intro s
      exact (TopCat.toSSetObj₀Equiv s : Empty).elim
    exact ⟨A.isoHomologyπ₀.symm ≪≫ A.iCyclesIso 0 1 (by simp) hd ≪≫
      (AddCommGrpCat.uliftZMultiplesAddEquiv G).toAddCommGrpIso⟩
