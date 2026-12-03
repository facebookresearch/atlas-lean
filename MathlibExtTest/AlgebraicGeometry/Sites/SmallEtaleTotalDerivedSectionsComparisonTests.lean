/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleTotalDerivedSectionsComparison

/-!
# Actual coefficient and unit maps on the full small étale site

The coefficient group is the genuine common-universe lift of the integers. Its
nonidentity map is multiplication by three, evaluated before any derived comparison.
The remaining cases use the constructed total functor and its real universal unit.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.DerivedSections

universe u w vSh vAb

namespace AlgebraicGeometry.Scheme.DerivedSectionsTests

abbrev totalUnitCoefficient : AddCommGrpCat.{max u w} :=
  AddCommGrpCat.of (ULift.{max u w} ℤ)

def tripleTotalUnitCoefficient :
    totalUnitCoefficient.{u, w} ⟶ totalUnitCoefficient.{u, w} :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ULift.up (3 * x.down)
      map_zero' := by rfl
      map_add' := by
        intro x y
        apply ULift.ext
        exact mul_add 3 x.down y.down }

/-- The raw coefficient map is genuinely nonidentity before passing to sheaves or complexes. -/
example : tripleTotalUnitCoefficient.{u, w} (ULift.up (1 : ℤ)) =
    ULift.up (3 : ℤ) := rfl

variable (X : Scheme.{u})
  [HasDerivedCategory.{vSh}
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w})]
  [HasDerivedCategory.{vAb} AddCommGrpCat.{max u w}]

/-- The actual small-site coefficient category supplies the factory's Grothendieck input. -/
example : IsGrothendieckAbelian.{max u w}
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) := inferInstance

/-- The full integer complex admits the actual K-injective replacement, without a lower bound. -/
example (K : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) ℤ) :
    ∃ (I : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) ℤ)
      (q : K ⟶ I), I.IsKInjective ∧ QuasiIso q :=
  CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) K

/-- The actual total unit is invertible on a genuinely K-injective sheaf complex. -/
example (I : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) ℤ)
    [I.IsKInjective] :
    IsIso ((smallEtaleTotalDerivedSectionsUnit.{u, w, vSh, vAb} X).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
  smallEtaleTotalDerivedSectionsUnit_isIso X I

/-- The actual multiplication-by-three sheaf map respects the real unbounded unit. -/
example :
    let A := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{max u w}).obj
      totalUnitCoefficient.{u, w}
    let f := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{max u w}).map
      tripleTotalUnitCoefficient.{u, w}
    let K := (CochainComplex.singleFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) 0).obj A
    let q := (CochainComplex.singleFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) 0).map f
    let k := (HomotopyCategory.quotient
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (ComplexShape.up ℤ)).obj K
    let g := (HomotopyCategory.quotient
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (ComplexShape.up ℤ)).map q
    ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map g ≫
      (smallEtaleTotalDerivedSectionsUnit.{u, w, vSh, vAb} X).app k =
    (smallEtaleTotalDerivedSectionsUnit.{u, w, vSh, vAb} X).app k ≫
      (DerivedCategory.Qh ⋙ smallEtaleTotalDerivedSections.{u, w, vSh, vAb} X).map g := by
  intro A f K q k g
  exact (smallEtaleTotalDerivedSectionsUnit.{u, w, vSh, vAb} X).naturality g

/-- The actual bounded comparison preserves its universal unit on the same complex. -/
example (K : HomotopyCategory.Plus
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w})) :
    (DerivedCategory.Plus.ι (C := AddCommGrpCat.{max u w})).map
        ((Functor.rightDerivedFunctorPlusUnith
          (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w})).app K) ≫
      (smallEtaleDerivedSectionsPlusTotalIso.{u, w, vSh, vAb} X).hom.app
        (DerivedCategory.Plus.Qh.obj K) =
      (smallEtaleTotalDerivedSectionsUnit.{u, w, vSh, vAb} X).app
        ((HomotopyCategory.Plus.ι _).obj K) :=
  smallEtaleDerivedSectionsPlusTotalIso_unit X K

end AlgebraicGeometry.Scheme.DerivedSectionsTests
